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
private def s2589276 : Store4 := (node (node (node (node (node (lf 57349) (lf 12684992653) (lf 999917328870719638) (lf 3260715)) (node (lf 9731940485) (lf 828761849185206420) (lf 141302345474257) (lf 3424615)) (node (lf 14429659287) (lf 140750106329264) (lf 132507191861423) (lf 12080021539)) (node (lf 12148088997) (lf 1695823) (lf 139104127525053) (lf 14227955796))) (node (node (lf 4630683653) (lf 16040468655) (lf 68725718605909) (lf 3473719)) (node (lf 82209907429036952849072136) (lf 16711622809) (lf 1892455) (lf 3391859)) (node (lf 84122707067016) (lf 1613957) (lf 141303419347153) (lf 1335403)) (node (lf 127005338443943) (lf 53331750412305) (lf 17249050873) (lf 16644833376))) (node (node (lf 4765048839) (lf 11879702697) (lf 15101305037) (lf 3260747)) (node (lf 46732801122323) (lf 12685107381) (lf 197919610052710) (lf 3408255)) (node (lf 120958896783508) (lf 14027382981) (lf 2023603) (lf 131952670539816)) (node (lf 10920940892388331929608) (lf 8855446076609906966672) (lf 3416479) (lf 10920940892388331929608))) (node (node (lf 9731907719) (lf 417811) (lf 123710025195735) (lf 3440987)) (node (lf 12147925125) (lf 1564735) (lf 16175177901) (lf 10939990040)) (node (lf 319523) (lf 1679437) (lf 2056315) (lf 14362001475)) (node (lf 1925293) (lf 1531270608053633044) (lf 3244315) (lf 1925293)))) (node (node (node (lf 1106053) (lf 1433647) (lf 9076798001593970114710) (lf 3178801)) (node (lf 13758734477) (lf 4228177943) (lf 1153045214564942032) (lf 3309929)) (node (lf 963853893275631750) (lf 680003) (lf 1076488969238724782) (lf 1335363)) (node (lf 12148056197) (lf 6375989319) (lf 1139548160517701820) (lf 138552693194836))) (node (node (lf 11074084997) (lf 12819226767) (lf 68725718556749) (lf 3277117)) (node (lf 936828446616682632) (lf 4094124083) (lf 13208364209916567371846) (lf 3449251)) (node (lf 155035032051730) (lf 56630687948871) (lf 1153054011731607728) (lf 2031651)) (node (lf 1035923583015338118) (lf 15101206735) (lf 17249018097) (lf 131956831289446))) (node (node (lf 10134610055) (lf 97318390276241) (lf 16980353237) (lf 3391829)) (node (lf 46732801122309) (lf 139100906021045) (lf 876643) (lf 9663963152)) (node (lf 12819062927) (lf 13289160840) (lf 1859795) (lf 13087703092)) (node (lf 101716168319113) (lf 5704933395) (lf 3383707) (lf 101716168319113))) (node (node (lf 84122371432581) (lf 837768498751226002) (lf 15101321423) (lf 3375457)) (node (lf 7822230218758660702340) (lf 1564847) (lf 16980484269) (lf 13087473688)) (node (lf 1368227) (lf 6241755205) (lf 1007707) (lf 15435874371)) (node (lf 1417261) (lf 120960574963860) (lf 3178789) (lf 1417261)))) (node (node (node (lf 1597575) (lf 4228243495) (lf 104576584825608357357961242) (lf 3391797)) (node (lf 113809185431687) (lf 170428463366166) (lf 13060772241828601151522) (lf 3285391)) (node (lf 18143619768329) (lf 1728707) (lf 62129856913489) (lf 14362001443)) (node (lf 56628003282983) (lf 16040730831) (lf 7449862207) (lf 15772336214))) (node (node (lf 13221601413) (lf 1450033) (lf 15101305051) (lf 3227973)) (node (lf 1204243) (lf 12819325083) (lf 13208364209366475784230) (lf 3391869)) (node (lf 12550627475) (lf 14430101703) (lf 1007667) (lf 98967321215016)) (node (lf 57727112241189) (lf 15101206733) (lf 3162371) (lf 16108052592))) (node (node (lf 13356032135) (lf 16174686377) (lf 53332690034775) (lf 3539285)) (node (lf 12147925139) (lf 16980091061) (lf 1925347) (lf 13087408144)) (node (lf 122056126677134) (lf 12175328519692063703106) (lf 16712130775) (lf 126455917625396)) (node (lf 828759099802173576) (lf 14698586323) (lf 3457297) (lf 828759099802173576))) (node (node (lf 10268778629) (lf 1387141674136125460) (lf 1843297) (lf 3490145)) (node (lf 1677910023) (lf 12685090993) (lf 62129856897103) (lf 126454038577176)) (node (lf 29140078370853) (lf 15906513101) (lf 2072701) (lf 16107724912)) (node (lf 7315234853) (lf 1761367) (lf 3375401) (lf 7315234853)))) (node (node (node (lf 1089541) (lf 7449600047) (lf 9224371956933029675162) (lf 3522869)) (node (lf 13892706439) (lf 136901614280873) (lf 15839543460) (lf 3441009)) (node (lf 1261025489527685128) (lf 14295867589) (lf 13577312605488242360368) (lf 15435874339)) (node (lf 6912598055) (lf 16040714383) (lf 210014103650366) (lf 126458870415456))) (node (node (lf 7231862348606289805445) (lf 62125695672361) (lf 123709890928845) (lf 3342663)) (node (lf 7748434236364146507923) (lf 68723570860085) (lf 1071983720075411622) (lf 3506557)) (node (lf 14832279693) (lf 14430036103) (lf 1666398938913718322) (lf 117659019165736)) (node (lf 57727112224777) (lf 132505178579089) (lf 3252619) (lf 16913358972))) (node (node (lf 22541666164741) (lf 434227) (lf 6510338127) (lf 3473751)) (node (lf 12147957909) (lf 12685058221) (lf 13429734148749316948012) (lf 131951059927056)) (node (lf 53328528744465) (lf 1695939) (lf 140754200477880) (lf 16644472884)) (node (lf 10994736881380318609442) (lf 1744981) (lf 3424537) (lf 10994736881380318609442))) (node (node (lf 11342585993) (lf 101716973740197) (lf 1585320401457348640) (lf 3309923)) (node (lf 5838659591) (lf 104466222612656) (lf 7449927759) (lf 16644243480)) (node (lf 99517413531813) (lf 15906611405) (lf 1711436586065559612) (lf 16913031292)) (node (lf 15906250925) (lf 1540278906820018198) (lf 3522857) (lf 15906250925))))) (node (node (node (node (lf 155653) (lf 15906349229) (lf 1108007568553951382) (lf 3309867)) (node (lf 11611021453) (lf 846776247694688404) (lf 1153045214564942032) (lf 3457383)) (node (lf 118207768879239) (lf 1597507) (lf 131407143362735) (lf 12080930868)) (node (lf 11342749829) (lf 5436465223) (lf 1153060609606910172) (lf 15772319828))) (node (node (lf 4630814725) (lf 12819226791) (lf 53332555767885) (lf 3506487)) (node (lf 82209907429036952849055752) (lf 136901614182553) (lf 57731273482279) (lf 3473779)) (node (lf 101165338640532) (lf 14295867589) (lf 141303419347121) (lf 1925283)) (node (lf 127004935774343) (lf 62128917192781) (lf 17249050865) (lf 138553498501216))) (node (node (lf 10134560903) (lf 11879702673) (lf 16980386013) (lf 3293515)) (node (lf 29138736029701) (lf 1548475) (lf 197919140266024) (lf 3441023)) (node (lf 120958896783500) (lf 13960265924) (lf 2056419) (lf 16644374568)) (node (lf 10920940892388331913224) (lf 1728595) (lf 3449251) (lf 10920940892388331913224))) (node (node (lf 92919001325703) (lf 12550840499) (lf 15101321435) (lf 3277149)) (node (lf 14295408773) (lf 516155) (lf 139104396091597) (lf 92369177608216)) (node (lf 417827) (lf 5436448837) (lf 1024123) (lf 14362894422)) (node (lf 1532079) (lf 1531274456545656852) (lf 3277083) (lf 1532079)))) (node (node (node (lf 1335429) (lf 3288719399) (lf 1794139) (lf 3211569)) (node (lf 918828891648401540) (lf 170428463464486) (lf 140752589668560) (lf 3178861)) (node (lf 1253401) (lf 811075) (lf 1974385) (lf 1597603)) (node (lf 6641602578041397330052) (lf 7449731143) (lf 1153060608667254972) (lf 123159664394326))) (node (node (lf 13221568645) (lf 16040583343) (lf 12839492372788973043788) (lf 3309885)) (node (lf 936845489248256140) (lf 4094124059) (lf 13208364209916567371814) (lf 3187075)) (node (lf 1269907) (lf 56630687883271) (lf 1153054011597390000) (lf 2031779)) (node (lf 1384489) (lf 16174948559) (lf 17249018081) (lf 16644882534))) (node (node (lf 11208351879) (lf 11879686289) (lf 16980353229) (lf 3424597)) (node (lf 10268876947) (lf 16980091067) (lf 1007723) (lf 10939924496)) (node (lf 12819030159) (lf 13960265864) (lf 1859763) (lf 116560312827956)) (node (lf 828759099802173604) (lf 6107619411) (lf 3178761) (lf 828759099802173604))) (node (node (lf 92918464454789) (lf 1482805) (lf 14967070935) (lf 3408225)) (node (lf 1237015) (lf 12819308721) (lf 9298240007368015970476) (lf 116558433779736)) (node (lf 1466531) (lf 7315497029) (lf 1007675) (lf 15436636262)) (node (lf 4094042157) (lf 117112082825364) (lf 3227941) (lf 4094042157)))) (node (node (node (lf 1335443) (lf 3154436111) (lf 14967087323) (lf 3424565)) (node (lf 11745239183) (lf 12416622761) (lf 1892579) (lf 3342703)) (node (lf 18143619751945) (lf 1859779) (lf 13577312605488510992464) (lf 14362632278)) (node (lf 2751782919) (lf 14966972615) (lf 210014909087838) (lf 131955757547606))) (node (node (lf 11074183301) (lf 26941189333009) (lf 139103053766869) (lf 3293509)) (node (lf 10134659219) (lf 12550824091) (lf 127008828350631) (lf 3416479)) (node (lf 14832328853) (lf 15503843527) (lf 811091) (lf 11274838056)) (node (lf 26940786663433) (lf 16174948557) (lf 3187075) (lf 2031723))) (node (node (lf 7305658333200028598407) (lf 132503030800529) (lf 6510338139) (lf 3359063)) (node (lf 14295408787) (lf 1548461) (lf 1941613) (lf 116557896908816)) (node (lf 122058542629014) (lf 1695949) (lf 16577781975) (lf 12080472116)) (node (lf 828759099802157192) (lf 14295916691) (lf 3522833) (lf 828759099802157192))) (node (node (lf 11342520453) (lf 1387137825643986964) (lf 53332690051153) (lf 3514795)) (node (lf 47830433718279) (lf 17248526521) (lf 62129856897071) (lf 10201423896)) (node (lf 29139809902597) (lf 14832738501) (lf 68726792364093) (lf 2031683)) (node (lf 7315365933) (lf 52232641470487) (lf 3408169) (lf 7315365933)))) (node (node (node (lf 1409359877) (lf 91277957943850287122137102) (lf 1810525) (lf 3359031)) (node (lf 13892968591) (lf 136901614280857) (lf 15168209060) (lf 3457393)) (node (lf 1261025489527668744) (lf 1679557) (lf 13577312604388730732592) (lf 15436374118)) (node (lf 6912532487) (lf 8781650092566125265038) (lf 1720442135247568958) (lf 15033262176))) (node (node (lf 1105927) (lf 62125695639569) (lf 139103322218709) (lf 3162443)) (node (lf 1220629) (lf 68723570810925) (lf 1108012517094375590) (lf 3539325)) (node (lf 14832607373) (lf 15503777927) (lf 2056439) (lf 123156577386536)) (node (lf 10920688686960707141640) (lf 16175079633) (lf 3293443) (lf 16644964464))) (node (node (lf 22541666230281) (lf 3959857203) (lf 6376087639) (lf 3490135)) (node (lf 14295441557) (lf 139100905971885) (lf 13429788191944845393964) (lf 16644177936)) (node (lf 158331889188880) (lf 1794255) (lf 140754200477880) (lf 138550545711156)) (node (lf 1433773) (lf 1531274456545771588) (lf 3473689) (lf 1433773))) (node (node (lf 11342651529) (lf 101716973625493) (lf 12986944728738600452128) (lf 3342691)) (node (lf 10268893331) (lf 140750240579768) (lf 7449927727) (lf 138548666662936)) (node (lf 95119098552453) (lf 14832738445) (lf 1711436585126035516) (lf 117661971955796)) (node (lf 12684992677) (lf 1540282755446259734) (lf 3162411) (lf 12684992677))))) (node (node (node (node (lf 286725) (lf 15906218125) (lf 1108003719927611542) (lf 3326251)) (node (lf 13758505101) (lf 846777897163456660) (lf 123709958095056) (lf 3539303)) (node (lf 14429642899) (lf 565315) (lf 1080995317913796814) (lf 548899)) (node (lf 99517413499013) (lf 6376005711) (lf 1153060609606910140) (lf 131955623329876))) (node (node (lf 9463472261) (lf 11745419407) (lf 68725987057749) (lf 3522871)) (node (lf 97316511015053) (lf 1116994424494424216) (lf 57731273252903) (lf 3506547)) (node (lf 101165338640520) (lf 14295801989) (lf 1153054011731837104) (lf 16107044899)) (node (lf 127005338427527) (lf 53331750395921) (lf 17249050849) (lf 15435915366))) (node (node (lf 11208302727) (lf 16174686383) (lf 139103053717709) (lf 3342667)) (node (lf 46730922074117) (lf 16980091067) (lf 893035) (lf 3506559)) (node (lf 120958896734348) (lf 114362498449544) (lf 2056403) (lf 138549740404776)) (node (lf 101716168335525) (lf 5839167571) (lf 3514795) (lf 101716168335525))) (node (node (lf 10268778631) (lf 12148170899) (lf 123710025162959) (lf 3211615)) (node (lf 14295670933) (lf 516143) (lf 139104396091565) (lf 98966247473176)) (node (lf 811043) (lf 6241787981) (lf 8389615707) (lf 15033172035)) (node (lf 1925295) (lf 117112149942421) (lf 3211553) (lf 1925295)))) (node (node (node (lf 1597573) (lf 4228259887) (lf 6376104027) (lf 3244337)) (node (lf 1216014783430647814) (lf 170428463464470) (lf 140752589652176) (lf 3309933)) (node (lf 18143619768341) (lf 1614019) (lf 62129856946257) (lf 14227767331)) (node (lf 1368103) (lf 14027448519) (lf 8255299679) (lf 126458199326806))) (node (node (lf 10000375941) (lf 16040452239) (lf 123709890978005) (lf 3547567)) (node (lf 936845489248256136) (lf 8254890043) (lf 13208337187768711561254) (lf 3219847)) (node (lf 1532059) (lf 12027664488512300269574) (lf 1007715) (lf 16912449571)) (node (lf 26940786663461) (lf 14027448465) (lf 17248952545) (lf 138553901154406))) (node (node (lf 11208417415) (lf 16174686381) (lf 9298167940976811344076) (lf 3473749)) (node (lf 99516071190675) (lf 12685058221) (lf 1941739) (lf 92368640737296)) (node (lf 14966841487) (lf 13960249480) (lf 1728691) (lf 117659824472116)) (node (lf 792726454291169416) (lf 5839151123) (lf 3211535) (lf 792726454291169416))) (node (node (lf 9731907717) (lf 33538661720085) (lf 14967038159) (lf 3440993)) (node (lf 1677910035) (lf 17248542905) (lf 1957999) (lf 117657945423896)) (node (lf 1859747) (lf 14027432133) (lf 16980599003) (lf 1925187)) (node (lf 7315267629) (lf 990909030104334484) (lf 3309861) (lf 7315267629)))) (node (node (node (lf 1597587) (lf 7449468967) (lf 14832853147) (lf 3473717)) (node (lf 13892722831) (lf 12416622745) (lf 15906414757) (lf 3375473)) (node (lf 1261025489527685140) (lf 1613893) (lf 13577312605488510992432) (lf 15033172003)) (node (lf 6912548903) (lf 16040714439) (lf 210014909087806) (lf 16644751446))) (node (node (lf 13221666949) (lf 62125695688745) (lf 14832853205) (lf 3227975)) (node (lf 10403094675) (lf 9224227824150620029082) (lf 1108016365720846534) (lf 3441021)) (node (lf 14832328845) (lf 13893165191) (lf 811059) (lf 13087604776)) (node (lf 57727112241161) (lf 14027432081) (lf 3195139) (lf 2031851))) (node (node (lf 1122313) (lf 16174686353) (lf 53332690001999) (lf 3408215)) (node (lf 117110136283283) (lf 16980091053) (lf 68727060930637) (lf 117657408552976)) (node (lf 122058542629006) (lf 1679555) (lf 141303956299961) (lf 15772057652)) (node (lf 385069) (lf 14698602707) (lf 3375385) (lf 385069))) (node (node (lf 92919001391241) (lf 11363464594523139899412) (lf 53332690051105) (lf 3539297)) (node (lf 5838675991) (lf 17248526513) (lf 7584211023) (lf 15771828248)) (node (lf 10773096719422698307588) (lf 15906480325) (lf 1711436586065690716) (lf 2031811)) (node (lf 11879686309) (lf 1540282755446358086) (lf 3424553) (lf 11879686309)))) (node (node (node (lf 2483101701) (lf 11879702695) (lf 53332555817045) (lf 3408183)) (node (lf 927837190414786694) (lf 12416524441) (lf 129757540286628) (lf 3482023)) (node (lf 101715094462613) (lf 1745093) (lf 141303419363565) (lf 876579)) (node (lf 88859811084653856798556166) (lf 1712209) (lf 141304224751857) (lf 15772418144))) (node (node (lf 4764803079) (lf 11215841098488869093392) (lf 15101305045) (lf 3195211)) (node (lf 29138736029715) (lf 1423171021246464044) (lf 1108016365720617126) (lf 3359103)) (node (lf 103364428988556) (lf 127008023044231) (lf 2023651) (lf 126455112319016)) (node (lf 10920940892388331929636) (lf 15101206673) (lf 3326211) (lf 138554572243056))) (node (node (lf 9739988966106397196292) (lf 3557187603) (lf 6376054863) (lf 3539287)) (node (lf 99516071190661) (lf 16980091061) (lf 16980517101) (lf 138548129792016)) (node (lf 1335331) (lf 1794243) (lf 16712122552) (lf 14227767363)) (node (lf 1417379) (lf 12544200348022960848916) (lf 3490073) (lf 1417379))) (node (node (lf 6198790635083801870468) (lf 846777897163571364) (lf 1585320401457250336) (lf 3359079)) (node (lf 118207768879251) (lf 140750240579760) (lf 110620845065368920025317422) (lf 11274616867)) (node (lf 11611218085) (lf 15906480269) (lf 141304224653533) (lf 123159530176596)) (node (lf 11611185293) (lf 12617996332616565440534) (lf 3195179) (lf 11611185293))))) (node (node (node (node (lf 9518817198302440767492) (lf 8707709976289488437388) (lf 1108007568553853078) (lf 3457327)) (node (lf 13758472325) (lf 4228276263) (lf 140752589668572) (lf 3228009)) (node (lf 14429642887) (lf 581699) (lf 1080995317913600174) (lf 1597475)) (node (lf 12148121765) (lf 7449747535) (lf 1153060609606779068) (lf 16644735060))) (node (node (lf 10000343173) (lf 16040452263) (lf 68725987057741) (lf 3178813)) (node (lf 792713258540826760) (lf 4228358203) (lf 61029808136231) (lf 3252619)) (node (lf 101165338624136) (lf 1630279) (lf 1085498367919390896) (lf 16107462768)) (node (lf 783718705347707014) (lf 62128917192721) (lf 141303956250849) (lf 15772467302))) (node (node (lf 13355786375) (lf 11879686313) (lf 14832804045) (lf 3375445)) (node (lf 46732801155093) (lf 12685107381) (lf 909419) (lf 3539327)) (node (lf 12819062935) (lf 114362498449544) (lf 2056371) (lf 12080144436)) (node (lf 101716705222821) (lf 6107603027) (lf 3547567) (lf 101716705222821))) (node (node (lf 11342520455) (lf 12550824083) (lf 15101321431) (lf 3318163)) (node (lf 117110136283269) (lf 1564859) (lf 16980484301) (lf 10201096216)) (node (lf 1351843) (lf 7315529805) (lf 8389615675) (lf 15033983072)) (node (lf 1053944579064430754) (lf 120960574963908) (lf 3293473) (lf 1053944579064430754)))) (node (node (node (lf 1335431) (lf 7449485359) (lf 6376087635) (lf 3375413)) (node (lf 9731956871) (lf 170427658059798) (lf 1859683) (lf 3342701)) (node (lf 13745439023113) (lf 1630403) (lf 62129856946225) (lf 14228414548)) (node (lf 3154452519) (lf 14966989007) (lf 8255168575) (lf 14362173526))) (node (node (lf 11074117765) (lf 8781505959783715618958) (lf 139103322218715) (lf 3178821)) (node (lf 936845489248239752) (lf 12819341499) (lf 13208364209916567142438) (lf 3375485)) (node (lf 1794203) (lf 12027736546106338197510) (lf 1007699) (lf 16912769148)) (node (lf 22542605918217) (lf 132506252353743) (lf 1157563659344281824) (lf 16107044971))) (node (node (lf 13355901063) (lf 11879653521) (lf 1826911) (lf 3490133)) (node (lf 117108257235091) (lf 1548469) (lf 1958123) (lf 98965710602256)) (node (lf 104463940632718) (lf 647245) (lf 16712130791) (lf 123157382692916)) (node (lf 828755251310133384) (lf 14430150867) (lf 3440913) (lf 828755251310133384))) (node (node (lf 92919001325701) (lf 1387141674136125476) (lf 1008928926708973774) (lf 3473761)) (node (lf 47830433718291) (lf 17248542897) (lf 7584211047) (lf 123155503644696)) (node (lf 1351717) (lf 14832771277) (lf 16980598971) (lf 16107044931)) (node (lf 4094009381) (lf 120960574849172) (lf 3309863) (lf 4094009381)))) (node (node (node (lf 873787397950718084) (lf 4228243471) (lf 14967070875) (lf 3506485)) (node (lf 11745222791) (lf 16711622837) (lf 15839543492) (lf 3408241)) (node (lf 1261021641035644936) (lf 1459208065340948484) (lf 13577312605488510795824) (lf 15033720928)) (node (lf 56627600613383) (lf 14966972559) (lf 210014908956734) (lf 138552827412566))) (node (node (lf 13221798021) (lf 26941055115281) (lf 16980353243) (lf 3293511)) (node (lf 12013756563) (lf 1548349) (lf 1108016365720846502) (lf 3473789)) (node (lf 14832607387) (lf 15503909063) (lf 679987) (lf 116559507521576)) (node (lf 26940786647049) (lf 132506252353741) (lf 3227907) (lf 16912449643))) (node (node (lf 22541666164743) (lf 1466419) (lf 6510338135) (lf 3424599)) (node (lf 10268876933) (lf 2072765) (lf 68727060930605) (lf 126453501706256)) (node (lf 122058542596238) (lf 1794253) (lf 17181909238) (lf 131953475846196)) (node (lf 483373) (lf 14430134419) (lf 3408153) (lf 483373))) (node (node (lf 10268844169) (lf 1387141674136010772) (lf 1585320401457348688) (lf 3228003)) (node (lf 5838659603) (lf 17248493745) (lf 7584210991) (lf 131951596797976)) (node (lf 10773132750418740527108) (lf 13758931085) (lf 1711436586065690684) (lf 16912449603)) (node (lf 12685025453) (lf 1540282755446358038) (lf 3457321) (lf 12685025453)))) (node (node (node (lf 4630585349) (lf 12819243183) (lf 68725987057755) (lf 3424567)) (node (lf 1187857) (lf 16711622825) (lf 15839297700) (lf 3359091)) (node (lf 828746454143238280) (lf 14295801989) (lf 141303419363537) (lf 1925155)) (node (lf 96218610196615) (lf 62128917192783) (lf 141304224751841) (lf 131956428636256))) (node (node (lf 4764917767) (lf 11216124826914795126800) (lf 139103322218701) (lf 3244363)) (node (lf 46730922074131) (lf 1423205656064114732) (lf 62129454243881) (lf 3383707)) (node (lf 120956615032972) (lf 8486466157489704943750) (lf 2023635) (lf 11275165736)) (node (lf 10920940888539839889416) (lf 16174948497) (lf 3350935) (lf 16913465468))) (node (node (lf 92918464454791) (lf 483379) (lf 12913153249393756520526) (lf 3391835)) (node (lf 117108257235077) (lf 16980091053) (lf 16175177933) (lf 10200834072)) (node (lf 303139) (lf 1053962173398220994) (lf 17181909176) (lf 14228676692)) (node (lf 1532077) (lf 1531274456545771540) (lf 3522841) (lf 1532077))) (node (node (lf 1155085) (lf 846777897163571348) (lf 1585320401323032608) (lf 3408231)) (node (lf 10268893319) (lf 140750240546992) (lf 132507192058063) (lf 11275624488)) (node (lf 99517145063557) (lf 8707854109071898083468) (lf 141304224653501) (lf 126458065109076)) (node (lf 15906218149) (lf 1108007568553951430) (lf 3244331) (lf 15906218149))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1f06194845507e9 0x19b23e1c4490b11 0x1f162ec866d8d52 0x31c212811508f2) (w 0x61416c82848f8f 0x5fc142418581c2 0x158c2cb417f81c2 0x1f2e1e283f68f93)) (q (w 0x22a3e6c52f0b2d 0x31c138437786ee 0xa5413f47cf84b2 0x1afc32947d1859e) (w 0x1f5635f861a8fa7 0x96408a828d0baa 0x1ac23ecc0c70faf 0x1f6e33586b18d66))) (q (q (w 0x63c14547dd8aea 0x17fc0ba81d905ca 0x16dc2d985b90bd2 0x2723efc0070b62) (w 0x3d408a47e1845a 0x1f9627785948fc7 0xa323f3c7d30ba9 0x1b0c31185970a62)) (q (w 0x195c32d85c30b8a 0x11a4231835e8fd3 0x1fb629b83f68fd7 0xfa401a80d3002d) (w 0x15141f447ef87ce 0x1fce12c828c8fe3 0x1af23fac3c507bd 0x34409e47f78d7e)))) (q (q (q (w 0x3fc00b47f98256 0x14fc20347fb81f6 0x119419884018802 0x1ff63588696880f) (w 0x1d6a3ffc5130aea 0x1e8a400c75709ba 0x79a401c5a10b56 0x492402c2e705d2)) (q (w 0xa8c2af4807853a 0x194c35f86469013 0x203614f855e9017 0x1d0a407c6ad0c79) (w 0x19a2408c2a1053a 0x205635e88138d7e 0x1a7c29c481788fa 0x1aa4309469f8b92))) (q (q (w 0x206e34e86589033 0x1f54307481d8d06 0x20863598648903f 0x204c32948238cd6) (w 0x12ea412c3f51027 0x19cc3384827866e 0x170430882728ce3 0x20ae19b84049053)) (q (w 0x2044371829f0df1 0x20be354864a905b 0xf9a418c52f0b25 0xf141ee48338632) (w 0x20d619c840087bb 0xa2a41bc24703cd 0xfba109c2170426 0xeec24648398632))))) (q (q (q (q (w 0x20f612c82729077 0x162a41fc6bf0d29 0x199c321484189ba 0x210e0ec83510c06) (w 0x9fa422c5510ab5 0x212606a884784ca 0xa12425c339002d 0xb442c3417982f2)) (q (w 0x7642df8604909b 0x201e40387368c0b 0xfa2427c5510ab9 0x15bc0f34851879e) (w 0x215622483e890a7 0x215e21a844706bd 0x21661a4836d0695 0x184242dc1f503cd))) (q (q (w 0x1dd400b485d8d66 0x138c2c547758e56 0x19cc30b44e38896 0x217e1f082730c9e) (w 0xfba430c3390809 0x218e18c844701a6 0x1bea432c6730c9d 0xc3c4254867884a)) (q (w 0x59c0b481ce9097 0xb9c0fc81e690d3 0x1afc33e486b85d2 0x21be2b4859690db) (w 0x482301c60303b1 0x20fc35e48718196 0x20fe221884c8d7b 0xe4c209837306bd)))) (q (q (q (w 0x161a439c48b091a 0x110c43ac5570a76 0x1c4c3b187fa90ef 0x1c3c3fd48798202) (w 0x206435a47fb8ebe 0x1fbe42b87ee90f7 0xfba42bc87b0af1 0x5c223831901c6)) (q (w 0x1fbc1e883d306be 0x20e622388388fdf 0x48243ec31d07d5 0xdc424b487f80ee) (w 0x88c10e82f89103 0x221606b81269107 0x11ba443c37509d5 0x55c0a78393082e))) (q (q (w 0x222e18e849a9113 0x5a418783330fdd 0x195a446c6f500a2 0x2246361888f8d52) (w 0x1aa430f489387ea 0x165c145861f8d86 0x225e35385b6912b 0x134c44cc315092d)) (q (w 0x126c0ff84ea9137 0x7fc0e9489d892e 0x79a44fc4eb03f2 0x1aa42fa48a185b6) (w 0x22960de88a38d32 0x18fa164c2c91141 0x225e1a88007112e 0x109c3eec7dd08ed)))))) (q (q (q (q (q (w 0x1f6c2bc48a189aa 0x172430d828e8fb7 0x229e12c826e8c37 0x125a454c45707e9) (w 0x10dc20c48ab89a6 0x139c24b48ad825e 0x22c612c828a915f 0xb2e16582df03cd)) (q (w 0x16f2459c8150b2d 0x148c44345bd8b7e 0x12640e9849b03f2 0x11da2dfc2990302) (w 0xf6a443c6c50ce2 0x1f4c35748b59132 0x15d42868592916f 0x19a435786c308ee))) (q (q (w 0x194c32b85c90b86 0x115c2b1842507ea 0x195e1e285a10df6 0x188c45cc6730cb5) (w 0x16cc31783169177 0x22f61a8863b0c5f 0x5c423c0d1108d 0x195c37b48bf82fe)) (q (w 0x223437583370dda 0x15d232bc5a9064e 0x153c2ab488d9156 0x126a32bc6571157) (w 0x158c2bc48c1862a 0x209641284789187 0x192c2e186b50ae9 0xf141fa48c587be)))) (q (q (q (w 0x1f6e3ed8478918f 0xfec464c8bb051d 0x115c465c0f504b2 0x177e2e385de919b) (w 0xc0417f82d31009 0x23461d3847c919f 0x1ad2469c54f0ab1 0x15d41f188d5905e)) (q (w 0x126424d84d3062a 0x15e429783de91af 0x170c2e286b50c9e 0x1a309c6130c2e) (w 0x235a2dbc5b90b6e 0x192c1ef45b982de 0x9c435a85370b86 0xf7a2e1c6130af2))) (q (q (w 0x184432482730a6e 0x88c10e82fc8c97 0x236602d81188c9f 0x136246dc36b0ae9) (w 0xd4431d85b30d16 0x17d633685f48c77 0x18922fcc5c70bf1 0x6840f346258b8e)) (q (w 0xbe417085948cdb 0x50a287c2310a1e 0x31c41e48dd825a 0x171e2e3861891bf) (w 0x230230cc0c70c95 0x192430c83e302de 0x184c138464b818e 0x17fc0ec48c18a62))))) (q (q (q (q (w 0x238629a828a8bff 0x1abc1ef852f0ae9 0x18fc1a848e38c8e 0x22fe16788be8c7f) (w 0x239616c82c103cd 0x19bc34dc69d0d35 0x175a473c47f0a36 0x9ca308c6110d66)) (q (w 0xa7c2ac48e9818e 0x2de05b826891d7 0x1262134c4e90b11 0x1acc32548ed89d2) (w 0x126c18a83e08c97 0x23c641085d691df 0x16c400348f387c2 0x4ac0a945b38b66))) (q (q (w 0x170432483de91eb 0x22fc44181a68c93 0xc3c14b8169059e 0x1a742fb488380a2) (w 0x1c31785b08bef 0x1f8c3f383f88b63 0x1952317c3c501ea 0x18bc1fc84750c96)) (q (w 0x63419380f51196 0xcdc3cb83c50966 0x195c441875b018e 0x192e46483f88c5f) (w 0x4523f1c0f504b2 0x2232441c3df11e2 0xf6c14783150a62 0x171432386af0c46)))) (q (q (q (w 0xfe4329865b0b92 0x12cc0c683c501ea 0x23a22e2c327084a 0xa3a2e4c15f02c6) (w 0x186407585c10c3a 0x89411185b91112 0x1440c68169034e 0x170612c8563018e)) (q (w 0x153c2e0829f0ab9 0xcdc21284b308e2 0xa5c2ae45c18cae 0x1d34329c54f0c33) (w 0xcdc31785c50b82 0xc541ed45c18cae 0x18be07881188b8b 0x17622e0c5a10b81))) (q (q (w 0x115c41245d98d52 0x22361e288a88cb7 0x17062a785c10aad 0x1dea45fc259051d) (w 0xc6c24b48f7866e 0x23ee192849a91f3 0x157247ec53707f1 0x30c08d48ff8a9e)) (q (w 0x63419388cc9203 0x1704329874b0cae 0x5022e0c5c111ee 0xc3c3f746578256) (w 0x2aa3f7c05102d2 0x71424c48cd8106 0x79426681a70aba 0x1440b4854f0fde))))))) (q (q (q (q (q (q (w 0x7162e083330966 0x7961fd881308f9 0xf9a259c32507dd 0x115c39c45c1863a) (w 0x23de09580b88fdf 0x153c2ae82a10389 0x240e0978140838b 0x153c482c2a10ab9)) (q (w 0x2426151855c920f 0x242e26b82bb0aed 0x19961a8880f0cc9 0x49a407c2250139) (w 0xfe2486c2a300f6 0x119c24248bb9176 0x24461ba8498921f 0xa41a649138936))) (q (q (w 0x235646a8578922b 0x239248bc5330951 0x246617f82fb0486 0x16142a381f504f9) (w 0x23541ef491b83f2 0x2476277859291ab 0x1af62c986bd0a31 0x12ea48fc6a90d85)) (q (w 0xf7a490c54f0926 0x79a405c7cb1016 0x141a491c2c305a6 0x13ec4214395872a) (w 0x116c421492589f2 0xd9c26b82e305ca 0x14542ca8593070a 0x1aa434a86c30a32)))) (q (q (q (w 0x12bc33e86810d7e 0x19f62778563032a 0x1afe21f83b10919 0x1af248fc91f0d01) (w 0x1d543f546bd8ac6 0x93440247558e92 0x1a0a3f5c2fb0602 0x110424649278d3a)) (q (w 0x24ae21884869253 0x1c4442492d88c2 0x4940138122925f 0x24ce2d3855e9263) (w 0xbfa49ac0d90509 0xb344728805043a 0xc041258804926f 0x24c117493985f6))) (q (q (w 0x239449b88050486 0x12ea166c939059a 0x161a49bc18d064e 0x4b415a493b8886) (w 0x24fe26e8584927b 0x25063c284ef0efd 0x12ea42dc21f10b5 0x1ff428d4943808e)) (q (w 0x152c13e47fd8aea 0x16f62de8006928b 0x2b23fec5630ff9 0xcec1a54947811e) (w 0x252e27785149293 0x1f2a4a6c02f0289 0x1e12341c6831036 0x1a0240dc6d30476))))) (q (q (q (q (w 0x137c47c46818d52 0x23e624984b48d53 0x1652405c3c51015 0x150c24e494f8ac6) (w 0x1f861cc87e092a3 0x203a1bbc03106ed 0x133c284404b8096 0x141626785048a13)) (q (w 0x69a19fc30f067d 0x5a40d441a782d2 0x141e26785068353 0x62a275c4cd09d5) (w 0x15442ab418b82ce 0x2de15980b6901f 0xe52159c16710b5 0x3643e84395899e))) (q (q (w 0x136e26284da8fa3 0x67226cc4c509b1 0xc1418b419d82c2 0xcb6183832c862f) (w 0x13f2197c307065d 0x132424844fd898e 0x5d60af81748923 0x246a0bbc15f02ed)) (q (w 0xc3443942db85b6 0x21ce266889e90b7 0x19f244fc4c71249 0x57c3ef467d897e) (w 0x16ee2dd80068fbf 0x762003c5b5000d 0x17f40ec45b58bf6 0x76630081d88bf7)))) (q (q (q (w 0xd4210dc6070435 0x19041a845fd8c7a 0x181e32183508c03 0x10421a8c64506a1) (w 0x1984208463d8cbe 0x190633b84908823 0x1242321c67b0921 0x1a8429c44918cf2)) (q (w 0x197e35285388c8b 0x18f229cc6a30a71 0x1acc322463d8d66 0x174634e85d08c8b) (w 0x177210dc69d0435 0x18b42e945dd8ce6 0x16d635585b48ba7 0x17ea003c6ad000d))) (q (q (w 0x1ab42fe45fb8d5a 0x17ae35385ea8bfb 0x18d2316c6a70c61 0x1a9c34346318d4e) (w 0x190635386408c6b 0x18020ecc69103b1 0x199c2f346018d22 0x18ce33386328bcf)) (q (w 0x16ea31bc6670c6d 0x199c30345bb8cce 0xd661ac80168c0f 0x5a188c311002d) (w 0x1c1c00b430d861a 0xc0e18180168cc3 0x5a187c30f002d 0xd5400b43138626)))))) (q (q (q (q (q (w 0xd761ae801686ab 0x5a333c735002d 0x1de400b46738ebe 0x19e63b880168cef) (w 0x5a33dc763002d 0x1ba400b46878ed6 0x1a763b380168d23 0x5a350c749002d)) (q (w 0x541af40178da2 0x1a8e385835e802b 0xd7a006c00d06bd 0x1c8c35140118022) (w 0x2de0b580b686bf 0xc0a0b5c15d0cc1 0x5b418943038e12 0x190e0b286428627))) (q (q (w 0x1902248c1650921 0x1bfc333464182ca 0x199e38786728cc3 0x19e2339c72f0ced) (w 0x1c4c33d46778e4e 0x19ee38d86868cf3 0x1a72343c6e10d21 0x1c0c35046918e2e)) (q (w 0x5e36580168d3b 0x3400880150ee9 0x189414646a18f6a 0xa02352c6c70d47) (w 0x1d42353c18104ca 0x1f2a355c75709de 0x228c28d46ad8fd2 0x8ec02d83a70386)))) (q (q (q (w 0x1ace019827c8a37 0x1b2e1e483c7112d 0x162c2c381f910a5 0x170e46085c28da3) (w 0x1ba6125824303cd 0xbe2381c0ed0b6d 0x114c437470785c2 0xe7c1d183508e17)) (q (w 0x1cd6131893c8e47 0x1d2617e86e90ade 0x15b423583d51159 0xf5c08280b88ebf) (w 0x34409582650173 0x1ed437486da8ec7 0x1a3426d47678e56 0x205423c476b8c0e))) (q (q (w 0x3b4130828c8ee3 0x107422984788ef3 0x21be0ca84ac90a7 0x225e236846b0d41) (w 0xa3a451c5310515 0x1b405748ad8326 0x1844a348c18102 0x24961d680ae9237)) (q (w 0x251e040806d001a 0x23c4a9c083014d 0x255e1d1847e92ab 0x1c0a0dbc1b70235) (w 0x41c41a470381e2 0x25663fb85d4906b 0xaf24adc42508fd 0xab42da82bd8c4e))))) (q (q (q (q (w 0x257e08683de92bb 0x15ec2ba84cb12b9 0x2586265857492bb 0x1002430c10710c1) (w 0x246c3ba496388da 0x41c3ba49659182 0x83c2ca4967820a 0xc141ed420f841a)) (q (w 0x228c10749698612 0x1822105c20d0416 0xa2a106c23f0b6a 0xcdc1ff420f85c6) (w 0x97c107423f8aa6 0x18262628960841f 0x228e02c80c50235 0x16dc33180bf0855))) (q (q (w 0x164a4b0c63f0c02 0x165a4b5c4cb098e 0xcdc25a496d8ad6 0x25c601b830c92df) (w 0x20aa317c0570c5d 0x6bc1474973879e 0x25c60b3897092eb 0x16524bbc4590b2d)) (q (w 0x4d405549798ad6 0x25ee00a830e826b 0x25f62ba84d30a55 0x5400680110cf1) (w 0x10dc350497f8f22 0x15bc2c449818896 0x259c44b84009307 0x261e12a82fc930b)))) (q (q (q (w 0xd2a11fc3cf047d 0xecc3504989866e 0x15bc2c2498b8756 0x1dc63b887c8931b) (w 0x25c23edc5630fb5 0x189434249718022 0x11642298606931f 0x1164229863e9323)) (q (w 0x246411588e49327 0x11e2115c939059a 0xe9423f42cd884a 0x93412281e69233) (w 0xcc419c897a932b 0x54008867692f7 0x35418749978f62 0x266e097813c9333))) (q (q (w 0x2676198846d07fd 0x12ec25a8227034d 0xd2c0158342933f 0x268e06a83ea9343) (w 0x269623c882307bd 0x1452359c6b304fd 0x20542c941ad835a 0x158c2c9481588f2)) (q (w 0x26a61c88506934f 0x136418b86330d19 0x1c0c0cd828e9357 0x26b630185ff0b76) (w 0x26be03c818d03a1 0x122a4d8c5a90abd 0x26d623489b38752 0x26de27785630ffd)))))))) (q (q (q (q (q (q (q (w 0x54c0a882290139 0x4e609c80a89373 0x19824ddc393067d 0x121a4dec0fb01fe) (w 0x1144a149bf8836 0xae01586609287 0x270623c881307ed 0x156a4e1c093029d)) (q (w 0x11c33049c58b42 0xbec4358584938f 0xc42435c8cf05ae 0x3fc09249c980ca) (w 0x27362d0855e9397 0x273e0918043024d 0xa124e8c53d0935 0x61c24c49d3830e))) (q (q (w 0x12541f649d589c2 0x9fc2a3854d0b12 0x12d40e284b68a8f 0x2766249849893af) (w 0xfba4edc493092d 0x1ba446749dd863a 0x22cc23c42c38586 0x153c24989d69167)) (q (w 0x278627a859293bf 0x12b24f1c81d0951 0xf3c1f3481d903a 0xb0e161893893cb) (w 0x1f2a49cc6e905f1 0xf2c4e049e7889e 0x122a4f4c41f08a2 0x103c1ef49eb8776)))) (q (q (q (w 0x3d41fc440d881a 0xbec15882b2881f 0x119c4f542b18602 0x96413842b38b5a) (w 0x27be2d5848693db 0x27c61f3803507d1 0x25a24f9c06f1109 0xb5c2c34969884a)) (q (w 0x27de27689de93eb 0x27e61848307081d 0x120a4fdc5a11099 0x38c25944838776) (w 0x27f618e83ec8967 0x2d44ffc0e30605 0x28060c48282816b 0x25ba501c09b02ad))) (q (q (w 0x2816249896f8aa6 0x281e184830707f1 0xc0a504c12b0605 0xebc505c015001a) (w 0x28361908344875f 0x283e1818071024d 0x162a508c1ff0315 0x154c4154a1385ae)) (q (w 0xc2c183886e9057 0xebe1db83ae90df 0x280a158c2b10509 0xb542c243b788d2) (w 0x1a8e351865c9407 0x1a7a500c0e11401 0x285618583090ac2 0x35c0a280250241))))) (q (q (q (q (w 0xa5c07082b0804b 0x2de16b85a1016e 0x1562158c2970d65 0x21ae43586b38a76) (w 0x1c262d0876d0e12 0x31c50a864707c1 0x285612c83050612 0x2d40a2803107d9)) (q (w 0xc450a875c8063 0x168418185870a8a 0x1c2415086e705ae 0x285640787608063) (w 0xf8432387d313f2 0xc4224875d018e 0x1d1c38482a10dce 0x1db416b80b70562))) (q (q (w 0x168418183050612 0x154420140318ee6 0x1c262cf893a816f 0x24ee34f860f04e1) (w 0x211250bc29704fd 0x4ac0184a198542 0x2d41508a0e8063 0x158c3224a0f8ee6)) (q (w 0x1d1c20782590caa 0xf3c09b87610562 0xc1c1f583ef0a9a 0x1ddc192830b0612) (w 0x283c3738303016a 0x2d609587730062 0x4de32282590e8d 0x1d1c50482b71401)))) (q (q (q (w 0x1a7c2bc825704b2 0x1ddc18583090ac6 0x109443286b90c8e 0x1d743bb876512d2) (w 0xc0e15081228563 0x2d601880b50561 0x157a158c76d075d 0x25a615083af8b56)) (q (w 0x13bc48e891f0951 0x28062b1830b060e 0x282605a89690ee5 0x4da507c2590c89) (w 0xc2c184867f052e 0xa7c39941378ac6 0x157c09b886f1437 0x22ac3b441378b4e))) (q (q (w 0x4de2d38137143b 0x281a50fc5a70915 0x1da407a84ef13c6 0x156c422854f0ec2) (w 0x156e2d5830b060e 0x191433f886f1439 0xa5c399874704b2 0xc2c184829f0b56)) (q (w 0x1dbc2ad87770ac6 0x2d450486e7026e 0x4de3b980310eee 0x28721fec0f507f9) (w 0x16ac399855b897e 0xff2422c3af053e 0x1d821fec309060e 0x197c45c83fd08ce)))))) (q (q (q (q (q (w 0x158c185830904b2 0xa5c49943fd889e 0x21143b783fd0e8e 0xc2412c865e908b) (w 0x287a32fc5630616 0x156c3b742b18562 0x157c14f82b10e66 0x4bc09b88450b56)) (q (w 0x2d401887770ee6 0x9ca018ca090dce 0x13c20140b58b8e 0x13e2a883cf07fe) (w 0x31c1f088650cbd 0x218209bc3050612 0x12fc50042b1879e 0x1ccc2ab85a90ede))) (q (q (w 0x113c2a8884f053e 0x16842ab455b906a 0x1dda4f1c551108b 0x1544018855b108a) (w 0xe3c1ea80108ab7 0xd2c42c84050802 0x2166022804d0aa2 0x155a500c1070811)) (q (w 0x1262503c5510b4e 0x216425d4a0989ba 0x156c3b4833d0926 0x156e2a880310eda) (w 0xa5c3bb865f0e8d 0x153c2ae88b90b42 0x197e18483071152 0x12d40d289a90695)))) (q (q (q (w 0xcec24989211286 0x197c3b285a70a9e 0x156c3b080311156 0x122c1fe86e68cbf) (w 0x1cca1fec3bb12d2 0x13bc2588195101a 0x14e449383fd0ede 0xc2c184830704b2)) (q (w 0xa5c2af43fd8ac6 0xff61fe87470a73 0x4420b841513dd 0xff43bb89b50d7e) (w 0x1da43b285ab0eda 0x1f8a018c0310cbe 0x1d1c3738733032a 0xc1c14b82a1053e))) (q (q (w 0x1d841fec55f0612 0x105e32f87690ab6 0x158c3f1c5a10eed 0x224450ec457123a) (w 0xc1c2d4876f1152 0x1da401884170612 0xc62ad87610cbe 0xbe220bc15911a1)) (q (w 0xeac1a6455b900a 0xc601887728cbf 0x20d2448c09902ad 0xec4242483588ce) (w 0x282e0088a0a943f 0x282a4c6c4dd1319 0x814275476d8eda 0x282e1e9887c840b))))) (q (q (q (q (w 0x1db2510c4930935 0x28962348a2388c6 0x12f2513c31d0685 0x1232514c553066e) (w 0x28ae3b984410b56 0x13bc25881951435 0xc2c183854f0ed2 0x28ac512848a8963)) (q (w 0x80e10184ea9437 0x286e3b985ab1435 0x155a20cc4310831 0x28ae3b98a258b56) (w 0x10623b6c3a90ed9 0x28ac018853b0a7e 0x288a018ca1b0eda 0xec450d8031071e))) (q (q (w 0x12c42af40319436 0x155c4fc8659124e 0x1db440486e68edb 0x2026150855e8edb) (w 0x21ba258c4b10aad 0x15642a78769097e 0x27e432c89270962 0x1db439988090dce)) (q (w 0x27dc3b444b1942a 0x22e43628a1d0b26 0x115c184830707ea 0x1ddc2b180310eca) (w 0x145a018c4b10b42 0x213c3b0476d8d36 0x34c4ff486f8062 0x1d741e7886110fa)))) (q (q (q (w 0xa5c3738747026e 0xc43b085510542 0x21644cf403190de 0xf5c41541379242) (w 0xcdc2a881368dcf 0xc43f141378926 0x205c2cc40318962 0x1f8e2a886188963)) (q (w 0x1dbc42cc5a90aad 0x203a437c5510062 0x153c3b449f98b52 0x21bc3b0855707fa) (w 0xc6018876f0b52 0x2ba1fec0db10a1 0x27fe1dc886f810a 0x1562478c8f1022d))) (q (q (w 0xe442924a15852e 0xc744f24a1b8a56 0xc60188772943b 0x288e1ea846b0805) (w 0x125a515c3d50805 0x1524508c49b1422 0x28be1dd834c945b 0x492067c0cf1415)) (q (w 0x4c415a4a3180f6 0xad603683448263 0x199a519c7ed051d 0x1e0c008800d002a) (w 0x28d611085068ccf 0x28de0c0826304f9 0x25ca41bc241106d 0xb9442149738aa6))))))) (q (q (q (q (q (q (w 0xdc0c54a3985c6 0x126424b81fb006f 0x137442085830a86 0x158c40a4a3b8b3a) (w 0x260a51fc425147b 0x16f24c1c1e70596 0x1a1a520c0c10192 0x1bd40068011002a)) (q (w 0xea41d880109487 0x3d43f6828c948b 0x79a523c7d30faa 0x344cb42af855e) (w 0x111c21a89978f62 0x292e15d85789493 0x150c17e893d106d 0x10e44194a4d8a96))) (q (q (w 0x3e445681749067 0x180c2ff85bb0bd6 0x9bc0f8857a949f 0x2946358885d0576) (w 0x6ea529c383065d 0x1b2437e85f70476 0xa3c034806f0c42 0x3fc093816b00aa)) (q (w 0x57c0b1816101f6 0x16a4392812301d6 0x5aa034c0bb0542 0x23fc38c46c98166) (w 0x295e27784aa94ab 0x46a418c83107ed 0x249c2554a5980b6 0x4400a816a94b7)))) (q (q (q (w 0x604445416b801a 0x297e07a828e94bb 0x1c42464c8c907ed 0x61c4764a61901e) (w 0x29961e7887c94c7 0x1ca2533c5491115 0x16843944a698a72 0x29743864a6994d2)) (q (w 0x29ae30f859494bb 0x2472536c0bb11ad 0x19542074a6f889e 0x29ce14b83ae94e3) (w 0x5940b183c50c89 0x158c22b891c94eb 0x29e62a7871914ef 0x297e0b1816114bd))) (q (q (w 0x164c48e89f70e31 0x5940b08a5694f7 0x1b0c340829714aa 0x158c22b859282c3) (w 0x29cc38a816114ab 0x29a439687e30e22 0x1c6252bc4ef02c3 0x5842768a5713be)) (q (w 0x1bf20b0ca730e2a 0x1b0425f8a7514ba 0x14f42a78a790e32 0x29a439685630c32) (w 0x29cc38a87e30e22 0xa5c4d8416182c2 0x5860b087250c33 0x102237ec4250fe9))))) (q (q (q (q (w 0xdd4439471981d6 0x28da3fac4990936 0x1ca2160c2930582 0x36c43e416182c2) (w 0x111c21a816a90e7 0x115c53d416b8e3e 0x1c5453c872494af 0x2ec43e4a5d8b52)) (q (w 0x58c32283c304e6 0x584380816502be 0x29a62b1885d0e1a 0x29ce534861d14bd) (w 0x29cc36f82a10e51 0x157c4b48a5c94f3 0x1ca453986df0aba 0x297653486c114f2))) (q (q (w 0x1c54360856314ad 0x158c53a4a5792d2 0x1faa52bca5d14ae 0x1abc1508579056e) (w 0x58c21285630d3e 0xf140b2871f02ba 0x295c39285a914ba 0x5944b4871482cb)) (q (w 0x93c0e841658e52 0x237c40f8a5e94af 0x207e0b0870102be 0x5960b286df14ba) (w 0x47a2e2c41b0b89 0x108c4ab4a5d80f6 0x1c7c0ae886a92af 0xa840b2872d0e52)))) (q (q (q (w 0x576394881f0dbe 0x172413980690dbd 0x584380815f02c6 0x5942d0872c80d3) (w 0x161a0aec72902ba 0x14ec13782b70892 0x584380815f02c6 0x594396815d0e1a)) (q (w 0x297c30e885d0aae 0x1cb42d082a10dbe 0x1cb42d0855f02ca 0x15141f6415d82ca) (w 0x58e14e82fa82bf 0x10aa0b2c38f0919 0x57439445c986ca 0x1c7e2d48a6102bb))) (q (q (w 0x101401380430d91 0x1b260ae87110692 0x2874364833102d5 0xf3c2a8887d063a) (w 0x27120b5c15d0e22 0x10942e146c98542 0xc5c3168992903f 0x1b7c06383e314f6)) (q (w 0x15d426a855d0542 0x1cb438a8563084a 0x1c1400285a10b56 0x57438885510e3a) (w 0x5ac386871f0e4a 0x183c3fb81610e02 0x171c35d861710ca 0x57438885510aae)))))) (q (q (q (q (q (w 0x5ac034870c800b 0x1c442a88557000a 0x3f4373400582ba 0x14ac1c8850880d3) (w 0x1540df415d8a4a 0x5ae28184b482c3 0x1ca2271c2d709c5 0xc2c2484005800a)) (q (w 0x140e18586408923 0x812185c30b0c85 0xf3c05b420586fa 0x138e2d184e2816f) (w 0x1daa292c54f13ad 0x5b45264641898a 0x12e429e84bc8c87 0x12f626886428973))) (q (q (w 0x1b6a321c2d70e91 0x1dd236fc74300f2 0xd42373c74300ce 0x25c2380c41d0846) (w 0xc2c34f4705802a 0x65c02b81be8e1b 0x16c600285b0832f 0x2132388c0f51015)) (q (w 0x162a38ac56d086e 0x1f4c519471d86ea 0x3bc1fc471f8faa 0x1f9c3e54725879a) (w 0xaa41454729822a 0x2384255472d854e 0x1dae07783f68e93 0xf6a435c0e71331)))) (q (q (q (w 0x16f42d883510842 0x98414748e1800a 0x236c1ed497181ee 0x266635888210852) (w 0x1f2a0b2c165090d 0x204e21284771026 0x19024ebc52f13c1 0x1906289851903da)) (q (w 0xaba40bc8171239 0x4fc0a082290402 0xad2100c15302a2 0x116c2c94229863e) (w 0x18e419742af8ad2 0x116c22e8842856b 0x15241f6431f800a 0x11f41b2847893c3))) (q (q (w 0x19f6002867c949b 0x16ca44fc005113d 0x1400345b3800a 0x1b2e00286ca800f) (w 0x16da2dec0050b79 0x142dd45b7800a 0x180e00286028b77 0x17fa302c0050c09)) (q (w 0x142da45ff800a 0x17ee00285fa8b6b 0x25720ecc00503b1 0x14421495d800a) (w 0x836002820c9087 0x1c0a4b0c00512c1 0x144d64703800a 0x28e60028a38935b))))) (q (q (q (q (w 0x293a520c0051481 0x32c3ba4005800a 0x8c3168316949f 0x32c06b87748c5b) (w 0x16ec2f7819c94bf 0x17be3008662833b 0x16ec30145c98b92 0x198e29f85c08c03)) (q (w 0x29860ff81f50a4d 0x16622e5c5b30b95 0x3d4394459988ae 0xa3c29a84aa8e53) (w 0x29ce3128a6990da 0x13ec1728a6b1161 0xdcc38e4a6b8332 0x19b60b4866c86e7))) (q (q (w 0x1c7612c80f50519 0x29d631f8631065d 0x1f4219ec33d1401 0x2cc0934a798a82) (w 0x6544584a7b824a 0x1f962b187e494fb 0x1344266831d092d 0x2a062ef811694ff)) (q (w 0x1c7a541c4d71085 0x3d41fd4a8581ea 0x2a2602d81c0950f 0x125a15ac5bd0569) (w 0x784545c499006e 0x19120f0c4d1099a 0x35c08f4a8d8a06 0x2a4607b83f6951f)))) (q (q (q (w 0x48406b80cb061d 0x1762e5805c9527 0xa2a2e5c5eb0bfd 0x404200428b832a) (w 0x2a5e2a0827c952b 0x2a6614b829f03c1 0x29e44824a9b8abe 0x22d641088b4920b)) (q (w 0x13341e28a550d82 0x133c29287a709de 0x10942d487b109a2 0x16843dc85ab0f3a) (w 0x24340f044cd9536 0x13343c1890501b6 0x78637a884f0f22 0xf1451f895f0f95))) (q (q (w 0x223c53f8783084a 0x295436086c31042 0x13bc2d087b908ae 0x16ac3ce85250f4e) (w 0x16a43d884d1099e 0x1e420f0c1e11536 0x78654c81e1109e 0x11da266c2cf0601)) (q (w 0x4ec05544cf88ae 0x1fa43f686a48277 0x1496449891c89a3 0x2a1a352c7030bfd) (w 0x96c13746f588ae 0x116427c85928f07 0x1a2e2da868a8f23 0xfd23cec7030229))))))))) (q (q (q (q (q (q (q (q (w 0x14623d3c38313ae 0x64c2db47b189ea 0x107c39147b98bfe 0x16f23f6c47908fa) (w 0x15da482c0ef01e6 0x24722b3c5670572 0x7b4289495f8ac6 0x7843da41ed8a32)) (q (w 0x1ed61e2899883c3 0x284e2d284431425 0x2474296c52d0955 0x189c15f4a7989de) (w 0x1bc5474a7f8b6a 0x24662138918950f 0x16da547c0f90b6d 0x3cc08b4a998192))) (q (q (w 0x16c41ed4a9b80ae 0x16f419583f8953b 0x16c0e14a9f920a 0x2a8e02b81169543) (w 0x164a552c18d0975 0xc142d84aa78ac2 0x2aae1b485b09553 0x45c1c4801f1179)) (q (w 0x4b40a74aad87f2 0x1f2c2068aac955f 0xf141ef83e106d2 0x18a60ec8628881b) (w 0x19ca556c3291085 0x1242558c0cd00ca 0x2ace197869f0c6e 0x1a7a18bc633062d)))) (q (q (q (w 0x132434f42ad855a 0xe2c28946338996 0x8cc2ff438b8706 0x25b6171896c8467) (w 0x2ad612c81710fbd 0x165a55bc5bd0615 0x6f255cc56b054e 0x2aee14482bf03d6)) (q (w 0x2aae1ef8aab07c1 0x18fa55ec4910d3d 0x8ca55fc4290842 0xae43c14233846e) (w 0x20f60b9883c8f07 0x16c210bc2170119 0xd8c23b434f869e 0xa5414245b18b62))) (q (q (w 0x6542c7870c9583 0x12ba386c28f051a 0x13bc55e44af832a 0x150c24b458d8b1a) (w 0x2b0e274818a957b 0x79a197c195065d 0x78442d41e783c2 0x20160f0880490b7)) (q (w 0x16fa467c1e1119d 0x78416545bf83c2 0x23960f088e48597 0x248a44ec1e11139) (w 0x7843f5492383c2 0xb260f082c88fd7 0x190a006c1e10019 0x784368464383c2))))) (q (q (q (q (w 0x1ba60f086e88da3 0x52008c1e10021 0x7844a3401583c2 0x8ae0f0822a928f) (w 0x25ea4cac1e11329 0x78449c497b83c2 0xb0e0f082c29273 0x4da41bc1e1106d)) (q (w 0x784522413783c2 0x260e0f08982948b 0x156a100c1e10401 0x784382455b83c2) (w 0x7860f0866c8e0b 0x1740d9820f0465 0xab20d9c0310b6e 0x7c40bb420f84be))) (q (q (w 0xab60f984d88467 0xbe2336c0fb0ce5 0x3434e4ac58462 0xaf62da82bc958f) (w 0x34564c0150ce5 0x2b2e1d883a9148a 0x2b1a566c4ed0a51 0xbe2563c0150022)) (q (w 0x1982567c805106e 0xbfa568c00d002a 0x5f40e94ad3906e 0x9ba56ac29d0ab6) (w 0x445644ad78a62 0x31c3a74ac9801a 0x2b5c2bc4ad98dde 0x67e0cf81ce95af)))) (q (q (q (w 0x20c56dc12d03cd 0x2b7616581450282 0x2aaa56fc3a708ed 0x1f4c3e04ae18046) (w 0x14e04b805295c7 0xd1a100c12b0401 0x3843434ae586e2 0x159431e4ae781a2)) (q (w 0xf8457082728c7b 0x2b460088ad095c3 0x1462570c82115c1 0xe0c1a84ae989e6) (w 0x11f44298a4d120a 0xc1c22b810d018a 0x55402481528707 0x2b3e0968ace95d7))) (q (q (w 0x2bae567880515d5 0x91c576cacf0281 0x93c0454aef85f2 0x2bb409e82f906f6) (w 0x74a1bdcacf100a 0x2bb60c082c1106e 0x2012100c0fb0401 0x58e0b18301048e)) (q (w 0x2bc605f80c50b79 0x1652182c3051179 0x4c1004af389ee 0x7c60f8826e8403) (w 0x5d257ac4dd1579 0x118c5214af783de 0x1f2c1c183f495f3 0xe0e1e288b90ce2)))))) (q (q (q (q (q (w 0x86457dc1f30579 0x269c2bc8575054e 0x2bf62b184250f92 0x22e449386c514f1) (w 0x2c063e58aff8cb2 0x24742c989f70ea1 0x2c0e0be88ec93ef 0x2c1607d80ff0ee9)) (q (w 0x22e435886c515f9 0x2bf622b87cb0caa 0xb3c0bf817906f5 0xdee21886a082f3) (w 0x103a583c24f0db5 0x11a4350481d903a 0x2c2e0ac86da9613 0x1032586c0ad0db5))) (q (q (w 0x188c41085dd1172 0x3640bc4b0f8c3a 0x6ac3738aec9623 0xa14068817f0e56) (w 0x2552589c181059e 0xb7449a495580be 0x2c5627481e6926b 0x79a49ac1811269)) (q (w 0xb2451b894511da 0xb260e781d3043a 0xc340f386e7033d 0x126c4768265006a) (w 0x28dc142894504fa 0xd60c0872b0356 0x67e03780630ce5 0x1ec2af853d0b7d)))) (q (q (q (w 0xb222dfcb131212 0x16fa164c18110d2 0x6340e745bf926a 0x24d6540865c90d3) (w 0x7924aac24912a9 0x79622a839f0652 0x552441c4251105 0x1acc4fd4a378256)) (q (w 0xc6c10146b38b42 0x14f454b849b0932 0x24ce0c0855d1266 0x15724fdc4d51505) (w 0xa060c082810a82 0x1a1a540c0790db9 0x2bb4033807301a2 0x1a42370c2810dc2))) (q (q (w 0x2bb4033807301a2 0x19c3394a838e2e 0xb3c576817f108e 0x2a020bfc4250e5e) (w 0x1cbc4e08aed02b2 0x3d41e28afd08ae 0xa043708a8302fe 0x5fe58985bf1266)) (q (w 0x1a9a140c59f0abd 0x1a9a2cfc68715ce 0x1aca343c69101a2 0x211c00b46a78836) (w 0x270200bc15905ba 0x1a9c07a801708ae 0x1e4140859f0d0e 0x5fc164806700e6))))) (q (q (q (q (w 0x5e2df8b13078a 0x21a20bfc0fb0d39 0x110400a428182de 0x35c34e42c98862) (w 0x28c44868a7b01fe 0x167e00b875900f6 0x16fe00b83af0eb1 0x3d42df8afd0e9d)) (q (w 0x5c3ad859f0dca 0x167c4e687588b3f 0x744784017802e 0x8542ca459f87c2) (w 0x16fe35c8574842b 0xf82343c4b90f55 0xa4c00b46a7803e 0x1b8622184868d67))) (q (q (w 0x5c359829f0eb1 0xdee220837a802f 0x1ace26f831b093d 0x21a6217843f158d) (w 0x161417d84e91009 0x19b607f866c91e3 0xd241a6838d067d 0x24ce27684b8867f)) (q (w 0x29ee07a8b0f0e39 0x1a8251ac3331469 0x206434c4a818762 0x1774432840c8d33) (w 0x103630786170fa6 0x2a0e06388198f9e 0x2062563c5491139 0x274240cc0c701ea)))) (q (q (q (w 0x1f2a573c1830642 0x109422b88c3116e 0x230e3088114916f 0x6a257ec2a31461) (w 0x2c4e0e981cf043a 0x51e57781470281 0x2baa577c9f31609 0x28c2575c24705ea)) (q (w 0x6ac4088aef95de 0x1fd624987f4962f 0x3fc07d89f30d21 0x2c5c0d588110b56) (w 0x1a460d588111462 0x1034147828111bd 0x9640638773161e 0x42400480e88503))) (q (q (w 0x2b3c0a141098166 0x1c7217ac24705ea 0x116c26a8a390c4a 0x23141c0865113e7) (w 0x106c1bd83df1016 0x2a0c15b82bb028e 0x31c3dd85630212 0x1dcc39586f90b5a)) (q (w 0x9ac1e283f107b2 0x2c5e0758691002e 0x2c6621484211085 0x2314328845d13e5) (w 0x27ce20d83df1016 0x23ca58bc5ab162d 0x1540ba81170046 0x5bc2da81cd0bd2))))))) (q (q (q (q (q (q (w 0xa3c46f82e5031a 0xaec587840d0e3a 0xbdc12c8a830572 0x31c07583c50ee6) (w 0x16ac00b81ab105a 0x27cc0a348f3962e 0x42454182b70576 0xa7c2d4879f0ac6)) (q (w 0x1d9438b8ad90dde 0xf6407588f30f42 0x5c13583c507e2 0x8c2cf41098d22) (w 0xb942da85e902ea 0x2c3c206871d11be 0x3d454182b90576 0x1dcc37c80c7028f))) (q (q (w 0x16ac00b81ab078a 0x53c1cb809c8b3f 0x93c0338acf02a6 0xbe40e782470482) (w 0x237c170818d02de 0x103415b871d051e 0x96407a8a83161e 0x1c5c56c86ef053e)) (q (w 0x4242cf87a10eca 0x27600b826b0d22 0x27604e88030f7d 0x15e43e482b70e0d) (w 0x1ac4362882d0213 0x94432a88b9018e 0x115c2d787cb1016 0x109423881ab0ac6)))) (q (q (q (w 0x27407581cf8f7e 0x1ae4084459f802e 0xf7c32388650fee 0x158c1e28a5d0176) (w 0x11c42d7845704a2 0x20b437c87bf084a 0x42604e859f0356 0x27408480f5039d)) (q (w 0x1a2c26c4109802e 0x167e0638710839f 0x16d60c187f51625 0x158c52a850d1189) (w 0x19da345c425078a 0x35c065812501fe 0xa7c37b807b121a 0x56c2f386028d23))) (q (q (w 0xb8c32a83a714a2 0x1f2c4e0881305ca 0x208454e47f58d5a 0x11dc3ee866b09aa) (w 0x19ac34584768fbb 0xf7c32388210fee 0x1fd2345c425078a 0x96422b8425078a)) (q (w 0x28fc2778a528feb 0xf141d3815b0cb6 0x17943ee8457084a 0x3e452080070c72) (w 0x1a2c06080c90fea 0x1094348856308ae 0x16a404e8017078a 0x19ca31cc0310212))))) (q (q (q (q (w 0x3fc07d819f0b6a 0x1bec08485a9053e 0x18e437d8a310c72 0x1c420cfc109053e) (w 0x31c21285b588ae 0x1a2e22b868a8c73 0x1a460ac83a708fd 0x1b74147824f135d)) (q (w 0x1ca432e81590c4a 0x115c12c80f50f96 0xa7c0cf80c70c72 0x276084809d002e) (w 0x4261ef882308ed 0x1be40d5882d15dd 0x1f7615b87ce833f 0x1dcc0d583c5028d))) (q (q (w 0x67c3df8017018e 0x1fd622b880a828f 0x5a60b381690395 0x51c14f809d0abd) (w 0x51e1938932813b 0x293a409c85d15c1 0xbd2411ca5d150e 0x11bc1ab84370116)) (q (w 0x2bac567814f072e 0x2b54123824f05de 0xfc44118a8705ae 0x108c45e42f58e56) (w 0x204c1f083df0006 0x25405643579042 0x1a8e35187ca9047 0x22f62d284570f41)))) (q (q (q (w 0xb9431448f3813a 0x237c55c81ef057e 0x171c36288190fd2 0x15c43e5865d1172) (w 0x1fa607a86298ee6 0x27400b819f11e6 0x23ce4df83de833f 0x192a486c6e10f41)) (q (w 0x1e82499c19b0656 0x118c35049af8d7e 0x201456949bf936a 0x58e0b182d5058a) (w 0x1e8448689af137d 0x26be12086d0921b 0x6ac37c882d02c5 0x26fe0cf872b013a))) (q (q (w 0x160a2f0c5b70bc1 0x160e273831b157a 0xea4350856d13e9 0x1e8422784890762) (w 0x29fa244c7a10886 0x28c615389f383de 0xa3c3e788df0422 0x1a8c32e86250b8e)) (q (w 0x96407a84890f96 0x26fc0cf809d0ae2 0x2c1c17e4a4f802e 0x1ca4351815905c2) (w 0x96407a82d708ae 0x67c4df80c7149e 0x1b020cfc09d002e 0x16840cf49bf9026)))))) (q (q (q (q (q (w 0x2824393409d813a 0x201417d472782ce 0x161c44f8aa6949f 0x1f3c46f82b703de) (w 0x197445c85c70d8a 0xb8c20d841d0846 0x115c351880b07ee 0x227e12c80c7078a)) (q (w 0x19742c385c70fb9 0xf1440583f70836 0x2742af47dd818e 0x5cc55a4a51853e) (w 0x24ce07c893294a7 0x233c17d821f0da1 0x1c2616b8708843f 0x191c312820f14a5))) (q (q (w 0x9cc0b98ab70ca2 0x96432885c704e2 0x29764028152841f 0x1bc253fc3330975) (w 0x2a0e2af82a11156 0x12d40c683270c95 0x2aec1374a87896e 0x171c53e82e314a6)) (q (w 0x2a7612c86250bf2 0xf1420d85b107b5 0x1bda2d8c4570062 0x1b1c2d88a3b14f2) (w 0x2a7432886750d0a 0x6542b884571192 0x3242d9862704d6 0xf1412c89330062)))) (q (q (q (w 0x21dc56c45b18182 0x16c613582d70b62 0x185c0d988650d4d 0x294c13981bd037e) (w 0x18742f98a7d05c6 0x65412c80311026 0x208447986ee8367 0x232430e844f08ae)) (q (w 0x16c40d980f712e2 0x6541e282591266 0x157c41682a11506 0x14e437245b194a2) (w 0xc0416d88048d4f 0x202435342db85f6 0x2ec0d943018b62 0x232407580f70246))) (q (q (w 0x168418045b19266 0x1a9e0ac88d88603 0x1c6c16b86e905f9 0x227c2b782e10dae) (w 0xc43ee86ad02b2 0x31c22b80f50e52 0x21de0ac8a588e37 0x227e0ac88d10f8a)) (q (w 0x2b32468c80505f9 0x1b3c2558255077e 0x23242ea85350d4e 0x236607a81950e3e) (w 0x1f2c29a8a5b0cb1 0x1aac0ca80f51192 0x29ea479c3c50ea2 0x6bc08b4a59818e))))) (q (q (q (q (w 0x232432e88df0bbe 0x3d412c87cb081a 0x1f2a52dc0c7078a 0x6344904935926a) (w 0x1c342ea4a7b864e 0x5c40d78605022e 0xb8c172828f11be 0x96452c8b0f081a)) (q (w 0x296c06383c501ea 0xda52dc0310e1b 0x24fc24b849905aa 0xc02541c4dd05ab) (w 0x21142a785a10e36 0x3d434188d88e37 0x115c1e2875111e6 0x106c05d87108d07))) (q (q (w 0x1a0c168884d142e 0x153c2a0853b0b42 0x1c6c422830108ae 0xa5c16888f08d07) (w 0x1a0c39886ff109b 0x14ec2d08a510e36 0x296c1804683908a 0x10bc4da8ad08e37)) (q (w 0x206415b8587087e 0xc04528871b0e76 0x2114018853b0b42 0x21a44f743018d06) (w 0x168435f8755136a 0x1c5c426874e8e37 0xa5c38d47178b42 0x14ec38b85a10abe)))) (q (q (q (w 0xc061808683108a 0xa3a341c5a11429 0x3d438bc259161e 0x15c1cf89609033) (w 0x270423e895710a6 0x177c06283c50232 0x1f2c3e986690cba 0x31c40c484d88ae)) (q (w 0x1b2407a86f29033 0x45c4ba88de90d3 0x19142ea860f0c3a 0xa7c39f82590c66) (w 0x18ce06384c90996 0x1b2437983c5138a 0xc0443486830ea6 0x12ac144859a8d07))) (q (q (w 0x195433f86c107ee 0x19fe2d088088b37 0x2a5c0ff8721149d 0x1d4c1688585052e) (w 0xf1422b859b141e 0x168426484c70996 0x131e2a787a50a76 0x14ec26387090f35)) (q (w 0x237a180c3010d06 0x3d440c840d0362 0x2024378440d818e 0x1bda263c5a10a9e) (w 0xa8441684bf1506 0x14f429d8297053e 0xc04263855f0b42 0x1cf2263c5a1108a)))))))) (q (q (q (q (q (q (q (w 0xa5c14f87510e1a 0x1684018854f0abe 0x1d5c40082d48997 0x14ec2b884bf081a) (w 0x132c2d080310a7a 0x29c2206c29f052e 0x163c25284a3141e 0x1f74587871d051e)) (q (w 0x1cc407a80c704b2 0xf1414b829f081a 0x132c2d080310a76 0xc0442284c7139a) (w 0x7ee0fd818a8603 0xa5c3a980f50c65 0x19fc37989cd078a 0x13fc29443018602))) (q (q (w 0x1a844c58995081b 0x128e395856d0ade 0x63417e8a350975 0x115c35188c905c2) (w 0x129616b83c5150e 0x1f4c0ad866915bd 0x1c46388250bca 0x115c01883c5056a)) (q (w 0x202c0608193098f 0x132e12c83c51192 0x132c07c80f7098d 0x29040188701098f) (w 0x79a265c0310192 0xd540ab8097812e 0x1a842378089010e 0x514096812b025e)))) (q (q (q (w 0x280a043c72b0282 0x126418d80370946 0xde24984dd092e 0x132c044c20f07bd) (w 0x10dc22586a10702 0x1d0c01883c50836 0x11be1808457033e 0x1a8417e821d14fd)) (q (w 0x15b42b7880503ce 0x160c2c5858709d2 0x129407c80f708de 0x1d6412c872b05ae) (w 0xa5401b87bb0926 0xc0437c819f0f56 0xbc2be81448947 0xc84017c49b092e))) (q (q (w 0x222208ecb05023a 0x63425d8395045a 0x8b61f888c9150e 0x2ec2658381010d) (w 0x67c3a1808787e2 0x2a940df44a588e2 0x22a40b9801f064e 0x17cc32a8aab07c2)) (q (w 0x11bc2528813041e 0x47411680f901ee 0x1d0c37c8031078a 0x11c42498259033e) (w 0xc043d587bb117a 0x128c2d182ed05e6 0xc0437c82950eb2 0x15b40b286a0845b))))) (q (q (q (q (w 0x110c509858709ce 0x128e3d085a505ae 0x11ba116c301045a 0x115c26380030002) (w 0x106c180819f0e86 0xe21b86a10702 0x16142c387bb09ce 0x8b429d82d7127e)) (q (w 0xc0437c82950eb2 0xa237c3010946 0x2322001c3010896 0x6b2263c0f90326) (w 0x1a6c1ab827309ea 0x195432c841d0b8e 0x1f2c464880b0cba 0x6b61e28259098e))) (q (q (w 0x108c20e838b14e9 0x195434b83df1152 0x6b407b8813041e 0xc2c484d3094a) (w 0x131c01886f9023a 0x67c3a18259117a 0x1eec3d083c50602 0x168c2d282ed05e6)) (q (w 0x8b429d853d08de 0xc0437c82950eb2 0x87e16b821e845b 0x1eec116872b0006) (w 0x67c3d5826b006e 0x1cac16d43578602 0xd5c3ac82db85a2 0xc044868301045a)))) (q (q (q (w 0x13d41cf851886af 0x202c32c84cb0d36 0xf1412c84c70f96 0x3dc25280888717) (w 0x964263838b01d6 0xc40cf8743078a 0x132c39187b08113 0x96426380311482)) (q (w 0x226c1f0438b878a 0x208434d838b035a 0xf143e586550cb2 0x7c0e141ad8062) (w 0xf8455585f302e6 0x3dc252820f1026 0x22420e81ad01d6 0x96426382f90462))) (q (q (w 0xc40cf8743078a 0x26fa044c7ab0926 0x15840a285970176 0x23b407b858903fa) (w 0xb8440286ad09d2 0xc24982d70112 0xc41e28259098e 0x67c3a187ab0e56)) (q (w 0x168c3dd88bd045a 0xc041ab85a50f42 0xc8406b802e8007 0x2c14032811e805f) (w 0x36442381850eea 0x1940d280528113 0x1dd40f38b050676 0x211c044802f04c6)))))) (q (q (q (q (q (w 0x124c168872b0fa2 0x1be4001875900a7 0xc041ab822d0f56 0x9ac01b87aa8007) (w 0x22618086f9053a 0x132c334839f08ed 0x131c3e5880b0fa6 0x6161e2845704b2)) (q (w 0xf6c064834f0995 0x96426388211026 0x115c0c280f7078a 0xabc53a41858062) (w 0x11dc1d187a70a22 0x195433586c11152 0x9642638031030a 0x5aa0c2c3c508ae))) (q (q (w 0x15bc35081e70666 0x161c274853b0ada 0x61420d85830b16 0x2243dd849305ae) (w 0x20b43d5872b0006 0x11c404340898602 0xf1422b8259098e 0x19740d880b4810f)) (q (w 0x9641e287cb1192 0x125c561849a816b 0x83c1f0831502d7 0xbc04380b501ee) (w 0x614249841b023a 0x168c17682f30f76 0x20b412c84c70112 0xc01883c5053a)))) (q (q (q (w 0xc0413587ab0df2 0x58c3a1408988ae 0x1be40b18036823b 0xc0413587ab0e56) (w 0x106c10f40378112 0xc01b87bb030a 0x474180872b0112 0x224180872b0df2)) (q (w 0x1ab41708086806f 0x61420d8457016a 0x2ec10783e0810f 0x3dc0b583150246) (w 0xb5c0178b05010e 0x115c1358743098e 0x124c2d187bb078a 0xc37c8089006e))) (q (q (w 0xc0412c87ab0062 0xbd40178b048007 0x124c001807b08e2 0xb5c3d586f90112) (w 0xc042518301006e 0x1be414a82da8007 0xde14a8052805f 0x994029c0650ee9)) (q (w 0xa1413f811f0312 0xc840c4849a810f 0xbc01b87aa8113 0xc0437c80030eb2) (w 0x28842e286d08007 0xbe17e81c70482 0x265418d8a1b0e09 0x150c24c84970ada))))) (q (q (q (q (w 0xde26e893f131a 0x2c0c41b81e10395 0x2d624982c10302 0x195420d857d1169) (w 0x6163358476823b 0xe18087b30005 0x29e20d2c72b006d 0x2a7434281ad8d8e)) (q (w 0x6cc06485b30c4e 0x115c0d9c8c901ee 0x6540188571121a 0x24cc3d9819f0e86) (w 0x1be414a875904b2 0x6960d287bb078a 0x115c17085611129 0x1cac48682fb11e2))) (q (q (w 0x67c3a1819504b2 0xb6a0e3c1a50f66 0x6960e38759034a 0x1cac25f80370f75) (w 0x1cac0b186f8838f 0x6940e38743105a 0x6ca0b1c3010006 0x1d640ca8259098e)) (q (w 0x1be401883c5052a 0x6963d9819f0e86 0xf140ca82590b61 0x1ecc0cf87430df2) (w 0x15c42d187bb034a 0x21b43fb8a788367 0x3ac06c808683c3 0xf140ca8aff07ee)))) (q (q (q (w 0x1d643d9819f0e86 0x1be42b881a50366 0x260a043c5a30f76 0x145c23b84d30836) (w 0x19643e9869b0cd2 0x3ac17a41a58e56 0x1b6c1d381a507ee 0x8c41278241048e)) (q (w 0x1eec39583c515aa 0x1ec2d287a10b46 0x21c25f8743105a 0x168c45e87bb09de) (w 0xc18086f902c6 0x9ac152400385ae 0xc08580878356 0xb8452c41638602))) (q (q (w 0x1dcc3d982fb034b 0x58e180800302c6 0xba0d9c4570911 0x1a8c32a82e11042) (w 0x3d412c81b30f96 0xa02017c72b078a 0x3d40d9893500aa 0xc0401787b3018e)) (q (w 0x1eac0b187430006 0x115c356402f8602 0x7f632186da82c7 0x1ecc2b8884d02b2) (w 0x83e07a872b0ee6 0x139c0a286e90115 0x20fc50984430ade 0x1cac17e820f0f42))))))) (q (q (q (q (q (q (w 0xdc3dd88050176 0x83e2498a630e56 0x1cac22b889f03f9 0x88419984b883fb) (w 0x139c36886a10c9e 0x1cac38a8a130886 0x1eec17e81fd0f42 0x224107872b006e)) (q (w 0x124c53188050926 0x1eac180872b0006 0x7f6180802f0eb2 0x7f43a182930069) (w 0xb5c180802f0eb2 0x42c0d582a4805f 0xeb44b241fd8602 0x4bc09580850d42))) (q (q (w 0x474107c141028a 0x1a9c36d80bb0926 0xf141fb865d0bbe 0x15f444c83dc823b) (w 0x9ec477421f8836 0x474249821f041e 0x177c41086a70db6 0x3d41fb865d0caa)) (q (w 0xc1e282f703fa 0x16943d088bd0f56 0x1d6208ec02f0602 0x1dcc3d980030e1a) (w 0x24e436d41fd8602 0x1ab442682e102b2 0x2ec13f826301ea 0x1cac3b987b30ae2)))) (q (q (q (w 0xb8407a8162841f 0x58e36d872b1272 0x15bc10fc2e70e69 0x7f4107889f02c6) (w 0x168c3dd88bd023a 0xc0400185a50f42 0x1fa43ac411d805e 0x18a20b1c7b30526)) (q (w 0x1d620fec0f50f66 0x1d0c0b181fd016a 0xc0445e872b0006 0x2d416b811c816b) (w 0xbe18087ab005e 0x1d6405ac1951031 0xc043b987b30006 0x1b6c11b81bc823b))) (q (q (w 0x16ec321816f0c06 0x1ecc05d80c50506 0x1b42107c72b0ee6 0x1c4417e841b048a) (w 0xb9427787bb041e 0xa44255832b05c2 0x9843128927095a 0x17c412b853504be)) (q (w 0x1c7c464865d0cb2 0xc0439583c50f96 0x6cc0ca800301ea 0x47608e8301038e) (w 0x67a0d9c0550689 0x4743a183010f66 0x7f43ac411d8602 0xbc08e88bd0006))))) (q (q (q (q (w 0x654580419f8602 0xd20e3c4bf01ea 0x67c0e3874302c6 0x168c3dd88bd0006) (w 0xb5c180802f023a 0xbe4d782fc8007 0xd646f8af70f9d 0xc6c457411d8bd2)) (q (w 0x67e1d5840c82c7 0x14aa029c07100a5 0x14f416a41c783ea 0x7d62ce84dd0a76) (w 0x12620fec59d0aae 0x16220e3ca8b038e 0x51a107c56d086e 0xe8423e4147831a))) (q (q (w 0x8b62b78b148443 0x162a02bc0570231 0x8b61658587045a 0x112c1da808506fd) (w 0x9ba11bc4e70636 0x5b4393425f82e2 0xa762d389ea8503 0x172152c3090d95)) (q (w 0xc1c15a405d8062 0xb061498aec856b 0x5e2165c30714e9 0x13144fd41798526) (w 0xb6e14a8b1085ab 0x151a17ac2a511c1 0xb7407282850892 0x80606582008603)))) (q (q (q (w 0x14a2183c3c51349 0x2be2184c3ab0a02 0x110c37081650d7e 0xd5e2318b08869f) (w 0xad21bfc5430b11 0x12b21c5c4f509de 0x186c2ea43a1931e 0x1036097815287bb)) (q (w 0x192a21bc17304e5 0x112e07a881d0a6a 0x6ca237c1950f51 0x118c24341b3864e) (w 0x3fc0bf4489885e 0x3bc461827281ff 0x1f1408a40ef84ba 0x5ac019894c82ff))) (q (q (w 0x124c224831d1116 0xd5c243425d85ae 0x128e3d085a50d7e 0x129617e82430da1) (w 0x512251c43b0945 0x199a265c08101c6 0x222a217c42f087e 0x1114350443f8926)) (q (w 0x168446944338866 0x15a42084445853e 0x9c2208c45b0796 0xf340ce451184b6) (w 0x51e0a38830833b 0x27d2295c6f50e3e 0x14d621d85c10a8a 0x6722a2c0d30cad)))))) (q (q (q (q (q (w 0x291c38f83f705ca 0x67607a80310fa6 0x3d43e987f70a55 0x1b1c2cb452b88ae) (w 0xa7c46945478c4a 0x15a425187868ad3 0x128e00184710b4a 0x8bc2b4cadb02a9)) (q (w 0x18322bec391071e 0x7ac11e84c30c6a 0x145c28982770412 0x1a540b784ed0a0e) (w 0x14ac0e684b90c1e 0x44107833b09a6 0xe742d187bb0afa 0x29c056802f010a))) (q (q (w 0x68c4aa808f100a 0x132c2a2824f0eea 0x56436d82d70892 0x128408b811500aa) (w 0x1e1c39581ab01ea 0xbe25187a10006 0x1e84017852b0ba9 0x1d62017c4450946)) (q (w 0x1e1a017c02f088a 0xbe017800304ba 0xbc0d1c5a11155 0x1041fd402f8df2) (w 0xbe0d1802e8083 0xd7c00880150619 0x15a0f5c3250646 0x11244ee405781e6)))) (q (q (q (w 0xbc05d80030f0e 0x160b88004805f 0x3d438f80410339 0x68c01740418fa6) (w 0xc412c8004805f 0xccc1d6839a800b 0xf2c1fb419d812a 0x2a4212ec45b041f)) (q (w 0x63c4584323879a 0x23c054439b85ca 0xdb41c880108153 0x3e607c88ac86db) (w 0xa342cb83f30b19 0x16ec171856b12f2 0x96407c87f714a6 0x45430889ec81f3))) (q (q (w 0x111607a86a687e7 0xe82251c44913e9 0x14dc325828f0a66 0x6541d0c0f50896) (w 0xd7e1af83108897 0xd2228bc19503c1 0x246c330456b866a 0x17bc215457d9182)) (q (w 0x160e02c89048857 0x13f22c2c0591201 0x14bc3e685930432 0x1636131893889fb) (w 0xeb4568458f85c2 0x152424e4597876a 0x167627782ae8b37 0x16f22d3c0f7151d))))) (q (q (q (q (w 0x208a2d8c0c3017a 0x1e416045c5875a 0x5e607281788bcb 0x8ba2f4c31d068d) (w 0x222a04dc5010136 0xd0a117c16702da 0x32280c34d008e 0xfea2f7c3ab0766)) (q (w 0x1daa079c0f30656 0x8ec550460d879a 0x15862b08af28c23 0xaa24ac4950505) (w 0xffa015c127139e 0x13fc47c4627879e 0x18a6063811489ff 0xd4c1d9850914c1))) (q (q (w 0x63c3dc450983b6 0x5bc24784988c67 0x17dc49381bd0956 0x192e1b584d88c87) (w 0x30c3198703051d 0x69a327c259017a 0x69e25b84b500a2 0x195e29d85411279)) (q (w 0x22a33fc53d1139 0xb60a18141005a 0x199a232c4651365 0x121a341c97f0006) (w 0x110e2d2844308ce 0xf8a34bc1010249 0x177c062811b003e 0x1a8e33588210cea)))) (q (q (q (w 0x6e08c801b0229 0x4660cd832b0741 0x4c62b782c50261 0xb162a9833309fd) (w 0xffa12fc2bb04bd 0x136a1d0c30f0622 0xbea26dc6050d1e 0x9440b444ff9246)) (q (w 0x147628e88aa82d3 0x287a22fc66508bd 0x30454c46658882 0x1afe1e483de8d5b) (w 0x244a364c2a11361 0x1264275816d02ce 0x7760b6816703ba 0xb52365c2e312f1))) (q (q (w 0x2c3ba46d185ca 0x19e2370c00f0026 0x222c3878003101e 0x59c007800b0026) (w 0x1b840ee85a102da 0x20320eec50b02db 0x10f450e46798b56 0x1c162a887748dc3)) (q (w 0x1c2605f80c50b75 0x1164386c2d50ae9 0x89c283471188a6 0xc4c28584bb096a) (w 0x1c140ee8359061e 0xd643f186a08e2b 0x1c860ee835d06aa 0x227228bc4bf0a2d)))))))))) (q (q (q (q (w 0xc4c28588eb0b42 0xd643508705061a 0x1c9e0ee835506ba 0x188431289270359) (w 0xa3c0758404835b 0x113c0d6473584b2 0x12fc0ca87350742 0xc4418787270cc2)) (q (w 0x1a7438a867b0e0a 0x22721d0c1dd0e42 0x19ee18683130a16 0x1c162b881dd06aa) (w 0xc4c382816b0ce5 0x7740d5826b061a 0xc4418683e68e2b 0x1e41e0472183ba))) (q (q (w 0xc3428583430692 0x7741aa8359061e 0x1c8421e87150cc2 0xf04341867a8783) (w 0xd641aa835d0742 0x153c4cf43c183ba 0x1a0c07283ea8cf7 0xc4418687050ce6)) (q (w 0xd541ac835d0742 0xd761e0869d03ba 0xd0c1d0c8811139 0x62c01483468783) (w 0x227424b81ff06e2 0x1a0e27a89a68ce7 0x265c382c00d06b9 0x1c561d88a45002a)))) (q (q (q (w 0x2352054c0610151 0x184c13a85310a6e 0x21743588ad684eb 0x184e213847e8a63) (w 0xcc18e8a2d0b81 0x5841a4472193ba 0xc7444e41618bee 0x22fa39ac53d0e4f)) (q (w 0x1e9e07a876b832a 0x288a3d8c6570ab9 0xcc0b547b9820a 0x1f461e989a28f9b) (w 0x7aa230c4611455 0x14842ab41eb88d6 0x1f8e21a83e88fbb 0x1f6a168c2d10405))) (q (w 0xcc400647db88ae 0x24dc1fd47e992f6 0x200607a87d3150a 0x14fc29e88330e4d) (w 0xe4f 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,16979255381),(2,51509734987502575367690101888523583492),(3,1769950938648330244),(6,119860593524869),(8,119860593524871),(10,119860593524883),(11,761166616981053492),(13,1261025489527685125),(18,990895282383405189),(21,59546385774528471940349992),(22,8117486230121823289488),(23,1139537711398584407),(24,67),(26,93098061391700600899706884),(27,1153060609002537122),(32,124825354434387695450136580),(37,113260906021007),(39,1121518367436087431),(41,136349710696585),(43,10330568516987066195975),(46,885524789128048197636),(52,127008022667411),(67,1116994422614433833),(68,15168086149),(75,837764099563708551),(77,8892262993116286804134),(78,1157518020081016917),(84,114358941220999),(90,262474421378472006061092315161),(91,1121518367436087446),(92,968371786755506323),(103,14295441555),(119,26296092093637178211598355),(121,12618036868861837647879),(124,562197980030401761929108918074421891186692),(127,810732055700734004),(132,29319919527918515348176916),(140,468430991934038023),(142,117277168079803543099482116),(152,1139515171880190099),(154,8154397726069541183630),(155,136904701567144),(156,8154397711225463095432),(157,8154397733217776050318),(163,945889561694426729069674815510),(174,9445818463007295275182),(175,1130524467044843668),(176,128455674127470243116007460),(177,16980394189),(178,140752589652175),(180,132503500562595),(181,9335070422577039343748),(182,1966243),(186,1315075283132653572),(187,1315079681447600132),(188,117110136447138),(191,1589788262325731348),(194,1873550777609060432),(197,810742502202318980),(203,89464348038143194538647559),(206,1071983719807049873),(207,1153054011261837488),(209,16980582631),(210,57730118988202070772195353),(211,9076870067985174610088),(212,126455515504774),(214,11474383777786751598630),(217,114362363207689),(219,84626615338611193600483348),(226,1121523314164293729),(227,77380144848953566018568360),(231,33853944816841031409844268),(236,1806001728584532012),(238,1335409),(240,15237519568823500128294),(242,34155954870289456265691158),(243,102266259734690),(245,1004420928699482309),(246,13577312605488242360365),(248,11363685274753373192237),(250,9335174033410109112488),(253,851279296895164548),(254,1139547611097104552),(256,122060555886739),(257,1135039063399170237),(258,138554573168781),(261,210027525054511),(262,33853833920188962826453008),(263,1540282755714834454),(265,170427658133519),(266,1720442132025958439),(267,1216014784571498502),(269,128452426897000134244352014),(271,137451571470517),(272,12986944728737727643665),(276,959381083127947397),(277,1153022671824634001),(278,1153060607593136290),(279,1745059),(281,1315111018065862660),(283,16980222097),(287,127008492937429),(302,188022595969046),(303,11363757328498919055401),(308,1139548159443697837),(314,37782326446705681499455508),(320,16979878000),(325,1396172513494843433),(334,136905372737758),(338,32039670540121858879045636),(342,1639371844329504829),(343,210014103625815),(344,135254360367239),(345,16175079639),(346,3763487110841554223108),(350,3910984495093021786156),(352,99517145038984),(353,140749837713553),(354,132506655056079),(356,123709890871443),(357,32040297760945562395926534),(358,12987070831177568526368),(360,1080994216388567221),(362,309519165997544756919495245870),(365,99517145039001),(378,56494725384528361937416607972364173316),(384,139102516609205),(385,136899466543252),(386,3911115110478942609412),(387,29319919527919615060738068),(388,1153054009650970799),(389,27381252195),(390,887298196832829572),(391,896305396087570564),(392,950348591616016516),(393,124804368744580),(395,222656205463556),(399,262472003526792244406432153644),(401,188022797295635),(406,1468220762757849094),(407,12027628455864977121286),(414,9076838537839242788999),(415,1035945575193837702),(423,1153060607928500248),(424,15053020595190753755202),(426,923326993851793540),(427,136354543165644),(428,932334193106534532),(430,80273342496881),(431,65894242622850078675615876),(438,1076480171736342663),(441,1153060606586691772),(443,108313439240333),(445,136354543149262),(447,1139540463332327612),(449,1062184593820167800035664404501),(453,4169464099250867585028),(458,131957435981998),(461,170427859460137),(464,1135039062661013700),(471,16711950520),(475,1013423728363954326),(480,1135039062660923588),(494,154484739457046),(505,2213847997219260776468),(510,120960709206169),(512,122060220711062),(515,123709488226454),(518,122060489080982),(519,1540278906820018201),(520,1891562427138105370),(523,12987016787982039588881),(524,9224385468831423414426),(533,307041169708493863709275947074),(535,9335065932723455115348),(537,1139547059999383758),(539,11363433067675876753413),(543,15503892644),(545,16980386007),(546,10330613578272711319569),(549,3837386685926659661849),(559,262472306053458114634320543810),(560,1108009218089869462),(562,140752589611215),(567,1080990361922641959),(577,1153054010859307228),(580,140754468741339),(584,27112816739),(586,8744644003431160627348),(593,140754468946133),(594,77380587498733948458254481),(599,13208364209916567142441),(600,4058720597062372016160),(601,14765695109),(604,130857387475110),(606,1153046311928823977),(611,3468379744108309454855),(613,990909028627521669),(614,140749837869232),(615,1585320401323090000),(616,1724930340168384534),(620,1639371844329504812),(621,37480722275684918933962796),(625,16980517069),(629,1135039063399170220),(638,115465919294318281243648078),(639,1153025970560942242),(640,13960249479),(641,26643054691),(642,131957436235982),(643,131957436039342),(644,1085493967792218277),(647,115459352577698210205507633),(648,1387141674538803220),(651,1860048775423967273),(653,279807093712985176152765308945),(654,1121528814407360743),(658,36876406926329292692013126),(661,1860113646207295513),(662,13208422760010325221414),(664,15385147558008749203492),(666,140754468741333),(668,17181909173),(674,120960574783635),(675,170982246170686),(685,846777896827977890),(688,1720513053948624943),(691,1711436585125765173),(692,8191210148325296980110),(693,113812607926407),(702,7674638260566366494760),(705,123615875086324775648419849),(706,10330415394599735599109),(710,57430913236228449842249873),(711,56826302738956646043754559),(715,981899629007347752),(716,1720435537305329726),(717,129756533653668),(718,1720437186975457367),(719,3468402264857574285337),(723,1787976885251268612),(728,15089733919008555704326),(729,1751936540138848260),(730,3579082729299831365652),(731,1787965337157812228),(732,68308921043734713537437716),(733,1823994134176776196),(734,1842008532686258180),(735,1927609368179474524),(736,14765695186),(737,4612100396326377136148),(738,113811265822856),(739,3547445),(740,2515281262251981731508037960171586),(741,1319612968828518444),(744,3481873),(745,3547409),(748,3449113),(750,3514649),(751,3547417),(752,1274554979637575684),(754,99517145038993),(755,3318049),(756,117111948624008),(757,3252517),(759,132505782591621),(762,2892073),(763,3481897),(764,3547433),(765,1769972931565568044),(766,14499618272979467206722),(767,1783483730447679532),(768,262463237744553761983627837444),(769,1819512527466643500),(770,1842030525603495980),(771,14942340130748496445506),(772,208915598762076),(774,1540282755445891091),(776,89464680084040120937947153),(777,12987070831176628936736),(780,16712081589),(781,227052506890262),(783,3137847),(786,3547447),(787,1108007568553976006),(788,10330559516384881221654),(790,218258158952485),(791,1261030437799796743),(792,3252551),(793,262463237744544753136515039236),(794,3252585),(795,3318087),(796,4612122915425703338009),(797,277331515939624790701357154348),(798,126035128804232467466305562),(799,14610298737421724516418),(800,61147003104704681136571173945312116802),(801,1052320364074682623990981533734),(802,1878068121400131634),(804,1878051627853299732),(805,1639371844329447468),(807,65969227100266819955268136196873854997),(809,16711999669),(811,135802438254779),(813,3579082729299630407712),(815,132505044287624),(816,756685010740740136),(817,16577691861),(818,15101313229),(819,981901280825409620),(822,1134991228871409788),(824,3514721),(825,623994323687828678106798162085),(827,1080944183911415920),(828,16711950505),(829,9187519004479382159494),(830,2535581006945671939854045827956777),(831,1135042911891194052),(832,3449191),(833,1720443784716337231),(835,1117023562760503398),(837,4612194978517433884692),(840,12987016787981905371153),(843,118209849270408),(844,3023157),(845,3481969),(846,810728206269186100),(847,1860053722890649650),(848,136354073264332),(849,13023815693936053395461),(850,262463237744553761984097738756),(851,10330613552982870114321),(852,16175087821),(853,1080990366486618164),(854,14647097636781151133702),(856,3416445),(857,16174915748),(862,37783101322570959992520752),(863,1531274456545263635),(868,16712081561),(869,25636487227),(872,309519165997544756919495286842),(879,136348636086288),(880,15101255893),(883,1116972981131706408),(884,102266460979345),(890,1540284404713701401),(894,12544348973408069525524),(896,123314344747336099095494722),(897,1787965337627713540),(898,8043708269820587851889),(899,103366442483775),(900,14942245541958624911366),(901,210013231210558),(902,63140865403075485556377005533702864942),(904,63140865403075485740866971965516628014),(906,1080987620258488526),(907,2150150845246021596846513356718100),(908,9076798001593970114583),(909,1139547610023362612),(910,1396163717401845785),(911,1860038328989302806),(912,990909028090839205),(913,123314603042287727034376258),(914,1540278906014343187),(915,1135042911891366101),(916,3468379745756368805908),(918,170428396429350),(922,1135042911891267788),(932,108210298332288151586324518),(938,1013432525396541492),(943,16980336855),(945,14429888659),(947,136351925542928),(949,1396172512890789910),(950,15680241429891399680048),(952,4612122919274463871008),(954,136349240836228),(956,170428463259667),(961,1387177408666705956),(968,1720442134777831503),(974,119996218070688392208875524),(979,11437445244293854076953),(984,1121500773437890744),(986,15385147574503235821645),(988,135254628819091),(992,12618036870511105556559),(993,1139548160517644476),(994,2892057),(995,309514329740841444447195701270),(996,210015110283326),(997,1540282755446382614),(998,76472896901751106304254101),(999,1387155418501259289),(1000,117111143178387),(1001,3383639),(1002,3383607),(1003,2287634973514098982932),(1004,3136225744846726570006),(1005,4612122918174616682528),(1006,1121531563320647889),(1007,51509734935509093607014656500949893124),(1008,131401304367238),(1009,120410819149972),(1010,1720443784716410942),(1011,2810137),(1012,981902929958592674),(1013,1153054008375967906),(1014,8276094665860639745236720700375072),(1015,963862685744357416),(1016,138003474981012),(1017,170428463489046),(1018,3579082729299831341076),(1019,3383679),(1020,103366240919692),(1021,954847243776589908),(1022,37783101313563760603562032),(1023,309521886228302930912586989648),(1024,124830667713750492433276953),(1025,141303955292256),(1026,12819202210),(1027,7822108620468337147944),(1029,3468402264857574031380),(1030,17181909161),(1031,17181909207),(1032,12416393256),(1034,4501501003276764282912),(1035,36876406926330942429200416),(1037,8855391997672062066729),(1039,4612122914324513988628),(1040,3416405),(1043,1108012517094514854),(1044,1878030185027371028),(1045,127008023134358),(1046,12415467544),(1047,3449173),(1048,14094852763866106617878),(1050,15101255815),(1051,102266461036706),(1052,14295867540),(1053,140753663434972),(1054,1387137825039876101),(1056,1153060609002799292),(1057,262470492037476332793191841836),(1058,16980582646),(1060,959370087072440467),(1061,968383332164452484),(1063,16711868600),(1064,120960709206164),(1065,1585320401255964704),(1066,139102516822164),(1067,1391681012522254396),(1068,16712122609),(1069,1153045213625245893),(1070,3416373),(1071,25692699239112873404039188),(1072,135254360342663),(1073,14295867539),(1074,3514709),(1075,9297843613625530097688),(1077,7859209291242790887558),(1078,3383655),(1079,936861434247258248),(1080,84122707058824),(1081,14295908505),(1082,1153060609539670204),(1083,10330613552982870097937),(1084,84122774044758),(1085,3121461),(1086,14295908500),(1087,84122707067025),(1089,309514329408786528776199782420),(1090,101165338525829),(1091,1724931989905834064),(1093,15168348324),(1094,1540284404713824326),(1095,3449175),(1096,999912929481638023),(1097,1724930340168548422),(1098,549490835746865190),(1099,136354408882380),(1102,1135039062660972740),(1103,34155733495824480477544465),(1104,37783433377471237355864141),(1105,10330559509787811454981),(1106,13614165527149926465572),(1107,169328817643556),(1108,1540284404713799750),(1109,17181909223),(1112,170428463489062),(1113,4501442454832206561312),(1115,4612122915425703395350),(1116,3514711),(1117,1400667318371532822),(1120,114361021636741),(1122,37783433354950489835978772),(1123,1540282755446382662),(1124,3468379744108309430294),(1125,3468379737511440990233),(1126,936845491127328910),(1127,140749837828258),(1128,1153024870512427170),(1129,140754200355000),(1131,68310359903299754909147156),(1133,14020088513049064480837),(1134,120958897053836),(1135,1387155418031357977),(1137,15200680126069894455316),(1138,103915996954786),(1139,279807093712985204193264795680),(1140,11363577184513824161817),(1144,9445872513896586608802),(1146,122058542596243),(1147,945853788350218387),(1149,124259109470341),(1150,1540278906014556182),(1151,16711999672),(1153,120960977436820),(1154,15089828501747556081668),(1155,16711999641),(1156,136905707823257),(1157,14020088513050473570349),(1159,123709823836368),(1160,124258572869796),(1162,114362363977861),(1163,13208364209916567248966),(1164,12987070831176427241489),(1165,114361021636743),(1166,1720442135448969310),(1167,3137895),(1168,136904701427878),(1169,12685000866),(1170,932341889620869256),(1171,3481959),(1172,140752589553869),(1173,140752589668571),(1174,140752589643991),(1175,12349284485),(1176,101165338640517),(1177,463918595878305799),(1180,7010609527006506008721),(1181,36875853429412795251048468),(1182,1126004373065261234),(1183,1153060609606951100),(1184,1080990368634101844),(1185,1108012517093875847),(1186,1022420481855627428),(1187,981896880765149317),(1188,127007552766087),(1189,13577312604388730921008),(1191,210015110414398),(1192,138004548583588),(1193,792728651904958600),(1195,12987016787981436035104),(1196,3137817),(1197,12987070831176964505632),(1198,114852565035847539765919788),(1199,1720443784716410974),(1200,168797668150216573936684183442075429158916),(1201,118211393142934),(1202,1117007068609527953),(1203,136353871487108),(1204,16711950489),(1205,25636462686),(1206,25636356155),(1207,130857387704535),(1208,170430141087763),(1209,127008023158934),(1211,1720442134375030846),(1214,940911810001611834206425399388),(1215,981902380337037398),(1216,139104865722574),(1218,1117010918779699332),(1219,1153054008510218385),(1220,127008023117960),(1221,136355616866513),(1224,14942340134597927993410),(1225,14610298741271156064322),(1226,132503634845858),(1227,1080983771162443888),(1228,15385147574503101579341),(1229,120409140920460),(1230,135254360342735),(1232,13960265861),(1235,210015110414430),(1236,131957436063918),(1237,4132561606656395673604),(1238,421967749342159459622477478531062644752388),(1240,16712081592),(1242,17181712591),(1243,37783101313563761341857872),(1244,8191282194922742087814),(1245,1035950524204638342),(1246,756688860172288040),(1248,29319919527919614859411478),(1249,855780146803818641),(1250,139104933036216),(1251,7342560826347343609896),(1252,7785255666367503343748),(1253,101165338525831),(1254,16980582584),(1255,101165338624135),(1256,16577495204),(1257,846777897163530388),(1258,132506319233197),(1259,1720437186371412047),(1260,15839584420),(1261,15839584452),(1263,136905171460193),(1264,1022438075987951764),(1265,16980582615),(1266,120960709206212),(1267,1540353673946374166),(1268,4612122917624860639254),(1269,140753663434974),(1270,169328817643540),(1271,136904298971356),(1272,120960574963845),(1273,4575269945379467411493),(1275,945861452287678908507951448116),(1276,16712081623),(1278,120960574963860),(1279,1085480221950484616),(1280,9076798001593970114695),(1282,15973802199),(1283,136905372737751),(1284,139104396001444),(1285,14295400595),(1286,114362497958021),(1288,1017921280006226052),(1291,1121499673456427156),(1292,140754200223897),(1294,14765711573),(1296,15503753380),(1297,135254628819094),(1298,16712122593),(1299,14295892166),(1300,130857387614374),(1302,950367285595668612),(1303,132506252247176),(1304,4575269946479180365861),(1305,12618969113984703447062),(1307,122058542571662),(1308,32039854985043497655459884),(1309,9335174030110164943016),(1310,4612181467719021592608),(1311,4612181467719021535264),(1312,15089819494550180372486),(1313,981897982155882520),(1316,1080985420899663984),(1317,14020088513049064284205),(1318,1585320401457225760),(1321,6287809440369762416709180925820934),(1322,1720443784515035223),(1323,828755251309977736),(1324,32039744336098754963087385),(1326,999893686149136534),(1327,136349710721158),(1330,14430150804),(1331,14295916708),(1332,124833028351989302738337814),(1333,67077121941551),(1334,68310360011387797246804053),(1335,1720497661390233703),(1337,130881457479341632779501590),(1339,14093875484396838723671),(1340,115465624150917801633890342),(1341,136904700387367),(1342,1396172513494868009),(1344,1117016417277452494),(1346,1860038328989302809),(1348,89464347790445215167488017),(1349,1062973768954380456),(1350,15386372553602887204914),(1353,7342533808598742532230),(1354,122060220711065),(1355,1112492474403037348),(1357,10330568516986596392967),(1359,8296352310013454361379438493581316),(1361,10330361342607443001351),(1364,342311506039324676),(1366,17614360255194815450199068847160803372),(1367,104466155225230),(1368,76169005046208986663125116),(1369,1022575348450727482348416679942),(1375,119688268305299409180672066),(1376,846776246755074196),(1378,104466222612529),(1379,1135039061654339780),(1380,1135026966690889852),(1381,1135030815786934396),(1384,981897982156013608),(1388,8264952076524132671509),(1389,95669055668379),(1390,9335043388883439091857),(1393,15237474528977861886031),(1394,1067465824917815432),(1395,16577273989),(1396,111225344837137533896097839),(1400,15089819494548301324294),(1401,1720442135448633391),(1402,139105067212996),(1405,4021867623168180912174),(1406,136900540309654),(1407,12654975398504162902054),(1410,136349710737540),(1413,1116971878934913049),(1414,9150521906048984481808),(1415,770030744179842629739735072788),(1420,2535563671855448907461402672087084)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2589276,get4 s2589276 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2589276 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x482404c3211139 0x278c3ad481381ae 0x2bfc0d68a329033 0x1d5a40ec195097e) (w 0x1d3c22b881d03fa 0x168445587510e36 0x1d3407a875b0e62 0x7f615086e51032)) (q (w 0x7f60fe89cd0eb5 0x2732331c6630aad 0x7f63ad81fd053e 0x1c6e31286810e91) (w 0x1d523a4c5511449 0x155c29e829d0d52 0x8ec32147558b56 0x26dc367864d09a6))) (q (q (w 0x106c1ce83bd07b6 0xf044f7848b062a 0xf1440e8327089e 0x1c9c25f874b0896) (w 0x14f43aa87570d56 0x3d40fe85710aae 0x1b9439885ab032a 0x1d243a6875112d2)) (q (w 0xe2422f46438cf2 0x19a43fb89f688bf 0xd72326c1fd0ac6 0x24c409180650196) (w 0x24bc07f4727824a 0x3fe36487570e4e 0x193423b839d144d 0xc1e21283068e4f)))) (q (q (q (w 0x1aba3aac92305f9 0x2a2240cc6bb14e6 0x223c51948238476 0x295436386c30c4a) (w 0x9541df852909da 0x1d5c2ea86a70d9e 0x1d440ca881d150a 0xa7c39881fd1156)) (q (w 0xa8437280f508ae 0x29ec51945298eb2 0x115c40e87510dea 0x1b144fb46cf81ea) (w 0x115c0fe85631172 0xb2c05d8a9a904b 0x106c21389d707d2 0xc9c31287270d8e))) (q (q (w 0x1b3c3a583c30796 0x20943e583f70dea 0x20743a8852b0baa 0x1d4c29485a90eae) (w 0x115c14f873103fa 0x1d6415086e501ea 0xb8c17282bc8a53 0xaf40868290857b)) (q (w 0x15e4166819509ae 0x193431287510aea 0x1b1c36081370d62 0x1d4c42c875713ee) (w 0xa7c39881fd0ac6 0x1d342a882a10dca 0x1d2a326c7590a52 0x1d3405d864d14ca))))) (q (q (q (q (w 0xf7c3a5464d8a52 0x12ac19385330e4e 0x1aac0ca84bf095e 0x208434081370ea2) (w 0x1d5c4fb86c10d86 0x7f42b1864d10b2 0x1d342a8829f0e62 0x7aa326c7590a52)) (q (w 0x1a7402781eb88da 0x21441f389f101a6 0x106c212874b079e 0x4dc3a6468183fa) (w 0x1a763ac829f0a52 0x1654363871b0d85 0x1a6c11c85148e37 0x15d41d186b71472))) (q (q (w 0xb8c17282d5136e 0x1d5c35584bf0e36 0x1a743a8819510b2 0x1a04326845308b2) (w 0x1cc4294874d0aa2 0x158c3a98747053e 0x1b9228ac75903fa 0x2bfc0d680ff0d9e)) (q (w 0x1d5c427874d08ae 0x26c40ca85150eb2 0x1d4207fc5150eb2 0x1d6407f852991fe) (w 0x12fc29440ff8a2a 0x3fc2af85a90eae 0xf9a07fc5150eb2 0xc7424b867f06f2)))) (q (q (q (w 0x15443a680170e96 0x142c2ae853d0a7e 0x1d640fe85710ea6 0x5e07f87310a2a) (w 0x145400b89b10ead 0x13443e440178eb2 0x1346097815481ff 0x9163f582451245)) (q (w 0x3d407f4515919e 0x153c512452988ae 0x1d6400b874f0c86 0x190e0bf847e802f) (w 0x2b1a313c5510c4d 0x1132326c87d063a 0xdbc1ad838d0c4e 0x1a762278a948d03))) (q (q (w 0x12a2355c0210609 0xf0c29983ff064e 0x124c11384ba87ff 0x14142838553066e) (w 0x12ee03889c88953 0x14161e980d313f9 0x17a603383350bd1 0xc3a367c43d0965)) (q (w 0x189c02780b70166 0x2ae04780aa8167 0x90c374892311b9 0x27c40598850816f) (w 0xa8c37d40b3879e 0xed405442438e8a 0x1ba41738aae8153 0xf7c1b48aa88547)))))) (q (q (q (q (q (w 0x23ec18646e587c2 0xd7433b47278936 0x1c9e39381890cef 0x1cc606880e10ced) (w 0x1d1e39b80030e71 0x1d2e3c380030f29 0x1d361e8843507cd 0xc641d9c3b30699)) (q (w 0x1d461538afa8e9f 0x62413f826506b9 0x7741404753850a 0x1f2410c89a683bb) (w 0x10b421c86a08503 0x3d445d82908873 0x4b40aa4757878a 0x209605b80ae8eb3))) (q (q (w 0x5b2217c43b085d 0xb9c098416982d2 0xde2d180368263 0x1a0226dc4c509b5) (w 0x13143a84681871e 0x3be05e80ee8ea3 0x1d6a1b2c3650b91 0x27aa2e4c6fb018e)) (q (w 0x182435548338b5a 0x69a355c3db07be 0x87629384b7043a 0xfda25bc7b50d55) (w 0x2054361810d111e 0x43622b84ef123a 0xa9e15482a70519 0xaa62a98493104d)))) (q (q (q (w 0x168c26e8951127d 0x2a604280a88a4f 0x872355c0830285 0x154c25a81810682) (w 0x8764ed89d90926 0xd0602c80c5022d 0x126a25ac4db0a25 0x60e0c1832513c2)) (q (w 0x24aa192c4411591 0xc9226dcacb08c6 0x1234245846308d2 0x11c4401432589b6) (w 0x24c45584325864a 0xa6e14d81250246 0x1c6a26dc0711025 0x252a409c19509de))) (q (q (w 0x4bc20c4827897e 0xf4421685c08833 0x20fe2538830885b 0x1efa00fc01f0dc9) (w 0x65438b4847864a 0x29f4260471781ea 0x1ef436485c88983 0x16a4455484d8f7e)) (q (w 0x1bea434c7bf10a3 0x1eb4440c7170d92 0x1efc3bb87b710d2 0x1ef4426875b0e8a) (w 0x111411586dc909b 0x1bec54285d50457 0x234c3d681950d92 0x1ef442685a9052e))))) (q (q (q (q (w 0x115c3a287bf0e5e 0x1efa426c8470f46 0x6d408b48698ca6 0x3d440088c90baa) (w 0x153c1e286fb0b92 0x241c3ad82590f7e 0x12fc3d6849310d2 0x211c3d18457109a)) (q (w 0x1efa0dac7450f7e 0x237a400c7ad120e 0x177c2e38117035e 0x6be3e588c90cba) (w 0x200437d85c901ea 0x211c3d183c508ae 0x20063ad82590e8a 0xf1407a80c7035d))) (q (q (w 0x7c0df41af84b2 0x1f542fb886512e2 0x9cc30786150c2e 0x964499819510be) (w 0x3ac181401f878a 0x8ec02e484d8f7e 0xa3a02ec1bf037a 0x1742f887d5109a)) (q (w 0x172406380c90182 0x6540da801f0176 0x96440089330e8a 0x1b9202ec3c50eb6) (w 0x2ec22b81e10c8e 0x3ac07b82a10246 0x9644998195036a 0x1efc1e288470f46)))) (q (q (q (w 0x2322372c74502e6 0x654372884d88ae 0xf1442387a304b2 0x172438b46e58e8a) (w 0x200402e86e50df6 0x1d6c3a287770f6e 0x1e8c1e2884c80bb 0x2202372c195108e)) (q (w 0x1c5e3df87b70eee 0x1edc53e82e30fbd 0x1ddc0b9817104b2 0x1f763ee83428fbf) (w 0x274424784ad064e 0xf6c18a849b093e 0x249c45c87c10e02 0x187431086231042))) (q (q (w 0x1c5c0608a410fbe 0x1efc3bb87b702de 0x65402e87bd036a 0x1d6c12c89330e8a) (w 0x12b61e288470f46 0x3ac38bc2a1023d 0x1bec05d80550dca 0x17dc46f8273037e)) (q (w 0x1efc30e862110ba 0x9643a28195036a 0x1faa372c4ad0eb6 0x1f0615b85a90542) (w 0x15438b47df8e5e 0x229c30a85f7037e 0x7c38bc0bb0fbe 0xa3c07580f50df6))))))) (q (q (q (q (q (q (w 0x1ef40da87bf0dca 0x9643a2819500ba 0x1e8a00fc4ad0eb6 0x22aa256c84708ae) (w 0xc9c25c83430a3e 0xc5430787d3118e 0x9641e2885f04e6 0x1b963d684ad0f7e)) (q (w 0xc9c25c84ed0b31 0x1e8c3e987f7118e 0x9ba2ccc4ad108e 0xa242cc860f0f82) (w 0x63412c87bf0e5e 0x16a415082fa8513 0xa3413782e1056e 0x1f2c32e86250b8e))) (q (q (w 0x63437285c90512 0x1eb425682590f7e 0x7140b0426f8eb6 0x9cc37283150c2a) (w 0x2324075871710be 0xf143df81b504de 0x12b40d786fb04b2 0x1743de801f0f5a)) (q (w 0x211c3d187450eb6 0x277c28e89d882c3 0x7c3d6816102de 0x211c3d1805d0f7a) (w 0x16a43df401f8f7e 0x1eb4434801e80bb 0x71622b881c82c3 0x3d40b088470f46)))) (q (q (q (w 0x712137c7bd0e8a 0xa5c11541c581ea 0x17422b871f0baa 0x211c3d1872f04de) (w 0x3d40ca801f0f7e 0x1bea02ec1610e8a 0x7c3df805d0536 0x29e43de401f81d6)) (q (w 0x1d140ca81b50d92 0x249c3df805d0df6 0x1f2c45c86c50cb2 0x1e8c22b8161003e) (w 0x24bc336401f908e 0x1bec0d5824315fa 0x295a02ec7bf003e 0x1ca40ac86dd00f2))) (q (q (w 0x2c3c147818d08ae 0x1edc14f825901ea 0x1efc42387a30eee 0x17602e80c7003e) (w 0xa642d482510999 0x1efc02e81fd003e 0x6d639782da82c3 0x19a420b85e50db9)) (q (w 0x1bec07a87cb0fa6 0x115c0b087bd036a 0x7f442387a30e5e 0x7e00f805d0f7e) (w 0x17618d8ae5092d 0x46a0b0c5370515 0x184a0dac1150b06 0x115422883510e46))))) (q (q (q (q (w 0x115c14041fd8fda 0x13cc0c884aa8457 0x1f4c47e828c8323 0x1dc54942438faa) (w 0x1132137c4010672 0x299a140c35306b6 0x222a144c3e70e42 0xa2e2a48a2d0052)) (q (w 0xa6e21283c507b5 0x109c23b83670ae9 0x9541df891a85b7 0xd6e16b87ea8673) (w 0x128a1b3c0211551 0xda446d415f82be 0x146028834886d3 0xba440288e513a5))) (q (q (w 0x12b60728a64889b 0x240a266c49313a9 0xba449144f3886a 0x208428681848a3b) (w 0x61621283df118a 0x1ba412588050eb1 0x143603289ca8497 0x19dc06580fb11ed)) (q (w 0x14fc2a0892f0a1a 0x160e36482a10aba 0x1e222ccc84f0f25 0x285a2e4c797003e) (w 0x2ec36c80ff0b1e 0x115c4e0880b02b2 0x3d40b68297084a 0x163e14b8599078a)))) (q (q (q (w 0x163c2f2c3af0f3d 0xb3c14b89cd0f7a 0x285a2c7c6f7002e 0x1b6407282cf0b1a) (w 0x65454285d5088a 0x1d022c6c16d052e 0x3fc170858d02f2 0x1e4c22b80f502da)) (q (w 0x1ef447f87a9109e 0x1e142f28297139a 0xa5c30c86f70b1e 0x265a0bcc583002e) (w 0x26d424386650862 0x265a2c6c1af089e 0x12340b283b1085a 0x5e42c68785087a))) (q (q (w 0x1d042d585830dee 0x1d243c941658cf2 0x1f341e0416582ca 0x1e1418e887d1116) (w 0x115c37a87cb064e 0x22e42ab853d0a7e 0x9ac0ca828f0c46 0xf0607a82590e82)) (q (w 0x1e4c1e088ab0f51 0x1e7c40686f7101e 0x15d438f86ae8783 0x1ea420d84d3032a) (w 0xc7421f8289093e 0x1d04135827302de 0x11bc542443f84b2 0x13f2237c4570a56)))))) (q (q (q (q (q (w 0x232c36383810656 0x18cc3128997098e 0x1a4c27988390b6e 0x2ec05e80c30c9e) (w 0x97c21f85ff0c0a 0xb94171846f0c1e 0x3d40d780ff0f0a 0x1d043b787af08ae)) (q (w 0x19da21fc56304b2 0x218452489f10a8a 0x238a237c3cf133a 0x1abc33482db09b2) (w 0x1c0c30d44d9884a 0x31c474817309b2 0x1814347846f0f0a 0x225417282e30bfe))) (q (q (w 0x97c2b1876f0f5e 0x1ea226cc74104b2 0x13ce3a08195026e 0x2084358836907c5) (w 0x3ac421828f0c3a 0xae446b85490806 0x113c22984590b86 0x97c3b787af09b2)) (q (w 0x31c474816f084a 0x1d042b1846f0f0a 0x4dc3d48a6b04b2 0x10fc3c9856309e6) (w 0x269c1c38476826f 0xf1c30188431322 0x292c1ef82b906d2 0x31c21285c307c6)))) (q (q (q (w 0x1aec1cd846f0f0a 0x1f543fb88650ce2 0x4dc30786170b8e 0xbcc2aa843f0f26) (w 0x1ef42b1876f0f5e 0xf7a09bc7410b42 0x20e43264387884a 0x2ec0638785087f)) (q (w 0x38c069867688df 0x1366223867e88ef 0x9ac2ae831d0512 0xf0409b87850b42) (w 0x160c37b81650f3e 0x16d43c944f382f2 0x13cc0638425109e 0x1ef43cf86f7026e))) (q (q (w 0x160c0b283c10b42 0x1ec441b413782f2 0x5b44f682b705f2 0x3fc170846f053e) (w 0x16843de845701ea 0x1ea20b6c29f0b32 0x14ac54286f5094e 0x1f4c4d3884f0f26)) (q (w 0x115c2cc446f8fee 0x1ef40b6860f08de 0xf0409b829f0b42 0x160c37b81650f3e) (w 0x16a4406413782f2 0x5b62d488ce82cb 0x5b21e0c0c7103d 0xf8a0b6c5a9048a))))) (q (q (q (q (w 0x1f5441088e30c96 0x1c0c347828f0c3a 0x65453585ff0c0a 0x158c46b84930f1a) (w 0x97c15c816f02e6 0x109406389ed11be 0x9640b287390f1e 0x9541df897c848b)) (q (w 0x21dc1ef86d50a5e 0x171c2ee88650d76 0x18e439c82450c2e 0xc40b285a9084a) (w 0x1c4c01b4245818e 0x9142e482d70006 0x14ac0ca877e848b 0x11be22b80f50e3e))) (q (q (w 0x15dc16d825f039d 0x11bc357860f0cd2 0x8242b180ff05c6 0xadc16b89230b92) (w 0x3d412c870f0f02 0x1b4a253c77b08ae 0xb842ea89870d4e 0x115c07a80ff08de)) (q (w 0x11bc01b85c888df 0x1cdc3bd870f094e 0x9160b285a9048a 0x21f444580331421) (w 0x14f429f8033863a 0x9ac122855708df 0x5e409b81650b52 0x572122c13713f2)))) (q (q (q (w 0xbac40282e909c2 0x97c43d8a4a85d7 0xc540b9885e894f 0x169c00c80c91422) (w 0x232417184a70bfe 0xf14212889514d6 0x17240ca856308ae 0x15440fa86f10dda)) (q (w 0x9ac42c88ab0a7a 0x1b8c37980310b52 0x5940bc83d904b2 0x7d609b8583048a) (w 0x7d4375846f10b1 0x9140b2817904d6 0x290a0fac1370b06 0x14f40e384df136a))) (q (q (w 0x1234209826b0aae 0x19e42d4829d0776 0x11c51741c78dde 0x289c1dd885b1376) (w 0x91614e83bb1156 0x199a237c0c71015 0x113c23784df936a 0xeec24684130836)) (q (w 0x91407a829d0b52 0xeec24684410b52 0xeec49442458b52 0x26d44bf446f8b52) (w 0x1234209824508de 0x281c14e85a90776 0xcc05a877c848b 0x9ac42c853d0a7e)))))))) (q (q (q (q (q (q (q (w 0x1e62019c73b0f36 0x27e43c580331156 0x59412280310b52 0x5e409b81f5038e) (w 0x88c0d440338b06 0x175c29b8828816b 0x4de06386291106 0x18020b2c457060d)) (q (w 0xaec15c8219007e 0x270406080c91166 0x196c2b187db147e 0x10941e2845702ca) (w 0x5e641a867682cb 0x86a0e3c4630831 0x84c27d81990416 0x8444f9419985ca))) (q (q (w 0x7d6147828d054e 0x19da105c36b1355 0x84e26d812100ca 0x5a10cc3350685) (w 0xe5c0a7421b895a 0xcc3dd414f82a6 0xf601e832c8447 0x26a428383991199)) (q (w 0x13ac545424583b6 0xa9e06386fc853b 0x1e8a183c7f714a9 0xc3c5436b864a) (w 0x132c2a2835c872f 0x12cc282835c8827 0x16f433881fc8833 0x12b62de81fc88df)))) (q (q (q (w 0x29543e5803f0715 0xc1a1c5c457111a 0xa9c0638647030a 0x6162b18457078a) (w 0x7a015c02b07dd 0x26a2153c0030c72 0x89c022834b0a3e 0x11624989210cf6)) (q (w 0x89e13280d50505 0x23fa107c451041d 0xdb41a544e1853e 0xe2a1a5c3490972) (w 0x20bc19183db0042 0x1abc35a87d30fee 0x115c34583c5084a 0xdb64b4878a8043))) (q (q (w 0x1121c5c3970ef9 0x124c2a781a7072a 0x4044b140459156 0xe561e887e2834f) (w 0x25221cbc9111441 0x124c0b143db9286 0x265c00887048973 0xd7e006835e89e7)) (q (w 0x136021804d0695 0x12521a5c653002d 0x13ca1f2c54d07ca 0xb2622082c90862) (w 0xe5a24ac01509e5 0x24f441b43978926 0x2642279c80505f2 0x441af44fb89aa))))) (q (q (q (q (w 0x15d4368859486bf 0x158c01886b90d8a 0x228c578879c89fb 0x13f2283c0310c5e) (w 0x191c3fb88650d96 0x2fc06282f48a3f 0xdc448a818a8a57 0xa74545831b072e)) (q (w 0x9ac270804503b6 0x214424981a30696 0x68e27a8a38808b 0x1a420bfc17f12b5) (w 0xa7643b81db8f8a 0x7c615d81f10aed 0x14121a5c299002d 0x4142014397887a))) (q (q (w 0x26c410143d787ae 0x126454b831b0afe 0x14f42af818113a2 0x21e457e44e18aba) (w 0x1ec3fd88068a9f 0xb8c556457f8356 0x1c7437a82db041e 0x242c2bf86eb01ea)) (q (w 0x1894358888f0ce2 0x1b1c36086c30d8a 0x1df452a8a6b08ae 0x1dfc3c089410ef6) (w 0x13ca107c5630062 0x170c46b82b702fa 0x10942b18169018e 0xb6e2a786ec82d3)))) (q (q (q (w 0x109401086090139 0x2034427816905b6 0x2b9c2a0853d0a76 0x86019829f0aba) (w 0x843c5879b0139 0x168457385c9041e 0x26c4406884f0aba 0x19e40228033053e)) (q (w 0xa642704021802e 0x43434540218042 0x2762b18425078a 0x5a086c4490965) (w 0x142c0194169859e 0xa6614b8016841f 0x26d410782c9090d 0xec449442db8b56))) (q (q (w 0x26d416d846315a2 0x221c4af42db8b56 0x1adc391876c88c7 0x10944628575078e) (w 0x20841e3838689c3 0x257c23186c10e46 0x8f427084d51322 0x181430185fb0c16)) (q (w 0x1ccc277856314d6 0x1094022873d0e7e 0xf0415c82bb018e 0xb6c39d820f0e82) (w 0x87e167821e847b 0xa5c04e884f0e71 0x1cf40ac823d002e 0x1d0416d873b008a)))))) (q (q (q (q (q (w 0x14341ae409d841e 0x24bc4de81230196 0x1b8c416820f0e82 0x213c3f7409d813a) (w 0x1cf42778563102a 0x1cec212809d008a 0x8f6107874105b6 0x210c27e867112ad)) (q (w 0x2054535845908a6 0xb3e21284ef0ac6 0x5c1e082bb0572 0x27411e882d052e) (w 0x11439e873f0e66 0x83c3a082db0e76 0xe741938a26813b 0x5541258134847b))) (q (q (w 0x4ee09d82fc826b 0xbc437486570aad 0x1b3416180950276 0x10d42238ad10dfe) (w 0x1fba09dc09d0e6e 0x56423186e31432 0x1d04022873d074e 0xa5e16d873b041e)) (q (w 0x1fba09dc41b0276 0x1cf41ce8463101e 0x106c39d8741008a 0x233404a8ad085e3) (w 0x1ba4270c447086a 0xbc409d82e7100a 0xb6c37f82970d9a 0x106c04e8737041e)))) (q (q (q (w 0x40406d83028277 0x56423186e30fde 0x1d04022873d074e 0x1cdc16d873b041e) (w 0x133c39c4297813a 0x1b34270839d0d02 0x111c21a8ad1052e 0xbbc3f286c50ce2)) (q (w 0x1cf437f82e1100a 0xb6c39d8571008a 0x27439b820f0e82 0x4e209dc13b0836) (w 0x289c06980e3138e 0x1fbc231839d0c9a 0x1d04022873d0ae2 0x4d209cc4470836))) (q (q (w 0x25409c868108da 0x10d414b8ad10d9a 0x1cec10786ff088e 0x27439b857105b6) (w 0xaa09ac13b0836 0xae371882d01b6 0x1cda09cc571087d 0x2ca09dc09d063a)) (q (w 0x165c1a240b383d6 0xf0c292832700c2 0x1d341f387390fde 0x38c330813b13ca) (w 0xac0ac86cd0272 0x1cec022873d0a0a 0x1cdc107874105b6 0xae09a8563013a))))) (q (q (q (q (w 0x113c3f787e90c4d 0x106c2238435102a 0x1cf4277873b0dfe 0x1cdc0158563008a) (w 0x83c3a082db013a 0x1ce418385d4826b 0x4ee0758107022a 0x1b3404782a30af9)) (q (w 0x1fbc40b839d074e 0x1d04022873d0dfe 0x7ae16d873b041e 0x4ec0f585510561) (w 0x158c022873d09de 0x198406d86e30176 0x141439d813901c6 0x1d0416d802b026a))) (q (q (w 0xae04e8737041e 0x27601589e30e89 0x4d62d084490cc5 0xac3a2809d0e8e) (w 0x27612a886e8057 0x12da09cc12b029d 0x4ee1e286b11042 0x69a015c02b0e85)) (q (w 0x28e43e441a78662 0x396072801683d7 0x5a06cc0d9002d 0x26d4217426584ca) (w 0xa5614a8016852f 0xac60e6827b03a1 0x5a16cc2d9002d 0x9fc00b427d84fa)))) (q (q (q (w 0xa0e141801684ff 0x5a142c285002d 0x9ac07442db8ff2 0x386070801681d3) (w 0x5a068c0d1002d 0x35400b40cd819a 0x37606e801681ab 0x5a073c0e7002d)) (q (w 0xa4c00b427b84f6 0x9e613c80168527 0x5a131c263002d 0x60400b42c7858e) (w 0x61e0c380168303 0x62a0c4c189002d 0xb7400b418b84d6 0xb9e4a2801685bb))) (q (q (w 0x5a177c763002d 0x9ac51d42f1942e 0xc1e1358a2c8607 0x2b62217c86b002d) (w 0xb0400b443f84d6 0xc0618080168583 0x5a0b5c26b02d5 0x14e400b40898112)) (q (w 0xbe135802e896f 0x19ca270cac1002d 0xb4400b44f384d6 0x7ee13581fa85a3) (w 0x5a27ec7d1002d 0x1c9c00b45399092 0x15fe39880168afb 0x5a2c6c753002d))))))) (q (q (q (q (q (q (w 0x9ac144421d843a 0x9ae135828a8513 0x5a145c44d002d 0x133400b4227844e) (w 0xf961f28016889b 0x5a10fc21f002d 0x1143bf40178562 0x3c455142b18f0e)) (q (w 0x2aa42978368899b 0x163e1ef83e30792 0x12522cbc7cf0531 0x12722ccc435088e) (w 0xe6c352449d93c2 0x12aa2d3c259051e 0x20f414c45a98a66 0x24fa2dac29f0e72))) (q (q (w 0x1cb42d345e595ea 0x16a62d483de8bf7 0x18743108821124e 0x1e4c25f84ef0bf6) (w 0x7bc2da816f0a4e 0x1dec2cb80c711be 0x1d843c7841b0892 0xa7c39c81950532)) (q (w 0x149e16b80450f1a 0x9c413986cb13e5 0x9643c786250d8e 0x1c4c11682090ae2) (w 0xa642f2879309de 0xb5c022878d0b42 0x1b5428d878a8413 0x3c452984a5076e)))) (q (q (q (w 0xb8417180eb01da 0x1c4c3c788b1051e 0x162c26982590ec2 0x57c3bd43b785ae) (w 0xedc10480bb018e 0x139c3c9897f097e 0x161c2b685e5045a 0xa6438985270b16)) (q (w 0x1e3414f8739032a 0x57e16b85a1008a 0x1dec22487f10945 0x168414c80bb018e) (w 0x8b61f1877a8413 0xb5c43a841b0892 0x208410483150b42 0x1642d344a38c3a))) (q (q (w 0x12960de81bf0472 0x294c13b86150bee 0x1d843c782b705c6 0xa3c07880ed1162) (w 0x1e4c25f81950946 0xa6412c82090606 0xa7c39c80450f1a 0x79c1db897e8a37)) (q (w 0x161c274856d0ade 0x12fc28d83730b16 0x168438983030f26 0x1ce40ca82990946) (w 0xc0e022878d053e 0xa6446f84490ef5 0x219418e822c86e7 0xc5410483730c2e))))) (q (q (q (q (w 0x294a104c3030836 0x3c4104822d85c6 0x128c458828f01da 0xa6412c87610f1e) (w 0x1e3414f8739032a 0x21740af4209808a 0x57a181c2090c3a 0x12fc252415f8412)) (q (w 0x57c30a85f70066 0xb8c07680f114a6 0x1e3c18188b1051e 0x65414c82590ec2) (w 0x1143c6829f0e72 0x16417189ac82bf 0x6f40df8239046a 0x1d843c78033097e))) (q (q (w 0x3b445886150bee 0x96430787d5051e 0xa7c39c81950532 0x22c2104c0450f1a) (w 0x8243c78761045a 0x1f5414780ed01e2 0x1ce40ca82590c1e 0xa64022878d053e)) (q (w 0xc0e06189ac8413 0xe6c11682e304e6 0x3b40ca82591162 0x123c255422d81e2) (w 0xa2422384ef113a 0xa3c3108927063a 0x57c0ca829904b2 0x1e3401984bf0a16)))) (q (q (q (w 0xc5614f8739008a 0x111c0a781330c99 0xc7417682890b32 0xcc285829f0aae) (w 0xa640af831501d6 0x1774266858e829f 0x187431188210d62 0xa24116828e8513)) (q (w 0x5cc512878b084a 0x53c3bd80c711be 0x1e340ca87610f1e 0xa7c39c825f008a) (w 0x9640af87970412 0x10942dc414f8532 0x10da144c0c711be 0x1f5411643738186))) (q (q (w 0x1e3c08781bf0be2 0x12fc12f81950ec2 0x1ce4022878d0066 0x57c3cb8273053e) (w 0xc5414c82590412 0x82414c88df0ef6 0x7e417082fc821f 0xdd410184eb0e36)) (q (w 0x274424c856309de 0x5bc0a7853d0aaa 0xcc28584bf021e 0x1ce40ca815f0f2e) (w 0x43e022878d053e 0x5c445882e30b4d 0x5b43c9414f82e6 0x5b6087815f8e26)))))) (q (q (q (q (q (w 0x2ec063887d0ef5 0x111c39a41bf8a7e 0x14fc2e085710a16 0xb8432b89388413) (w 0x12fc14e871b0daa 0xf0439c82b7032a 0x8243bd8021084a 0x6fc277810f0e26)) (q (w 0x5b4022878d0ac6 0x841d7878a8043 0x27343cb4021821e 0x2712010c10f0042) (w 0xc3c6416d821e 0x8a43ba41bf8562 0xea438a420980c2 0x98c16382828453))) (q (q (w 0x5e61778178845b 0xdec4968a810919 0x152443e42c788ca 0xd34023842f0afa) (w 0x166a18ac4fd0686 0x39c01c83eb040a 0xe627e87750312 0xdd61ce83a71619)) (q (w 0xe9c1ba82a30db5 0x172c11943b78e56 0x34c1aa423389ae 0x51c1fd43558966) (w 0x51e3fb87d30e3e 0x281200fc003003d 0x1d9c4a943fb8952 0x4820efc1df0db6)))) (q (q (q (w 0x289a032c0650206 0xa843764121866a 0x60424f410f821e 0x14fc2ae87948543) (w 0x17bc1a6442f90fa 0xd6e2d1835a886f 0xdb63ca847106d9 0x188438d89270a59)) (q (w 0x2424573854e88cb 0x119453e448f8f2a 0x43c0af4465832a 0x43c2af415f8f2a) (w 0x36c21744a38f2a 0x10be3ca810f0ef6 0x42c04f815b059d 0x109425386030bce))) (q (q (w 0xdb43c58761085e 0x13bc23282e304b2 0x29ac39c815f097e 0x1e342d087970ac6) (w 0x1e54251848f008a 0x13ec3fe409f8f1e 0x1b5411d83a70d7a 0x10942538603013e)) (q (w 0x119453582e3085e 0x16843cb84ef0ac6 0x1d843c782590946 0x57c25f836d0f16) (w 0x1143c6848f0e72 0x273c2c6409f8f2a 0x3643ca815f021e 0xd3204fc09f02d2))))) (q (q (q (q (w 0xc74067822f0976 0xb3e11a8ae882bf 0xd241b8838d06bd 0xf442a4831d092e) (w 0x57c067822f0976 0x9ac43e40cf90e6 0x57e18e8073004e 0x1aa4033865f0021)) (q (w 0x15241e883070622 0x8bc1f384b30a0a 0xeac2f4426b863a 0xf4c1af83070622) (w 0x862188c31d045e 0x1dd210cc0110756 0x148403e81c90abe 0xd0c4458497077e))) (q (q (w 0x34c18783130692 0x33c117831110fa 0x9ac22384350432 0x57c21b407d863a) (w 0xc74135843500fa 0x864044835880fb 0x21f41ca854906be 0x13f411780e51072)) (q (w 0xd7a03ec31d00fa 0xfca0afc3d307a2 0x20fc02041c981ea 0x115c07a8a850dea) (w 0x1a1a020c7f70fa6 0x1dd210cc18d032a 0xc7436783970a02 0x1f43d0842d0452)))) (q (q (q (w 0xc460698a0a84d7 0x92c1c982090689 0x8261d6809512ca 0xf9c20c80a902bd) (w 0x8bc18882090b32 0x1b6c03e87bb063a 0x33c37c826b02b2 0x1f4c3fb88308413)) (q (w 0xc1c09983e686b3 0x39418e838f02a2 0x4843ba430781c6 0x10c18380d301c6) (w 0x1b9c3ba81ab0132 0x2b1a021c0d301c6 0x10c1f7887d0892 0x10e03e831d06a6))) (q (q (w 0x51403381fb02d1 0x125c014837d0eea 0x27f44f0815f1116 0x10c2cc8505063a) (w 0x13cc445402980fa 0x11c03e831d02c6 0x1414071877500ce 0x39403e80430b32)) (q (w 0x5ac44e40478052 0x19c072831d008e 0x141401480e30eea 0xa603e80430b32) (w 0x166401485490b81 0xb42014c07d0086 0x14e406a89fd06f2 0x2272021c07d07a6))))))))) (q (q (q (q (q (q (q (q (w 0x1dd419d805d0602 0x124c04484970086 0x10e03e8029063a 0x1d0c02181c50f55) (w 0x1be4014822f0582 0x10e03e87bb019e 0x10e021821b0f29 0x10ec21c83350071)) (q (w 0x1f42168229068a 0xc5201cc029063a 0x10c3d0842d0452 0x10e03e831d045e) (w 0x11e18e80e507dd 0x5c07380510ee9 0x80c0fc8283044e 0x1dd200bc37909d6))) (q (q (w 0xa0c11380e70ad6 0x5c028c5810866 0x604150888b0a96 0x5e014807d063a) (w 0x14410180e50505 0xde4014807d063a 0x61c22484ea80a3 0x1461bc807d00a2)) (q (w 0x34e2a582791115 0x184436d83ad0b31 0xe7423f86750bf2 0x1e843d584bf0836) (w 0xc9c22540d58f76 0x12fc3ca80d5068e 0x5bc13d87ab14ca 0x14424b849f0926)))) (q (q (q (w 0x1f43dd831d01a6 0xa410480cf0df2 0x5c3a180390086 0x115c2778a3c802f) (w 0x5e00b80468073 0x10e0da80570b61 0x1e54023c3310691 0x227424987ab0072)) (q (w 0xa410487bb063a 0x166420d87bf04d6 0x1b6a028c44700fa 0x10c0fe40d38826) (w 0x19743e985df0cd2 0x27f43a183c31152 0x141433b80e30306 0x227402e83270676))) (q (q (w 0x1ecc3b9831d0926 0x1f43dd80290412 0x28743ca80170f7e 0x33c37c826b00a2) (w 0x10c3f38a9e80bb 0xd44571866881ab 0x27f41e180d503fa 0x1dcc213841f01c6)) (q (w 0x1eec3df82090f66 0x14450e879500fa 0x1743d586f904d6 0x6400b80cf0e86) (w 0xaec167860081ab 0x14c434d80570f06 0x19ac33785df0b8e 0x12fc0fe87230cea))))) (q (q (q (q (w 0x17dc0cb40e381de 0x39e02185bd0bb6 0x14c430882b701a5 0x7f433a866b0bf2) (w 0x2400c80d501ce 0x1d0c25f87b30ee6 0x1743d5807d0f76 0x33c37c826b01de)) (q (w 0x14450e87950f7e 0x27a2004c209002e 0x9ac3df820901ea 0x14450e87950df2) (w 0x161407140d3819e 0x29412540d58086 0x113c2828965104a 0x11fc23c86db073a))) (q (q (w 0x177c2fb86750c22 0x1dcc11780d50bb6 0x1efc01482090f66 0x9ac0288a1d0f2a) (w 0x12fc00b80cf0df2 0x1eac03e87bb0e86 0x1812052c0d300ba 0x70c3c182bb046a)) (q (w 0x16442e85f704ee 0x16f42eb85db0186 0xfd202cc0ef0086 0xca43e9886d122e) (w 0x19a406ac45509e2 0xec02c81fd06a2 0x29421385050cee 0x1ecc3b9800901a6)))) (q (q (q (w 0x1be413587bf0412 0x33c0288a1d0f2a 0x1eec3a184bf002e 0x2602e87ab00fa) (w 0x15ec473826d036d 0x1c8c1a8842709aa 0xaac2f0812880b3 0x114431e85790c1a)) (q (w 0x1641e5841f0aca 0x1f4c02b804301aa 0x19ac33485df0d62 0x15e0b984bf0cea) (w 0xe63dd80390f55 0x9c426980bb0939 0xfda02cc25b0ace 0x644167853308e6))) (q (q (w 0xae402c40a5897e 0x1a6c01c80a50c0a 0x217435887d310da 0x24142eb85d50bb6) (w 0x5cc02b81fd0086 0x1d0c004816f02e2 0x8243d98773063a 0x1f43dd87bf002e)) (q (w 0x1eac06786f904d6 0x14450e879500ba 0xb842d784bc8013 0x3d40e487d7056e) (w 0x5c03e84710412 0x1e5406786f904d6 0x278405d8009143a 0x5bc4458051063a)))))) (q (q (q (q (q (w 0x185c061846e8013 0xe607788a70392 0x1774338801b0959 0x9cc10883028037) (w 0x188c30b87f3051e 0xe415c82bb0036 0x6e07a825901de 0x27f430e80bb1051)) (q (w 0x24cc0cd83c3051e 0x2412c80f50036 0x1ecc3b9807d0f76 0x9ac00b87bf0412) (w 0x1743d580cf0df2 0x260288a1d0f2a 0xc7450e80470865 0xe6004801b8052))) (q (q (w 0x10e22b84ef1061 0x20c2023c4490011 0x1463fb87d308ae 0x17543e987f70085) (w 0x9ac1048043822a 0xbc3d5807d0f76 0x2400b80390f2a 0x15e07580cf0df2)) (q (w 0x293436282af0855 0xfdc4e086691172 0x79422b84ef06b2 0x15c05d89fd0786) (w 0x1dcc1ec80eb008e 0x9ac2b882090f66 0xbc3d5807d0f76 0x1e540678009002e)))) (q (q (q (w 0xeb424a40478072 0x19dc04883b680af 0x8dc20584950996 0x11f436d839f06ca) (w 0xb5c22b8479082e 0xf6433484490a0a 0xa410487b30ee6 0x1f43dd826b0ae2)) (q (w 0x1e5406786f90012 0xd62014c0470072 0x1eec22b84ef01ea 0xbc3d5807d04d6) (w 0x33c37c8009002e 0x5e01480390f2a 0x1fca014c1870505 0x41c448402f8e0e))) (q (q (w 0x11e35d890a8073 0x13bc2978a6f07fd 0x17609d801e80b3 0xdb2052c56f043d) (w 0x122411440d38006 0xa5c2d2883b091a 0x16941a780d30b4a 0x122426f40d38886)) (q (w 0xc2ab853d02c6 0xe221874b0b4a 0x34c001802102d9 0x1d2c25b84430e96) (w 0x169429a84430b4a 0x860a788de8007 0x1f543fb82151161 0x3c42d940d385ca))))) (q (q (q (q (w 0x171c08e40d581da 0x5fc33a80d581aa 0x38e063803108fe 0x23c2073c1810055) (w 0xb5c2d085590a76 0xaa077c10f0e26 0x624270411583a6 0x99413f40dd81ba)) (q (w 0x152c13f40cd819a 0x3f40818774823b 0x48614d801e8207 0x156c17d8523092d) (w 0x61c1458677061a 0x59c14a811d139e 0x37414a80cd09c2 0x37600b8786819b))) (q (q (w 0xaa066c1690199 0x364066406380c6 0x257c48f84ae819b 0xa0a06cc4ef097e) (w 0xdbc006411d81c2 0x4f449280af082a 0x20417982f7028a 0x135421389b68277)) (q (w 0x57e2a387f2827b 0x34609580d10281 0x1caa0b1c39f0659 0x5ae186835d0066) (w 0x4c20b6c3bb0451 0x77401b413184ce 0x2761dc809c806f 0x19320bfc7b5003d)))) (q (q (q (w 0x61400f418180fa 0x61626281ce8307 0x8ca0c8c4c50c75 0x115c1c14197898a) (w 0x5960b2801e8337 0xaa002c1730009 0x9240154173848e 0x5ee0bd802a836b)) (q (w 0xaa0dbc2410055 0x94401541c9849e 0x74e14f802a839f 0xaa0eec2930055) (w 0x1d401541e584a6 0x1e603c802a80eb 0xaa03dc07b0055 0x1ac015406f80de))) (q (q (w 0x17e02f802a80d7 0xaa033c0670055 0x5f401541a18342 0x1ce039802a82fb) (w 0xaa0fdc34b0055 0x74401541cb8396 0xae0e6802a83a3 0x7aa0c5c1ab0315)) (q (w 0x15443ee41ab92d6 0x5ac1898775092e 0x62a0e6c30f0cee 0x7ae24b849b03fe) (w 0x5ac0e681670935 0xd7401941678626 0x1afc2dd416b8eea 0x225c20141cd8e12))))))) (q (q (q (q (q (q (w 0x127c24c831b0a7a 0x7f624f832112ce 0x8263d980450f49 0x84602285830de1) (w 0x1c1a10ac5a31081 0x95c131828d0dd2 0xf6c4d0816a8437 0x281424984a90722)) (q (w 0x5aa113c3370aa6 0x12ba114c07300ce 0x1d94436851708be 0x8be25f84ef0f36) (w 0x53c28983850359 0x1f3c4748b190ae6 0x1abc30786951216 0x1d942148421045e))) (q (q (w 0x29ac12c81950f36 0x13bc23282e30ac6 0x74c427422f897e 0x17c422785168467) (w 0x101419380d8846b 0x15440278107089e 0x74c2ae404f879e 0x1fdc02c869e820f)) (q (w 0x1a4113405990da 0x62e284818a8483 0x702123c31b0765 0x15240f542498be2) (w 0x12fc0f08248849f 0x4b404b816a83c3 0x25e0a981570256 0xfda096c2b90a21)))) (q (q (q (w 0x1e82124c3f90712 0x93c1f342518b06 0x5ec015424f863a 0x4400a816a8057) (w 0x6d4103400d801a 0x1262008c17d0106 0x5aa00ac4e902fa 0x452031c06300de)) (q (w 0x12520bdc1f903fe 0x2ac05680850122 0x2ae04a800c8123 0x4c005800f02d5) (w 0x3e0b6890e8017 0x59a008c4e90021 0x4e0e488c10122 0x4e00983b500ad))) (q (q (w 0x13fa02bc1c905f1 0x1bba0fcc2ff036e 0x6d405741ff84a2 0x1a4436a41b58106) (w 0x19dc4258a0084a3 0x1b6036813a84a7 0xa209dc00b04a5 0x15fc2c6402985b2)) (q (w 0xf2434f425382d2 0x96412f425b84c2 0x1be037888484bf 0x1341b7835507d1) (w 0xf3c19b89730686 0x2b2026c00b0632 0x2ae0f289ff0156 0xb842c88ac50a31))))) (q (q (q (q (w 0x7961bf8a08815b 0xf82132c81105f1 0x28c41394267862e 0x8dc44b426b84e2) (w 0x7b60f684b484db 0x1b6a054c0a914bd 0x2ae4c586df0156 0x1efc21280090f0d)) (q (w 0x2c05989e484ef 0xb7c00840b38836 0x9e603d86968023 0xf54230853b038d) (w 0x404242816d04f7 0x74c2af427f88ce 0xa3634c86408517 0x8e40b888a5104d))) (q (q (w 0x12fc0ca84651472 0x10943c2417189de 0x10943bf42938f7a 0x1e040b842958f5a) (w 0xb8c212842705aa 0x13bc25f846505ca 0x1edc063826a82e3 0x1e044d642978f12)) (q (w 0xa5c212825f06e6 0x6b4307876b01da 0xb8c0ca82590a2e 0x13bc25f846505ca) (w 0xa5c211828c81db 0x11cc22c81710f12 0x119417280ed08a6 0x12fc277803104b2)))) (q (q (q (w 0x1baa076c045052a 0x171c135417190ce 0x11f4258867505ca 0x17c05a425f84b2) (w 0x5bc02b81cb022a 0x7243e788df056e 0x4b415d884280bf 0x3b408340b593da)) (q (w 0x3b62a8829302e2 0x1143cc83f1045d 0x1df41b5879f0466 0x278c05980ed0dde) (w 0x3b600b80b3841e 0x97a096c2e905f9 0x225c04b417189de 0x79a117c8050397))) (q (q (w 0x18a2049c0930262 0x8940ab80eb07ba 0x1b2a112c259031a 0x7415f811b12b2) (w 0x1f3c46f803503de 0x7631585ed018e 0x7a400c8805012d 0x18a430180eb0e06)) (q (w 0x1fdc2ee81990d96 0x183c30a86170faa 0x2c12c84ef003a 0x13b4146801c8333) (w 0x6643d584c3140a 0x11644c889930d12 0x1dcc3d9844f08e6 0x763dd8423083a)))))) (q (q (q (q (q (w 0x18fc36d826d0331 0x5c41cf83a70c0e 0x31c2b887730f66 0x20142b441718f76) (w 0xe6400a88970342 0x124c25c82a90952 0x7200ac00b140a 0x4140e5401d88ea)) (q (w 0x4c11b8947100a 0x1b6c36f80110392 0x1eac00e817102b2 0x1be42b8875f002a) (w 0x3b43c38423083a 0x4600580b30f42 0x25bc3ec85490e31 0x154c22784ed0b22))) (q (q (w 0x6d40494015866e 0x1b7c0e4896506ea 0x2c1ce83a70db6 0x24e041822e803b) (w 0x237c1b9870303e9 0x175442e87d50f9e 0x264c38085070bae 0x964211847508b2)) (q (w 0x2b7404080e882e3 0xbe40f18131016e 0x2de00582d71272 0x524074802703bd) (w 0x2b7404181430256 0x1b6c05b82e9100a 0x106c0438171113e 0x31c2b887730f66)))) (q (q (q (w 0x2c3c382d70df2 0x1e8407687bb0022 0xb5c20d82150166 0x151428e81528023) (w 0x68c3e440278256 0x1ac43fb890b134e 0x2de2b1866b0cd2 0x9a074c42501b9)) (q (w 0x9da013c00b020a 0x4605987a10022 0x1002059c2bb1471 0x2c25980271096) (w 0x218c373874e804f 0x12cc4b38027112e 0x3b616986aa804f 0x9ec2a1880912cd))) (q (q (w 0x199400783d5038e 0x44001841b001f 0x20ea0a1c01108ce 0x440a185ad0836) (w 0x50c20d89ee8287 0x4600884670022 0x1e144a0881b0d79 0x4440882788287)) (q (w 0x16242a181ea8293 0x69c350831b09ce 0x40416b841b004a 0x5243df875f0022) (w 0x10941fe8786804b 0x4420d87a1004a 0x9420d827e804b 0x4600885830022))))) (q (q (q (q (w 0x259c040806b1249 0x960e4809502ae 0x190c33a86a301a9 0x270a035c0c708fe) (w 0x4c407681e7100a 0x1b7c00981050256 0x7403581590db6 0x1eec3b980110ebe)) (q (w 0x6c3c387a10016 0x1e40ef40138df2 0x1b6c04a8025100a 0x74236806b02b2) (w 0x1e1c3dd87730022 0x260437c87a10036 0x1022009c00b0026 0x1a8c071401b820a))) (q (q (w 0x26443918957003b 0x1ae2b1881508a6 0x1fdc10384d311c5 0x20143f2817d0106) (w 0x1b6c0e482fd05c2 0x1814301806b02b2 0xf0415b82b90576 0x29ac00b8787018e)) (q (w 0x1ecc00887ab09de 0x2c2b187bb0ee6 0x225c235804c80d7 0x744ad404d847e) (w 0x7240da88d0803b 0xe741d386db0dbe 0x2c1e082b7003a 0x5340a58408803b)))) (q (q (q (w 0x1b7c4b780a70a92 0x20141228083066e 0x56436d81c905fa 0x1e1c1e082b7003a) (w 0x16bc0358553009a 0x1eec00987bf0022 0x4e00586f90f42 0x764c589a11309)) (q (w 0x2014272819f02b9 0x1d7c09682fd0d42 0x138c2d182d7039e 0x27b2035c00b0026) (w 0x5d409b408190ae 0x1fa400e40198032 0x2c0138447086a 0x9e112809a803b))) (q (q (w 0xb60058adb0059 0x5aa015c0730055 0x6a401589670272 0xa04013802d0072) (w 0x259a013c8970f0e 0x9a00cc0eb0032 0x54c09786a1004a 0x9600e81cf112e)) (q (w 0x1f1c23c86a30e05 0x1b6c36f81b4804f 0x1a8c4ad8919073a 0xb8440287d70e06) (w 0x9c4c88361004a 0x180c15b87730032 0x29ac15d85ff0bd6 0x158c04082b90f56)))))))) (q (q (q (q (q (q (w 0x1ecc3df80110f42 0x96005801d0f0e 0x4bc0da810514b9 0x1b7c1df896508d6) (w 0x940ac86db0156 0x4c0e787a10df2 0x28a2012c00b00d6 0x134419e804b0fc2)) (q (w 0x154c162800d07aa 0x1b041e186488057 0x5407585950812 0x154c2b187710fae) (w 0x6404b4015866e 0x1e42f588c1036a 0xb9401585ff077e 0x1ecc44b801505c2))) (q (q (w 0x20415d82b9039e 0x1efc00887a10ac6 0x9a00cc00b0f0e 0x9e2ff86031322) (w 0xb943b8844f0029 0x1ecc00c8361004e 0x20415d82b90ee6 0x1efc00887a10ac6)) (q (w 0x11ac00d40158f0e 0x2ac1df896507aa 0xcdc00a81590db6 0x1be40128553009a) (w 0x1ac00981cf0f42 0xae415d85fe802b 0x31c00e87868033 0x4e00986f9002a)))) (q (q (q (w 0xeb412588cd0ab5 0x1a8444b8087012a 0x8dc005875f05ae 0x1e1c063829d0db6) (w 0x5c3d087bb0022 0xb0a00ac6f90026 0xbd200dc00b010e 0x16bc00d401d9042)) (q (w 0x31c14e86db002a 0x1e843dd80110f0e 0x5637c8013002e 0xd6a00dc087005d) (w 0x642012c00b010e 0x11fc429836308b2 0x19d41f18575059a 0x175c2ef88210d62))) (q (q (w 0x230404940278ac6 0xefc12a809d015e 0x46c07586db00aa 0x2c063862910ee) (w 0x142c3b98011004e 0x9e1e082bb018e 0x15d429b83730415 0x208435883df07c6)) (q (w 0x70a015c0c710ba 0x83417086350982 0xbe40888a530bfe 0x21c00d80f10736) (w 0x17cc37c87730f66 0x1be4008802b0c3a 0x943df85630a16 0xefc12a89650162))))) (q (q (q (q (w 0xadc01381590db6 0x1efc1e082b90576 0x1e8400a8013004a 0x4e37c80170f0e) (w 0x6200ac2d7006d 0x237c1f183690c5a 0x217441086b101a6 0x170c2b185d70baa)) (q (w 0x9ec350401b818e 0x12041a64025880e 0x1cc163800f0642 0x119c332802512ce) (w 0x3e00980030026 0x2012013c00b03cd 0x2c467402b8016 0xbe00586e8805b))) (q (q (w 0x209201bc00b1329 0x2c15140398016 0x13600584ba8097 0x145202ac00b05d5) (w 0x2c125406b8016 0x20e005851c80e7 0x9ba049c00b0629 0x2c425409b8016)) (q (w 0x25e0058096813b 0x1d52053c00b03f1 0x2c10d40ab8016 0xe1401e81c08017) (w 0x2b4318850f095e 0x17dc493869b0d8e 0x18940d680190aea 0x29ac23288190c42)))) (q (q (q (w 0x13bc25f81950ed6 0x1eaa01ec2b70ac6 0x3ac082803d044e 0x1ecc00883f1004a) (w 0x19943dd80030f7e 0x31c2b18081010e 0x1efc37c86e10f0e 0x119c00880130006)) (q (w 0x1aa007c00f0026 0xacc009403d810e 0x158c040400f801e 0x40400740138176) (w 0x1acc038818a810f 0x1344c440ad848e 0x404511882b1316 0xbea026c0690aa6))) (q (q (w 0x32c03140698056 0x2212057c1250246 0x2bc07e810300c6 0x3c085882d001e) (w 0x1a74100809c81ab 0x21401c40e3889e 0xe741d386db00ee 0x38c28b869503da)) (q (w 0x1d7c4c086a106c2 0xb8c04384db0f7e 0x13bc25f846505ca 0xe600780d5034e) (w 0xe9c35e813d1321 0x21625f84ef0476 0x26c43f80a9112d 0x129c30180850db6)))))) (q (q (q (q (w 0xb8c17280390ac6 0x35425f808708ca 0x1ecc3b9801104b2 0x1e843dd84ef001e) (w 0x2b44c240398f56 0x40426d80cb013a 0x21e00780d50072 0x26e42a586a9112d)) (q (w 0x1943ba812b0172 0x69c26d808710fe 0xe600780390202 0x40423386650049) (w 0x904012c00f0072 0x3c012804d001e 0xb40b98068801f 0x18940ca8020804b))) (q (q (w 0x1a142d440218b8e 0x8601081950ca2 0x1aba011c0230069 0x8cc007402d80b2) (w 0x218423b8a64806b 0x8201cc551079e 0x12fc01c8789018e 0x278c3d687b709de)) (q (w 0xe60188223008a 0x4401c88450df5 0xe601a800f0aa2 0x267443085990831) (w 0x191a026c551079e 0xc40e685b704b6 0x1aec1e3870c80b3 0xdcc30785c70d3e)))) (q (q (q (w 0x64301850300b2 0x129c01884f509ee 0x16615c82590ac6 0x23141cf83a30549) (w 0x1ee400640658ffe 0x127c190831b02ce 0x2674430806509a6 0xdcc144816f0a92)) (q (w 0x19612c855111be 0x180c1f183691321 0x34c43286bb134e 0x183c30b85c70fee) (w 0x2bca034c5630062 0x189400c86c705ca 0x6c408b814f0e06 0x237c1b980650372))) (q (q (w 0x129c018805900d2 0xf0415c82590ac6 0x1143d2801b099a 0x1c4200dc0450efe) (w 0x53c38181ad1032 0xc412c827306e6 0x13bc23282e3032a 0x29ac0408019097e)) (w 0x598ac6 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,2072801),(2,6287809446716622969688733140688914),(3,1769950938648330244),(4,16913465557),(5,93698687824666223289204758),(6,14631420108),(7,16644759605),(8,14429167669),(9,671105070129446965),(10,2072817),(11,2031829),(12,14610384314609596538926),(13,2776735455279692057505782583839818608334282772),(14,69288544843958177214115750927562489860),(15,8322211925),(16,149741855825782716295497410036386939215892),(17,762659318920883387312269205529),(18,140750106329128),(19,12483674284),(20,97868145918004),(21,1564844),(22,7728207190474879157423395790667826),(23,12483698833),(24,67),(25,2039920),(26,14428839976),(27,16174760113),(28,1080982118270468149),(30,9445849990948230438953),(32,15237447501879384940548),(33,279805582297411199889548951572),(34,2040039),(35,15938549896716266938413),(37,97316846575758),(38,1121528263040737393),(39,616559127185844693294929207337),(40,1860047125753815062),(41,136349710696585),(42,1153054011194597561),(43,855787295642624040),(44,419248647526205085931777834652879756140564),(46,126035018114759726174216270),(47,762640584223476978319291121689),(49,84122438541352),(51,9195020328),(52,420609776933041609161103093425636410490900),(53,17181843640),(54,1157526818993086597),(55,101165338501160),(57,122057670140046),(58,84122371432488),(60,9731907624),(61,10268778536),(62,1974485),(64,4612235508163488948244),(65,1564861),(66,8214685408644813444548354524913681),(68,15167692852),(72,72543592894139377095082119),(73,1080981022517526580),(75,999903582424842372),(79,14362550358),(82,16980074548),(83,140750240546856),(85,140750240481454),(87,101165338640424),(89,2535563670948496279326199938261045),(90,51177813401390209603075898020060315668),(91,7160000109254926541966853192302645),(102,1253428),(103,1745049),(104,120958896726068),(105,227057338851375),(108,4612194981816438407209),(110,2031700),(112,10000310324),(114,14295408692),(115,11073388584),(116,136347831246941),(119,139104932773974),(121,12618036868861837647879),(124,562197980030401761929108918074421891186692),(127,563001636306796566),(131,16712122408),(132,29319919527918515348176916),(134,16980287621),(135,136903560470614),(138,828759099466383400),(140,468430991934038023),(142,846774597487468596),(144,1531277205459083332),(154,16980582613),(157,74357793343372403699499140),(158,37783101295548812673810509),(161,39881505352686418669973527355042955305),(163,1860113646005968918),(175,549490835746889750),(176,1396172514904227881),(177,98531623699649384388550662),(178,32040113279997874037760032),(179,118207298977924),(180,1548340),(181,9798992004),(182,15101280465),(187,1315079681447600132),(188,1080987620056530996),(189,1067454278367510568),(191,1878068120661958733),(192,138552760959124),(193,4169401057656674099225),(194,4132561606655657492524),(195,11611185204),(196,11074052148),(200,33853944744784538091667500),(203,309519165997400627436425879556),(205,129661205300309603727384597),(206,1071983719807049873),(210,57730118988202070772195353),(213,945823972414286739894553821228),(214,11474383777786751598630),(215,3468379745757778223129),(217,114362363207689),(219,11879702568),(223,1139537163924963430),(226,4169428084752130580505),(228,11879456808),(231,16174686248),(232,828759099600601128),(233,16711622696),(236,1806001728584532012),(237,10367579129515149041681),(238,12415565864),(240,34155954856757214356750344),(242,9335137998564366975140),(245,1017921276784058409),(248,114859316620756203868667949),(253,136901613223976),(254,1117022464390086820),(255,15033171992),(256,122060555886739),(257,1135039063399170237),(258,138554573168781),(260,876646),(263,2040049),(264,16710942744),(265,1080948033275986066),(266,139104395952316),(267,1216014784571498502),(268,1117023562759479335),(270,8892402629997194043444),(271,16778747956),(272,12986944728737727643665),(273,1966192),(276,9799016488),(277,1720443783642538031),(278,102815344263220),(282,1337691692459679785),(286,14294851655),(289,1860034479557951510),(292,1540278906820091926),(295,990909024868671529),(296,871574470501428349508562632729),(297,1080965074632187956),(302,188022595969046),(305,12550823988),(306,855787295105818664),(307,122416283404802379837767684),(308,1139548159443697837),(314,37782326446705681499455508),(318,846777896962129972),(321,846774597487591476),(322,846777896022474804),(325,17181909032),(332,16711622708),(334,34155733486817281222803473),(339,436896998315434009),(342,1639371844329504829),(344,14227914836),(346,3763487110841554223108),(350,477416199211614252),(356,131956496638158),(357,32040297760945562395926534),(362,309519165997544756919495245870),(365,103363959160884),(366,16980090932),(371,1022420481855488052),(375,14429610036),(376,1121499673254854708),(378,56494725384528361937416607972364173316),(386,3911115110478942609412),(388,1153054009650970799),(389,27381252195),(392,1745043),(399,262472003526792244406432153644),(401,188022797295635),(402,138555177050236),(406,1468220762757849094),(407,12027628455864977121286),(412,16174424199),(415,1035945575193837702),(416,10330559509787341668357),(424,15053020595190753755202),(427,136354543165644),(435,342311506240749574),(437,138555176222816),(443,108313439240333),(445,136354543149262),(451,12544348973407935283220),(453,1139533865390080096),(461,170427859460137),(464,1135039062661013700),(471,16711950520),(480,4612122914324513988633),(491,135254830145683),(498,8744716073670656098356),(509,131956899242190),(518,122060489080982),(519,1540278906820018201),(520,1891562427138105370),(523,12987016787982039588881),(543,8264825944947502260245),(546,10330613578272711319569),(550,132506654711860),(561,37783101291041914310328400),(562,4058752127206357901353),(571,131955690741894),(577,1153054010859307228),(584,27112816739),(595,37783433282871452972195881),(599,13208364209916567142441),(601,14765695109),(611,3468379744108309454855),(615,1585320401323090000),(620,9298271534213802664132),(641,26643054691),(643,123627313031444986157334553),(646,12349284487),(651,1860048775423967273),(655,103065538317132801738752078),(658,36876406926329292692013126),(660,563003285574238233),(661,56494725384528361937416607972834058246),(674,120960574783635),(688,1720513053948624943),(703,131951395651636),(705,2039961),(716,131956228137166),(718,1720437186975457367),(719,3468402264857574285337),(731,1787965337157812228),(733,1823994134176776196),(735,1927609368179474524),(736,14765695186),(738,113811265822856),(739,3547445),(740,138552828133500),(744,3481873),(745,3547409),(748,3449113),(751,3547417),(755,3318049),(757,3252517),(762,2892073),(764,3547433),(766,14499618272979467206722),(767,1783483730447679532),(769,1819512527466643500),(770,1842030525603495980),(772,208915598762076),(783,3137847),(786,3547447),(791,1261030437799796743),(792,3252551),(795,3318087),(799,14610298737421724516418),(802,1878068121400131634),(818,15101313229),(830,2535581006945671939854045827956777),(831,1135042911891194052),(833,1720443784716337231),(837,4612194978517433884692),(840,12987016787981905371153),(851,10330613552982870114321),(852,16175087821),(854,14647097636781151133702),(856,3416445),(869,25636487227),(880,15101255893),(897,1787965337627713540),(900,14942245541958624911366),(901,210013231210558),(909,4501501007125658714150),(910,1396163717401845785),(913,123314603042287727034376258),(914,1540278906014343187),(932,16711950551),(933,139104865665236),(936,490926998093725742),(939,3210116313280856506393),(940,122058542899342),(943,16980336855),(949,1396172512890789910),(956,170428463259667),(968,1720442134777831503),(979,11437445244293854076953),(993,1139548160517644476),(997,1540282755446382614),(999,1387155418501259289),(1001,3383639),(1002,3383607),(1016,138003474981012),(1018,3579082729299831341076),(1019,3383679),(1025,141303955292256),(1029,3468402264857574031380),(1032,12416393256),(1033,4501514517924540825641),(1035,36876406926330942429200416),(1036,14056914437307206254614),(1040,3416405),(1041,89464680084040121072164881),(1043,13577312604388663361577),(1047,3449173),(1049,16175079646),(1050,15101255815),(1063,16711868600),(1065,1585320401255964704),(1066,139102516822164),(1074,3514709),(1078,3383655),(1080,84122707058824),(1083,10330613552982870097937),(1095,3449175),(1097,1724930340168548422),(1098,549490835746865190),(1099,136354408882380),(1103,34155733495824480477544465),(1104,37783433377471237355864141),(1105,10330559509787811454981),(1107,169328817643556),(1115,4612122915425703395350),(1116,3514711),(1120,114361021636741),(1122,37783433354950489835978772),(1124,3468379744108309430294),(1131,68310359903299754909147156),(1140,11363577184513824161817),(1146,122058542596243),(1164,12987070831176427241489),(1172,140752589553869),(1177,463918595878305799),(1181,36875853429412795251048468),(1191,210015110414398),(1198,114852565035847539765919788),(1199,1720443784716410974),(1200,168797668150216573936684183442075429158916),(1202,1117007068609527953),(1203,136353871487108),(1206,25636356155),(1208,170430141087763),(1211,1720442134375030846),(1216,139104865722574),(1219,1153054008510218385),(1224,14942340134597927993410),(1225,14610298741271156064322),(1228,15385147574503101579341),(1229,120409140920460),(1235,210015110414430),(1238,421967749342159459622477478531062644752388),(1242,17181712591),(1267,1540353673946374166),(1270,169328817643540),(1271,136904298971356),(1282,15973802199),(1284,139104396001444),(1286,114362497958021),(1298,16712122593),(1307,122058542571662),(1308,32039854985043497655459884),(1322,1720443784515035223),(1324,32039744336098754963087385),(1327,136349710721158),(1330,14430150804),(1332,124833028351989302738337814),(1333,67077121941551),(1334,68310360011387797246804053),(1339,14093875484396838723671),(1350,15386372553602887204914),(1369,1022575348450727482348416679942),(1375,119688268305299409180672066),(1400,15089819494548301324294),(1410,136349710737540),(1413,1116971878934913049),(1415,770030744179842629739735072788),(1420,2535563671855448907461402672087084)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2589276 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x12bc3c880f10659 0x1f5443687f70ed6 0x6431880590c1e 0x20453584ef097e) (w 0xb430440598ac6 0xfc42b180590992 0x13400d84bf04b2 0x59a00dc2230aa2)) (q (w 0xec227806d07ae 0x2142dd81ad0da6 0x29ac1718603135a 0x213c2ab8465094e) (w 0x13bc2b18195097e 0x30c53287810efe 0x6c05d80bd018e 0x3c2a880450022))) (q (q (w 0xc401a82590446 0x13c23b401b8072 0x1c8c09e402d94ca 0x58a026c4531322) (w 0x19a43b5847b007e 0x13428b80d9035a 0x179c31b808502b6 0x29ac17186030c0a)) (q (w 0x13bc2b18465094e 0x1bcc3788195097e 0x11400883f10036 0xd412c8223001e) (w 0x1e6200dc0390062 0xb602286e1005a 0xfe0228a250f31 0x82026ca250ef9)))) (q (q (q (w 0x1d2406380310f36 0xfc02684bf09de 0x861118551005a 0x6c01087490ddd) (w 0xd400780110072 0x3c107800f0b06 0x9404180a6801f 0x1efc00b874a8023)) (q (w 0x171c023401b801e 0x29ac52c80b51472 0x1ecc3b980c70ac6 0x1084214800f0f2a) (w 0x862b880090f0e 0x96194845d0a49 0x243c383c50042 0x158c2b8800f0f2a))) (q (q (w 0x2964059893a8043 0xf14063856304b2 0x1ecc3b9863f0a06 0x1e542b880090f0e) (w 0x3d4124402d801e 0x11744d386c3111e 0xf14214802d09ea 0x3c3ca80090f0e)) (q (w 0x253a016c7bb0ae2 0xb201ac71d0c3e 0x1be43dd801b0042 0x8421080dc8043) (w 0x15c400440218036 0x28e427b80348013 0xaec15c845d063e 0xb434181aa805b))))) (q (q (q (q (w 0x1fdc35c85790576 0xf141ef864710ca 0x1dcc0048787018e 0x3c3ca86f90f66) (w 0x6c2b187bb0042 0xd6004801a805b 0x1e1c06383c51189 0x1e5401684d5006a)) (q (w 0x1eec01086f9001e 0x62016c01b0ac6 0x9741728655151a 0x158c12c80f502be) (w 0x1e1a01ac3cb08b6 0xb422d80090b3e 0x8400787950df2 0x22e407940098036))) (q (q (w 0x180c4d685bb0c46 0x104357860f03e2 0x158c12c80c3017a 0x14a417182e508ae) (w 0xa9c03e87868043 0x3c3ca86f90012 0x120c3e989e6805b 0xc243e7837b0c1e)) (q (w 0x3d417e80ab056e 0x1f43c381cf0b5a 0x1be400787950012 0x1dcc03e8787034a) (w 0x2437c87950f66 0x1e842d6803d001e 0x2c12004c009005a 0xb6092812701be)))) (q (q (q (w 0xfb409f82d306ed 0xe609583d30a8a 0x372016c02d0f0d 0x6c0078795116e) (w 0x3c22b8794807b 0x18c03a8038807f 0x10943c380db023e 0x1a2a01cc0090836)) (q (w 0x5c3c3811f0176 0x1ec075800f0f2a 0x9d2020c01b0012 0xb401c811f0176) (w 0x73c08a816f0012 0x1ec00d80410f76 0xf407580091022 0x229c4b68004805b))) (q (q (w 0x18942e387f701a6 0x3a42bc86bb0d5e 0x1e543d984570ac6 0x1e5407b801b001e) (w 0x16016803d001e 0xe6a016c8930b25 0x25a01cc22b0c3e 0x2044008403d8056)) (q (w 0x1a2c26386ac8023 0x17fc06e8259078a 0x1dcc2d780110072 0x1e543dd84710f66) (w 0x15c4004803f001e 0x1400d82bb0572 0xb840c688948023 0x73c03d826503a2)))))) (q (q (q (q (q (w 0x1400882b71022 0x3c3ca84570012 0xfe12c801b0ac6 0x42446283a50309) (w 0x594263815b0d5a 0x5c3c383c5084a 0x142c004810b0ee6 0x9642b184570022)) (q (w 0xe430185e70bfe 0xaec0078795007e 0x1400d82b90f66 0x2bc0378b04800b) (w 0x12a008c0091022 0x2640a84017811e 0x103201fca5f0266 0x297c582850d05da))) (q (q (w 0xbcc0a0404181ae 0x14c0978041024e 0x121c242820102da 0x30406480f88083) (w 0x18942e389ed114e 0x158c2bc86bb0d5e 0x35c582803e808f 0x84c17688f4807f)) (q (w 0x19f43d5404b8246 0x1ecc3b983270666 0x3ec5828053141a 0x26d41d4803f0096) (w 0xc3df80410592 0x1eec00787950022 0xfe00480050f42 0x124c1a6807103d5)))) (q (q (q (w 0x782020c0090022 0x1eac0ca867d0366 0x1ecc3b9831b0082 0xec4008800f0f2a) (w 0x113c1ab80050f42 0x1e843dd801b007e 0x1eec11d801b800a 0x1e82008c6db0022)) (q (w 0x24a201fc0051066 0xeec01f83570b5a 0x4401fc0050f42 0x259458288708023) (w 0xef400d82311182 0x143d0801100ee 0x1bca002c03f0012 0x160c37d40098b06))) (q (q (w 0x6e06786f68023 0x1bb201fc5830dd5 0x117416a4041813e 0x257c2ce86cb0aee) (w 0x183c2e387f70d76 0x13bc12c8a6b04e2 0x16ac145404b8ac6 0x3c08783ae809b)) (q (w 0x3bc3cb404f800a 0x18e2d0828a80a7 0x19602281350f59 0x7242e285990b81) (w 0x19a420b86dd00f2 0x13bc22b80f500a2 0x200c2d0853f0022 0x14c032828b020e))))) (q (q (q (q (w 0x1e22028c00f000a 0x14c00f805100c6 0x12028c00f000a 0x434127406380ca) (w 0x7141b540658892 0x14c028806300ca 0x42031c00f000a 0x460028063026a)) (q (w 0xfc02281c5037d 0x14400887890efa 0x3c0028053003e 0xeb400640118446) (w 0xf9c2a483a0801b 0x93a028c31d069a 0xc19240638966 0xf9a008c0050022))) (q (q (w 0x19629f857109b2 0xd2419f83350b31 0xc74188822900a2 0x15c4002800f008a) (w 0x1942ae40518022 0x14008831d021e 0x4c0c04065801e 0x15c4031841b088e)) (q (w 0x228405b84ce8027 0xd403187230836 0xaec2b180390c0a 0x1e943b480130572) (w 0x1940e28457008a 0x4e002801100a2 0x155c04c82ed02a9 0x19fc23b81330aba)))) (q (q (q (w 0x18c2cc84470302 0xd62278571063a 0x257c36386250f4d 0x1e2c01a80450f32) (w 0x14008800f0026 0x118a009c22300a2 0x18c20d80d9047a 0x10402884570422)) (q (w 0x44009800f03fe 0x4e009801b000a 0x4c21e806300a1 0x19ac02f82508027) (w 0x11432888210b8e 0x6e002800f021e 0x6447485eb0045 0x1e3c2778a6b00d2))) (q (q (w 0x3c00280450f1a 0xae412c8425018e 0xf8c29783c10576 0x1094063801b070e) (w 0x3c00880130ef6 0x1dec063842500b2 0x3c3c5878f0f1a 0x4c0088005008a)) (q (w 0x1140c1877e8037 0x56402b86d28047 0x14a402182b705c2 0x8c07a875d0096) (w 0x1e04011802103a6 0x4c00282a70eba 0x1dfa010c01b0022 0x841538045038a))))))) (q (q (q (q (q (q (w 0x8600d8013000a 0x2c6418f83290a49 0x8e2b183c50852 0x202c46284d5063d) (w 0x29ac15c82bb0046 0xd61e285630096 0x10fc3cd876501ea 0x1df402287990216)) (q (w 0x44002801b0042 0xcac00e401b8026 0x118c29286c10746 0x9452a80c10192) (w 0x158c277868b08ae 0x241088425078a 0x3c0208013007e 0x7fc00280110062))) (q (q (w 0x12007c2230036 0x50a00dc00f009a 0x1234227839d077a 0x762d5804513de) (w 0x12fc00e89b50591 0x1143bf85ab0036 0x3c0098011000a 0x76027800e8027)) (q (w 0x121c245843102d9 0x4c2d581af089e 0x7400780050036 0xb544178410801f) (w 0x3dc46283df0252 0xf1401280350046 0x12c15d81d90bc6 0x1194171856314d6)))) (q (q (q (w 0x11a010c4bf09de 0x942db8abf0032 0x29ac12c83c51266 0x8406080c90ac6) (w 0x3c10880090062 0x14009801b003a 0x1410782230022 0x2601d816a800b)) (q (w 0x117427c83290059 0x462d6806a801f 0x55a006c3b50019 0x28141fd839908da) (w 0x8ec1d380a28027 0x5aa00cc05b02b2 0x6e12a83391182 0x23040b580610121))) (q (q (w 0x86006802f003b 0x7200dc3bf0035 0xb743e1400d801a 0x6dc013401d800a) (w 0x741f283ee8047 0x112407282dd10aa 0x112407287f1000a 0x3941f5401d800a)) (q (w 0xc7404983a10a92 0x7600e807d000a 0xcba013c2e70931 0xf344b887250492) (w 0x3d401886310b6e 0xd63ea8a68805b 0x9a01cc0cd0df1 0x39c08a81f702f6))))) (q (q (q (q (w 0x1401c4027800a 0x25844c982208073 0x18bc35388770e06 0x11e00280a48087) (w 0x143af82ef0019 0x10a006c047005e 0x108c20e81591146 0x4540138022805f)) (q (w 0x94c13e806704c6 0x140ee80e702d2 0x137416e81e48047 0x1e1c20d84250f7e) (w 0x9e00280e7003a 0x10e14282e714d9 0x1e1c2b1816903ba 0x1eec01380e7003a))) (q (q (w 0x15240fe4027800a 0x1efc3ca84dd1412 0x1e1c0738027003e 0x9e00287bb003a) (w 0x1efa021c0050085 0x1e1c20d8425042a 0xab42bc4047803a 0x141c2eb86b10aea)) (q (w 0x264c4c883510d1a 0xbbc00d86db1232 0x214c22b84590f2a 0x158c3dd87b308f2) (w 0x66c2df404b800a 0x22dc3fa82e50ea2 0x158c3d980f50a52 0x6c585404d800a)))) (q (q (q (w 0x1e5417787bb0096 0x5a40238027009a 0x743c387bf0f76 0x5843d5401b800a) (w 0x13b40c8821d1332 0xaf4385894f12ee 0x15e43ca84d303e6 0x1ecc2b1804d0aea)) (q (w 0x1efc3dd8169008e 0x19d4312801d0f0e 0x19a43fb866b0d62 0xc401c80270036) (w 0x563dd8015000a 0x152c2a4811d0275 0x6e00282ef0a7a 0x54011c50b0045))) (q (q (w 0x23410b8560804f 0x259c01e803b04d2 0x1fc0a280e10afe 0x17442e680a30142) (w 0x113c22c85fd0fee 0x107421185d50bb6 0xa7443b889f0836 0x56402d823b074e)) (q (w 0x743c3800d0db6 0x1416e850b0f66 0x1764337802e808f 0x1fc00c85cf0ba2) (w 0x6ea00cc41b028a 0x2340ea818f02ee 0x17340a289810702 0x1c24003807f0bda)))))) (q (q (q (q (q (w 0x174c31780a30142 0x1a4433a85df0bf2 0x16c11d83a70032 0x2fc00686db02b2) (w 0xb7402380bb018a 0xc400f87bf0f2a 0x142c3d9801d0f0e 0x1401c8027002a)) (q (w 0x259c00b82fc800f 0x61c0c4802b02d6 0x3600282ef02d2 0x6c10f846b0041) (w 0x1417781690a86 0x1b6c00688d7002f 0xe4345829d0f2a 0x158c00e8787084a))) (q (q (w 0x5428585710b5e 0x66013800708e2 0x22418d88970275 0x152c2a680050936) (w 0x5a428582830a82 0x205a00dc00505de 0x25c1d387ab089e 0xac4b386db0026)) (q (w 0x6c0c38189001a 0x142c2b885af0ac6 0x1262009c00508e2 0x8b4010899b040a) (w 0x56436d800d002e 0x2ec3ca82ef0026 0x16bc0b48019009a 0x11c40038571084a)))) (q (q (q (w 0x54285801d0f0e 0x1112003c0050072 0xcc003400d83b6 0x1407380428027) (w 0x1c00e803e802b 0x6600280cc802f 0xcac090832306cd 0x14944108999111e)) (q (w 0x115c34586c10d86 0x7c1e2856314ee 0x1414c884f0082 0x4c00380170422) (w 0x1a442fa8822802f 0x7e00f80528037 0xac442781c50ef5 0x140118299003a))) (q (q (w 0x158c0b480148043 0x84427801f084a 0x1c0fd80170026 0xa644274015800a) (w 0x9e0028021003e 0x23c0de823500e5 0xbe436a816f0462 0x5a4129884f0086)) (q (w 0x6c38d82e10532 0x13bc01384250ac6 0x142c0ca84bf038a 0xbc200dc0050042) (w 0x1b5c05d86230016 0x3d4006868b0336 0x213c00f878d084a 0x6c104829902d2))))) (q (q (q (q (w 0x540028021008a 0x1e00b8013000e 0xa0a005c0050531 0x1416d400d800a) (w 0x5600281888027 0x22200bc00502d1 0x144ae401b800a 0x9e002844c8043)) (q (w 0x15fa017c005043d 0x140cb4039800a 0x1060028178807f 0xa2021c00501a1) (w 0xcc3d04005800a 0x5fc2954029800e 0xcac30e8b0f1042 0x11e07a87570522))) (q (q (w 0xf43ac804902d5 0x1aa404583570026 0x93401785430036 0x5c17e8987006e) (w 0x4402a802f8b5a 0xa425085ad0066 0x9c015802e8023 0xa400880330f56)) (q (w 0x152c101800c8023 0x54190801b093e 0x20d402086650072 0x44111400d88ce) (w 0x1e84005884e8023 0x8c0084015800e 0x6f401f88268047 0x5c17c4027897e)))) (q (q (q (w 0x1a541a080270462 0x2c01a85d50be2 0x11c17082e305ca 0x65427784bf004a) (w 0x8c3d080450f32 0x17241e280f50ac6 0x541c5878b03fe 0xc400e877d0f36)) (q (w 0x1efa00ac011000e 0x54003800306d6 0x15c4285800c8007 0xe00a80110006) (w 0x180c55f84d70ae9 0x1d2a003c5bb0b6e 0x157a006c5c9003e 0x1e1c005c5ab0016))) (q (q (w 0xef44b2401f803a 0x1c36d82310162 0x1a541a08823004e 0xb8c17285d50be2) (w 0x3c40c8119006a 0x65427784bf1026 0xf143d9800d0ac6 0x862007c79501ea)) (q (w 0xa444a7832709da 0x963ea87f70486 0x2afc26a81d70041 0x862db82f5000e) (w 0x3d405f8b0f0ef1 0x64c0c78020804f 0x106c021816a8043 0x187415a805d0076)))))))) (q (q (q (q (w 0x5c01082910eae 0x191c1a0802701ea 0x117401286af0baa 0x158c01880ff08b6) (w 0x6437c80f50f66 0x8c00f800d0f2a 0x7400a80030022 0x64c1438ab28043)) (q (w 0x1c0218008804b 0x177c35c841b0682 0x158c32888650a3e 0xb2c21483de8013) (w 0x22a000c001018a 0x141648441012a 0xe40218013146e 0x415a803b02d6))) (q (q (w 0x25c414782570012 0x113c2c88017004a 0x51c124825d081e 0x142c01887d50fa6) (w 0x3d41e287b30ac6 0x343ca80190df2 0xc0088023003e 0xb843d5801d002a)) (q (w 0x601082e505c6 0xc2c2488af104cd 0x261e2817f0c8a 0x97416a8abf0ae9) (w 0x187432a802d0492 0x158c0c982870012 0xb9417180f5078a 0x22c234819c8013)))) (q (q (q (w 0x4c00282c90882 0xec0b580390086 0x164c27684f5000e 0x22e412b82610d8a) (w 0x142c01887cb1192 0xf140088563002a 0x16249801b01ea 0x141c1f081130375)) (q (w 0x7bc1a883050472 0x15dc2148abf1632 0x116c22e82d50aea 0xd0400b8009000a) (w 0x1abc2ea85f10c8e 0x8417182e50002 0x3c3d584930036 0xf1400c86f901ea))) (w 0x158c01887950f66 0x8c00f801d001a 0x2c00880150006 0x2a))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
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
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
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
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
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
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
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
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h15 h27 h28 h44 h58 h59 h63 h64 h78 h79 h96 h100 h108 h114 h116 h122 h127 h188
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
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
  have u80 := (R u96 (R u79 (R u78 Z806 78) 79) 96)
  have u21 := Z1042
  have u85 := Z1043
  have u91 := (R u27 Z1341 27)
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2589276 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u85 Z1110 85),(R Z2218 u108 108),Z3522⟩,⟨(R u78 Z284 78),(R Z1338 u122 122),Z2475,Z3787⟩,⟨(R u79 Z545 79),(R u96 (R Z1658 u80 80) 96),Z2842,Z3983⟩,⟨(R u114 Z924 114),Z1958,Z3204,Z4118⟩⟩,⟨⟨(R u1 Z44 1),(R u85 Z1159 85),Z2335,Z3577⟩,⟨Z378,(R u96 Z1439 96),Z2594,Z3835⟩,⟨(R (R Z613 u80 80) u108 108),(R u114 (R u100 Z1754 100) 114),Z2899,Z4007⟩,⟨Z969,Z2020,(R u96 Z3303 96),(R Z4138 u60 60)⟩⟩,⟨⟨(R u1 Z104 1),(R u96 Z1213 96),(R u78 Z2370 78),Z3666⟩,⟨Z469,(R u96 Z1527 96),(R (R (R Z2668 u36 36) u50 50) u60 60),Z3882⟩,⟨(R (R u78 Z720 78) u80 80),(R u100 Z1845 100),(R u121 Z2938 121),Z4030⟩,⟨(R Z1014 u28 28),Z2061,Z3331,(R Z1014 u28 28)⟩⟩,⟨⟨(R u100 Z174 100),(R u57 (R u27 Z1251 27) 57),Z2409,Z3737⟩,⟨(R u78 Z502 78),Z1553,(R u114 Z2792 114),Z3921⟩,⟨(R u21 (R u1 Z842 1) 21),Z1905,Z3105,Z4083⟩,⟨(R u85 Z1064 85),(R (R Z2141 u44 44) u58 58),Z3445,(R u85 Z1064 85)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),Z1129,Z2222,Z3545⟩,⟨(R u78 Z293 78),(R u27 Z1358 27),(R Z2485 u80 80),Z3799⟩,⟨(R Z562 u91 91),(R u37 (R u1 Z1677 1) 37),(R Z2858 u127 127),Z3991⟩,⟨(R u114 Z929 114),(R u37 Z1969 37),(R Z3209 u122 122),Z4122⟩⟩,⟨⟨(R u65 Z64 65),(R u85 Z1169 85),Z2346,Z3602⟩,⟨(R Z401 u80 80),(R u21 Z1452 21),(R Z2615 u59 59),Z3861⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),Z1782,(R Z2910 u116 116),(R Z4011 u60 60)⟩,⟨(R Z988 u91 91),(R u100 Z2042 100),(R u96 Z3308 96),Z4150⟩⟩,⟨⟨(R u65 Z125 65),Z1220,(R u78 Z2374 78),Z3708⟩,⟨Z479,Z1533,(R u37 (R u21 Z2719 21) 37),Z3898⟩,⟨(R u79 Z764 79),(R (R (R u100 Z1868 100) u108 108) u116 116),(R u121 Z2942 121),Z4037⟩,⟨Z1029,(R u57 Z2074 57),Z3341,Z1029⟩⟩,⟨⟨Z178,(R Z1282 u91 91),(R u79 Z2417 79),Z3758⟩,⟨Z509,(R u96 (R u79 Z1587 79) 96),(R u114 Z2797 114),Z3927⟩,⟨(R u85 (R u65 Z868 65) 85),(R u37 Z1910 37),(R u63 (R u57 Z3117 57) 63),Z4089⟩,⟨Z1076,(R (R Z2166 u108 108) u122 122),Z3488,Z1076⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u21 Z1140 21),Z2299,Z3564⟩,⟨Z333,(R (R (R u27 Z1366 27) u28 28) u59 59),(R Z2511 u50 50),Z3823⟩,⟨Z570,(R u101 (R u65 Z1703 65) 101),Z2865,Z3997⟩,⟨Z943,(R u101 Z1987 101),(R u63 Z3231 63),Z4128⟩⟩,⟨⟨(R u65 Z68 65),Z1182,(R u78 Z2359 78),Z3635⟩,⟨Z406,(R u85 Z1487 85),(R Z2620 u59 59),Z3874⟩,⟨(R u79 Z656 79),(R u100 Z1796 100),(R u57 Z2925 57),Z4017⟩,⟨Z993,(R u100 Z2048 100),Z3317,Z4155⟩⟩,⟨⟨(R u65 Z130 65),(R u96 Z1226 96),Z2383,Z3715⟩,⟨(R u78 Z491 78),(R u96 Z1539 96),(R u101 (R u85 Z2745 85) 101),Z3905⟩,⟨(R (R u79 Z772 79) u80 80),(R u37 (R Z1888 u5 5) 37),(R u121 Z3028 121),Z4043⟩,⟨(R Z1040 u116 116),(R u121 Z2096 121),Z3395,(R Z1040 u116 116)⟩⟩,⟨⟨(R u100 Z182 100),(R (R Z1311 u28 28) u58 58),Z2435,Z3762⟩,⟨(R u27 Z520 27),(R u96 Z1643 96),Z2812,Z3933⟩,⟨Z894,(R u101 Z1934 101),Z3158,Z4096⟩,⟨(R u21 Z1083 21),Z2170,Z3508,(R u21 Z1083 21)⟩⟩⟩,⟨⟨⟨Z35,(R u21 Z1144 21),Z2325,Z3570⟩,⟨(R u79 Z344 79),Z1435,(R (R (R u114 Z2589 114) u116 116) u122 122),Z3828⟩,⟨(R (R Z590 u28 28) u44 44),(R u100 Z1749 100),(R Z2884 u64 64),Z4003⟩,⟨(R u27 Z954 27),(R u101 Z2000 101),(R (R u63 (R Z3236 u59 59) 63) u64 64),Z4134⟩⟩,⟨⟨Z87,Z1195,Z2366,Z3651⟩,⟨Z455,Z1507,(R Z2643 u116 116),Z3878⟩,⟨(R u78 Z715 78),(R u100 Z1800 100),(R (R (R u57 Z2929 57) u58 58) u59 59),Z4024⟩,⟨Z1005,Z2053,Z3322,Z4159⟩⟩,⟨⟨Z155,(R u57 (R u27 Z1239 27) 57),(R u63 Z2390 63),Z3721⟩,⟨(R u78 Z497 78),(R u78 Z1543 78),(R Z2776 u50 50),Z3914⟩,⟨Z795,(R u101 Z1894 101),(R (R Z3100 u116 116) u122 122),(R Z4047 u60 60)⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2117,Z3434,(R u21 (R Z1059 u5 5) 21)⟩⟩,⟨⟨(R u100 Z186 100),Z1316,(R (R Z2458 u44 44) u64 64),Z3773⟩,⟨(R u27 Z532 27),(R u96 (R Z1653 u80 80) 96),(R u63 Z2823 63),(R Z3937 u60 60)⟩,⟨Z920,(R u101 Z1939 101),(R (R Z3181 u58 58) u64 64),Z4100⟩,⟨(R u85 Z1106 85),(R (R Z2194 u44 44) u59 59),Z3515,(R u85 Z1106 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u85 Z1111 85),(R Z2219 u108 108),Z3524⟩,⟨(R u78 Z287 78),(R Z1339 u122 122),(R Z2482 u108 108),Z3789⟩,⟨Z547,Z1659,Z2851,Z3984⟩,⟨(R u114 Z925 114),(R u37 Z1959 37),(R Z3205 u122 122),Z4119⟩⟩,⟨⟨(R u1 Z45 1),(R u85 Z1166 85),Z2340,Z3578⟩,⟨Z379,Z1440,Z2598,Z3839⟩,⟨(R (R Z614 u80 80) u108 108),(R u114 Z1755 114),Z2900,Z4008⟩,⟨Z972,Z2025,(R u96 Z3305 96),Z4139⟩⟩,⟨⟨(R u65 Z116 65),(R u96 Z1216 96),(R u78 Z2371 78),Z3668⟩,⟨Z473,(R u96 (R u78 Z1529 78) 96),(R (R (R Z2671 u36 36) u50 50) u60 60),Z3883⟩,⟨(R (R u78 Z721 78) u80 80),(R (R (R u100 Z1865 100) u108 108) u116 116),(R u121 Z2939 121),(R Z4031 u60 60)⟩,⟨(R Z1015 u28 28),Z2064,Z3333,(R Z1015 u28 28)⟩⟩,⟨⟨Z175,(R u121 Z1268 121),(R u79 Z2412 79),Z3746⟩,⟨(R u78 Z503 78),(R u63 (R u27 Z1566 27) 63),Z2793,Z3922⟩,⟨(R u21 (R u1 Z847 1) 21),(R u37 Z1906 37),(R u63 (R u57 Z3106 57) 63),Z4084⟩,⟨(R u85 Z1066 85),(R (R Z2143 u44 44) u58 58),Z3446,(R u85 Z1066 85)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u21 Z1130 21),Z2276,Z3546⟩,⟨(R Z296 u69 69),(R (R (R u27 Z1363 27) u28 28) u59 59),(R (R Z2486 u80 80) u108 108),Z3810⟩,⟨Z565,(R u37 (R u1 Z1678 1) 37),Z2859,Z3992⟩,⟨Z930,(R u37 Z1970 37),(R Z3210 u122 122),Z4124⟩⟩,⟨⟨(R u65 Z65 65),(R u85 Z1170 85),(R Z2354 u14 14),Z3603⟩,⟨(R Z403 u80 80),(R u21 Z1455 21),(R Z2616 u59 59),Z3866⟩,⟨(R u79 (R u78 Z645 78) 79),Z1785,(R Z2911 u116 116),(R Z4012 u60 60)⟩,⟨Z989,(R u100 Z2043 100),(R u96 Z3309 96),(R Z4151 u60 60)⟩⟩,⟨⟨(R u65 Z126 65),(R u96 Z1222 96),(R u78 Z2375 78),Z3710⟩,⟨(R u78 Z486 78),(R u78 Z1536 78),(R u37 (R u21 Z2720 21) 37),Z3899⟩,⟨(R u79 Z767 79),(R (R (R u100 Z1869 100) u108 108) u116 116),(R u121 Z2943 121),Z4039⟩,⟨(R Z1037 u116 116),(R u57 Z2076 57),Z3351,(R Z1037 u116 116)⟩⟩,⟨⟨Z179,Z1288,(R u79 Z2421 79),Z3759⟩,⟨Z512,(R u96 Z1637 96),Z2803,Z3929⟩,⟨(R u85 (R u65 Z873 65) 85),(R u37 Z1911 37),(R u63 (R u57 Z3118 57) 63),Z4090⟩,⟨(R u21 Z1078 21),(R (R Z2167 u108 108) u122 122),Z3491,(R u21 Z1078 21)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u21 Z1141 21),(R u101 Z2304 101),Z3566⟩,⟨(R u79 Z334 79),(R u96 Z1431 96),(R u121 (R u114 Z2516 114) 121),Z3825⟩,⟨Z576,(R u101 (R u65 Z1704 65) 101),(R Z2880 u64 64),Z3998⟩,⟨(R u27 Z944 27),(R u101 Z1995 101),(R (R u63 (R Z3232 u59 59) 63) u64 64),Z4129⟩⟩,⟨⟨(R u65 Z69 65),Z1188,Z2361,Z3639⟩,⟨(R u65 Z434 65),(R u85 Z1490 85),Z2636,Z3875⟩,⟨(R u78 Z704 78),(R u100 Z1797 100),(R u57 Z2926 57),Z4020⟩,⟨Z995,(R u100 Z2049 100),Z3318,(R Z4156 u60 60)⟩⟩,⟨⟨Z139,Z1227,(R u63 Z2385 63),Z3716⟩,⟨(R u78 Z492 78),(R u96 (R u78 Z1540 78) 96),Z2753,Z3907⟩,⟨(R (R u79 Z773 79) u80 80),(R u101 Z1889 101),(R u121 Z3039 121),Z4044⟩,⟨(R Z1041 u116 116),(R u121 Z2100 121),Z3399,(R Z1041 u116 116)⟩⟩,⟨⟨(R u100 Z183 100),(R (R Z1312 u28 28) u58 58),Z2437,Z3763⟩,⟨Z521,(R u96 Z1645 96),Z2813,Z3934⟩,⟨Z897,(R u101 Z1936 101),Z3178,(R Z4097 u60 60)⟩,⟨(R u21 Z1085 21),Z2183,Z3509,(R u21 Z1085 21)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1154,Z2329,Z3572⟩,⟨(R u79 Z346 79),Z1436,(R (R (R u114 Z2591 114) u116 116) u122 122),Z3829⟩,⟨(R (R Z591 u28 28) u44 44),(R u114 (R u100 Z1750 100) 114),(R Z2885 u64 64),Z4004⟩,⟨(R u27 Z956 27),Z2009,(R u63 (R Z3237 u59 59) 63),Z4135⟩⟩,⟨⟨Z88,Z1201,Z2367,Z3661⟩,⟨Z459,Z1518,(R Z2644 u116 116),Z3879⟩,⟨(R u78 Z717 78),(R u100 Z1801 100),(R u121 Z2935 121),Z4025⟩,⟨(R Z1010 u28 28),(R u100 Z2054 100),Z3325,(R Z4162 u60 60)⟩⟩,⟨⟨Z158,(R u57 Z1242 57),(R u63 Z2394 63),Z3722⟩,⟨(R u78 Z498 78),Z1544,(R Z2778 u50 50),(R Z3915 u60 60)⟩,⟨(R (R (R Z798 u14 14) u15 15) u32 32),(R u101 Z1895 101),(R (R Z3101 u108 108) u122 122),Z4048⟩,⟨(R u85 Z1060 85),(R (R Z2138 u44 44) u58 58),Z3436,(R u85 Z1060 85)⟩⟩,⟨⟨(R u100 Z187 100),Z1328,(R Z2459 u64 64),Z3774⟩,⟨(R u79 Z539 79),(R u96 (R Z1655 u80 80) 96),(R u63 Z2824 63),Z3938⟩,⟨Z921,(R u101 Z1940 101),(R (R Z3184 u58 58) u64 64),Z4114⟩,⟨(R u85 Z1107 85),(R (R Z2195 u44 44) u59 59),Z3517,(R u85 Z1107 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),(R u85 Z1112 85),(R Z2220 u108 108),Z3525⟩,⟨(R u78 Z288 78),(R Z1340 u122 122),(R (R Z2483 u80 80) u108 108),Z3792⟩,⟨(R u79 Z551 79),(R u37 (R u1 Z1666 1) 37),(R Z2853 u127 127),Z3989⟩,⟨Z926,(R u37 Z1960 37),(R Z3206 u122 122),Z4120⟩⟩,⟨⟨(R u65 Z62 65),(R u85 Z1167 85),Z2341,Z3579⟩,⟨Z382,(R Z1444 u91 91),Z2604,Z3840⟩,⟨(R (R Z616 u80 80) u108 108),(R u114 Z1758 114),(R Z2907 u116 116),Z4009⟩,⟨Z981,Z2026,(R u96 Z3306 96),Z4148⟩⟩,⟨⟨(R u65 Z117 65),(R u96 Z1217 96),Z2372,Z3670⟩,⟨Z474,(R u96 Z1530 96),(R u37 (R u21 Z2710 21) 37),Z3885⟩,⟨(R (R u78 Z723 78) u80 80),(R (R u100 Z1866 100) u108 108),(R u121 Z2940 121),Z4032⟩,⟨Z1017,(R u57 Z2067 57),Z3337,Z1017⟩⟩,⟨⟨(R u100 Z176 100),(R u121 Z1271 121),Z2413,Z3752⟩,⟨(R u78 Z504 78),(R u63 (R u27 Z1571 27) 63),Z2794,Z3923⟩,⟨(R u21 (R u1 Z849 1) 21),(R u37 Z1907 37),(R u57 Z3111 57),Z4085⟩,⟨(R u85 Z1068 85),Z2152,Z3470,(R u85 Z1068 85)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u21 Z1131 21),(R u37 Z2278 37),Z3547⟩,⟨(R (R Z326 u5 5) u15 15),(R (R (R u27 Z1364 27) u28 28) u59 59),(R (R Z2487 u80 80) u108 108),Z3816⟩,⟨Z566,(R u101 (R u65 Z1692 65) 101),Z2862,Z3995⟩,⟨Z936,(R u101 Z1985 101),(R u63 Z3225 63),Z4126⟩⟩,⟨⟨(R u65 Z66 65),(R u85 Z1171 85),Z2356,Z3620⟩,⟨(R Z404 u80 80),(R u21 Z1456 21),(R Z2618 u59 59),Z3868⟩,⟨(R u79 (R u78 Z647 78) 79),(R Z1787 u36 36),(R u57 Z2923 57),Z4013⟩,⟨Z990,(R u100 Z2044 100),(R u96 Z3310 96),Z4152⟩⟩,⟨⟨(R u65 Z128 65),(R u96 Z1223 96),Z2376,Z3712⟩,⟨Z488,(R u96 Z1537 96),(R u101 (R u85 Z2736 85) 101),Z3900⟩,⟨(R u79 Z770 79),(R (R (R u100 Z1870 100) u108 108) u116 116),(R u121 Z2944 121),Z4040⟩,⟨(R Z1038 u116 116),(R u57 Z2080 57),Z3384,(R Z1038 u116 116)⟩⟩,⟨⟨(R u100 Z180 100),Z1305,(R u79 Z2426 79),Z3760⟩,⟨(R u27 Z515 27),(R u96 Z1639 96),Z2806,Z3930⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 Z1932 101),(R u121 Z3137 121),Z4092⟩,⟨(R u21 Z1080 21),(R Z2168 u122 122),Z3495,(R u21 Z1080 21)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u21 Z1142 21),(R u101 Z2311 101),Z3568⟩,⟨(R u79 Z335 79),(R u96 Z1432 96),(R u114 Z2586 114),Z3826⟩,⟨(R (R Z588 u28 28) u44 44),Z1712,(R Z2881 u64 64),Z3999⟩,⟨(R u27 Z945 27),(R u101 Z1996 101),(R (R u63 (R Z3233 u59 59) 63) u64 64),(R Z4130 u60 60)⟩⟩,⟨⟨(R u65 Z70 65),Z1189,(R u78 Z2362 78),Z3645⟩,⟨(R u65 Z437 65),Z1496,(R Z2641 u116 116),Z3876⟩,⟨(R u78 Z706 78),(R u100 Z1798 100),(R u57 Z2927 57),Z4021⟩,⟨Z999,(R u100 Z2050 100),Z3319,(R Z4157 u60 60)⟩⟩,⟨⟨Z141,(R u96 Z1228 96),Z2387,Z3718⟩,⟨Z495,(R u96 Z1541 96),Z2767,Z3908⟩,⟨(R (R u79 Z774 79) u80 80),(R u101 Z1890 101),Z3085,Z4045⟩,⟨(R u21 Z1044 21),(R u121 Z2102 121),Z3432,(R u21 Z1044 21)⟩⟩,⟨⟨Z184,(R Z1313 u58 58),Z2439,Z3764⟩,⟨(R u27 Z522 27),(R u96 Z1647 96),(R u63 Z2814 63),Z3935⟩,⟨(R Z906 u50 50),(R u101 Z1937 101),(R (R Z3179 u58 58) u64 64),(R Z4098 u60 60)⟩,⟨(R u85 Z1103 85),(R (R Z2191 u44 44) u59 59),Z3510,(R u85 Z1103 85)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u85 Z1156 85),Z2330,Z3574⟩,⟨(R Z349 u69 69),(R u96 Z1437 96),(R (R u114 Z2592 114) u122 122),Z3830⟩,⟨Z594,(R u114 (R u100 Z1752 100) 114),Z2887,Z4005⟩,⟨Z959,Z2011,Z3301,Z4136⟩⟩,⟨⟨(R u1 Z92 1),(R Z1203 u32 32),(R u78 Z2368 78),Z3663⟩,⟨Z462,(R (R Z1521 u14 14) u32 32),(R Z2645 u116 116),Z3880⟩,⟨(R (R u78 Z718 78) u80 80),Z1811,(R u121 Z2936 121),Z4027⟩,⟨(R Z1011 u28 28),(R u100 Z2055 100),Z3327,Z4163⟩⟩,⟨⟨(R Z163 u36 36),(R u57 Z1245 57),(R u63 Z2399 63),Z3724⟩,⟨Z499,(R u78 Z1545 78),(R u114 Z2790 114),Z3916⟩,⟨Z830,(R u101 Z1898 101),(R (R (R Z3102 u108 108) u116 116) u122 122),Z4081⟩,⟨(R u85 Z1061 85),(R Z2139 u44 44),Z3437,(R u85 Z1061 85)⟩⟩,⟨⟨Z188,(R Z1336 u122 122),(R (R Z2460 u44 44) u64 64),Z3784⟩,⟨Z542,(R u96 (R Z1656 u80 80) 96),Z2829,Z3981⟩,⟨(R u114 Z922 114),(R u101 Z1941 101),Z3198,Z4115⟩,⟨(R u85 Z1108 85),(R Z2196 u59 59),Z3519,(R u85 Z1108 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1128,(R Z2221 u108 108),Z3540⟩,⟨(R u78 Z291 78),(R u27 Z1352 27),(R (R Z2484 u80 80) u108 108),Z3795⟩,⟨(R u79 Z556 79),(R u37 (R u1 Z1672 1) 37),(R Z2856 u127 127),Z3990⟩,⟨(R u114 Z927 114),(R u37 Z1961 37),(R Z3207 u122 122),(R Z4121 u60 60)⟩⟩,⟨⟨(R u65 Z63 65),(R u85 Z1168 85),Z2343,Z3598⟩,⟨(R Z400 u80 80),(R u21 Z1449 21),Z2613,Z3854⟩,⟨(R (R Z617 u80 80) u108 108),Z1765,(R Z2908 u116 116),Z4010⟩,⟨(R Z983 u91 91),Z2031,Z3307,Z4149⟩⟩,⟨⟨(R u65 Z118 65),(R u96 Z1219 96),(R u78 Z2373 78),Z3707⟩,⟨Z475,(R u78 Z1532 78),(R u37 (R u21 Z2716 21) 37),Z3886⟩,⟨(R u79 Z762 79),(R (R u100 Z1867 100) u116 116),(R u121 Z2941 121),Z4036⟩,⟨Z1026,(R u57 Z2070 57),Z3339,Z1026⟩⟩,⟨⟨(R u100 Z177 100),(R u121 Z1280 121),(R u79 Z2415 79),Z3756⟩,⟨Z505,(R u96 (R u79 Z1582 79) 96),(R u114 Z2796 114),Z3926⟩,⟨(R u85 (R u65 Z862 65) 85),(R u37 Z1908 37),(R u57 Z3112 57),Z4086⟩,⟨(R u85 (R Z1075 u69 69) 85),(R (R Z2164 u108 108) u122 122),Z3473,(R u85 (R Z1075 u69 69) 85)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u21 Z1133 21),(R u37 Z2287 37),Z3563⟩,⟨(R u79 Z331 79),(R (R (R u27 Z1365 27) u28 28) u59 59),Z2488,Z3817⟩,⟨Z567,(R u101 (R u65 Z1698 65) 101),Z2863,Z3996⟩,⟨(R u27 Z941 27),(R u101 Z1986 101),(R u63 Z3227 63),Z4127⟩⟩,⟨⟨(R u65 Z67 65),Z1180,Z2358,Z3632⟩,⟨(R Z405 u80 80),(R u85 Z1475 85),(R Z2619 u59 59),Z3873⟩,⟨(R u79 (R u78 Z648 78) 79),(R Z1788 u36 36),(R u57 Z2924 57),Z4014⟩,⟨Z992,Z2045,(R Z3311 u127 127),Z4154⟩⟩,⟨⟨(R u65 Z129 65),(R u96 Z1225 96),Z2382,Z3713⟩,⟨Z489,(R u96 (R u78 Z1538 78) 96),(R u101 (R u85 Z2742 85) 101),Z3901⟩,⟨(R (R u79 Z771 79) u80 80),(R u37 Z1873 37),(R u121 Z3027 121),Z4041⟩,⟨(R Z1039 u116 116),(R u121 Z2093 121),Z3394,(R Z1039 u116 116)⟩⟩,⟨⟨Z181,(R (R Z1310 u28 28) u58 58),(R Z2429 u127 127),Z3761⟩,⟨Z516,(R u96 Z1641 96),(R u63 Z2811 63),Z3931⟩,⟨Z883,(R u101 Z1933 101),(R u121 Z3138 121),Z4095⟩,⟨(R u21 Z1081 21),(R (R Z2169 u108 108) u122 122),Z3505,(R u21 Z1081 21)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u21 Z1143 21),(R u101 Z2317 101),Z3569⟩,⟨(R u79 Z343 79),(R u96 Z1433 96),(R (R (R u114 Z2588 114) u116 116) u122 122),Z3827⟩,⟨(R (R Z589 u28 28) u44 44),(R (R Z1735 u36 36) u50 50),(R Z2883 u64 64),Z4000⟩,⟨Z946,(R u101 Z1999 101),(R (R u63 (R Z3234 u59 59) 63) u64 64),Z4131⟩⟩,⟨⟨(R u65 Z71 65),Z1194,(R u78 Z2365 78),Z3649⟩,⟨(R u65 Z449 65),Z1500,(R Z2642 u116 116),Z3877⟩,⟨(R u78 Z707 78),(R u100 Z1799 100),(R u57 Z2928 57),Z4023⟩,⟨Z1001,Z2051,Z3321,Z4158⟩⟩,⟨⟨Z149,Z1235,(R u63 Z2388 63),Z3719⟩,⟨(R u78 Z496 78),(R u96 (R u78 Z1542 78) 96),Z2768,Z3911⟩,⟨(R (R u79 Z775 79) u80 80),(R u101 Z1891 101),(R (R (R Z3099 u108 108) u116 116) u122 122),Z4046⟩,⟨(R u21 Z1046 21),(R u121 Z2106 121),Z3433,(R u21 Z1046 21)⟩⟩,⟨⟨(R u100 Z185 100),(R (R Z1314 u28 28) u58 58),(R (R Z2456 u44 44) u64 64),Z3769⟩,⟨(R u27 Z528 27),(R u96 Z1650 96),(R u63 Z2815 63),Z3936⟩,⟨(R Z908 u50 50),(R u101 Z1938 101),(R (R Z3180 u58 58) u64 64),Z4099⟩,⟨(R u85 Z1104 85),(R (R Z2193 u44 44) u59 59),Z3512,(R u85 Z1104 85)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u85 Z1157 85),Z2332,Z3575⟩,⟨Z353,(R u96 Z1438 96),(R (R (R u114 Z2593 114) u116 116) u122 122),Z3833⟩,⟨(R Z612 u80 80),(R u100 Z1753 100),Z2893,Z4006⟩,⟨Z968,Z2019,Z3302,Z4137⟩⟩,⟨⟨(R u1 Z103 1),(R Z1206 u32 32),Z2369,Z3665⟩,⟨Z463,(R (R Z1524 u14 14) u32 32),Z2654,Z3881⟩,⟨(R (R u78 Z719 78) u80 80),Z1817,(R u121 Z2937 121),Z4028⟩,⟨(R Z1013 u28 28),(R u100 Z2056 100),Z3328,(R Z4165 u60 60)⟩⟩,⟨⟨Z173,(R u57 (R u27 Z1248 27) 57),(R Z2404 u15 15),Z3735⟩,⟨Z500,(R u78 Z1546 78),(R u114 Z2791 114),Z3920⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 (R Z1904 u69 69) 101),(R (R (R Z3104 u108 108) u116 116) u122 122),Z4082⟩,⟨(R u85 Z1062 85),(R (R Z2140 u44 44) u58 58),Z3439,(R u85 Z1062 85)⟩⟩,⟨⟨Z247,(R Z1337 u122 122),(R (R Z2461 u44 44) u64 64),Z3786⟩,⟨(R u79 Z543 79),(R u96 (R Z1657 u80 80) 96),Z2838,Z3982⟩,⟨Z923,Z1957,Z3199,Z4117⟩,⟨(R u85 Z1109 85),(R Z2217 u108 108),Z3521,(R u85 Z1109 85)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
