import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s2612989 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424565) (lf 57349) (lf 57349)) (lf 303139) (lf 17114325167) (lf 140202699612375)) (node (node (lf 9740061023700435124228) (lf 3482023) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 1925293) (lf 13356277897) (lf 16712016103)) (node (node (lf 7748434236364146507923) (lf 11274616867) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 864788446912544936) (lf 6510223377) (lf 17181909224)) (node (node (lf 153933305774088) (lf 14228676692) (lf 153933305774088) (lf 153933305774088)) (lf 4228358203) (lf 1810525) (lf 1157564759124410560))) (node (node (node (lf 872488965) (lf 3293509) (lf 872488965) (lf 872488965)) (lf 11611218085) (lf 106115557105825) (lf 123710025212065)) (node (node (lf 11342651529) (lf 3408255) (lf 11342651529) (lf 11342651529)) (lf 11879686285) (lf 1794255) (lf 8389501005)) (node (node (lf 46732801187861) (lf 15435874339) (lf 46732801187861) (lf 46732801187861)) (lf 1387141674136125460) (lf 14698586323) (lf 16846119099)) (node (node (lf 10404369013426366930962) (lf 126458065109076) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 68723570860085) (lf 68725718491165) (lf 3547567))) (node (node (node (lf 11074183301) (lf 3539285) (lf 11074183301) (lf 11074183301)) (lf 11342766215) (lf 1630403) (lf 15638225061)) (node (node (lf 918828891648401540) (lf 85772107743256) (lf 918828891648401540) (lf 918828891648401540)) (lf 91277957943850287122137102) (lf 14027432077) (lf 140203773452463)) (node (node (lf 99516339626117) (lf 117659019165736) (lf 99516339626117) (lf 99516339626117)) (lf 12819308711) (lf 117112082825364) (lf 1153060609606910140)) (node (node (lf 103914654638235) (lf 16644833376) (lf 103914654638235) (lf 103914654638235)) (lf 139101174472891) (lf 139103053717709) (lf 3424537))) (node (node (node (lf 11208302727) (lf 3514795) (lf 11208302727) (lf 11208302727)) (lf 10920940892388331913224) (lf 56630687948871) (lf 13208337187768711561254)) (node (node (lf 7674638247921714299016) (lf 139648178307096) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 4362477615) (lf 7449731087) (lf 1657385142991847472)) (node (node (lf 10256777027746147745798) (lf 15772057652) (lf 10256777027746147745798) (lf 10256777027746147745798)) (lf 12953526425) (lf 999917328870719638) (lf 1153061709118554334)) (node (lf 1288081174635429902) (lf 9298023808194401632412) (lf 6510338135) (lf 3309863)))) (node (node (node (node (lf 9518817198302440767492) (lf 3391803) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1351843) (lf 1441187619047702576) (lf 1144037465621479630)) (node (node (lf 92919001325703) (lf 3391859) (lf 92919001325703) (lf 92919001325703)) (lf 1053944579064430754) (lf 15638077577) (lf 16712016041)) (node (node (lf 46730922074131) (lf 12885426211) (lf 46730922074131) (lf 46730922074131)) (lf 3959857203) (lf 15101206733) (lf 140754200363192)) (node (node (lf 88520954912905) (lf 15033983072) (lf 88520954912905) (lf 88520954912905)) (lf 12819341499) (lf 68725718605909) (lf 3162371))) (node (node (node (lf 2483134469) (lf 3342663) (lf 2483134469) (lf 2483134469)) (lf 12148121765) (lf 141300197695649) (lf 123709890896033)) (node (node (lf 24740957921293) (lf 3539327) (lf 24740957921293) (lf 24740957921293)) (lf 15906218149) (lf 5436448837) (lf 16980484269)) (node (node (lf 86321931657363) (lf 1925283) (lf 86321931657363) (lf 86321931657363)) (lf 101716973740197) (lf 14698569875) (lf 68726792364093)) (node (node (lf 102265051635858) (lf 138552693194836) (lf 102265051635858) (lf 102265051635858)) (lf 68723839311925) (lf 123709890978005) (lf 3326217))) (node (node (node (lf 1105927) (lf 3473751) (lf 1105927) (lf 1105927)) (lf 127005338427527) (lf 1459208065340948484) (lf 15906709669)) (node (node (lf 3154239495) (lf 98966247473176) (lf 3154239495) (lf 3154239495)) (lf 16040468655) (lf 15906611405) (lf 1076488969238724782)) (node (node (lf 6641530511650192507012) (lf 15771959336) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 12013854871) (lf 52232641372183) (lf 2089087)) (node (node (lf 6936696433977169445004) (lf 16644882534) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 106115557138605) (lf 9298167940976811344076) (lf 3244315))) (node (node (node (lf 11208417415) (lf 3408231) (lf 11208417415) (lf 11208417415)) (lf 6789194545579406164104) (lf 14430101703) (lf 127008828350631)) (node (node (lf 1204243) (lf 98966515908636) (lf 1204243) (lf 1204243)) (lf 4362477613) (lf 16040730831) (lf 1007667)) (node (node (lf 118207768879239) (lf 12885450816) (lf 118207768879239) (lf 118207768879239)) (lf 16711622809) (lf 6241869851) (lf 1148555359906676926)) (node (lf 123705863938201) (lf 69823350956091) (lf 69825364451415) (lf 3457321)))) (node (node (node (node (lf 1597573) (lf 3408193) (lf 1597573) (lf 1597573)) (lf 1351717) (lf 175926223028272) (lf 53332690051153)) (node (node (lf 92918464454789) (lf 3375485) (lf 92918464454789) (lf 92918464454789)) (lf 3288702989) (lf 127556637982856) (lf 909419)) (node (node (lf 15944596496389) (lf 1335363) (lf 15944596496389) (lf 15944596496389)) (lf 12550840499) (lf 1008921229322190992) (lf 8389615675)) (node (node (lf 828750302635278484) (lf 2031683) (lf 828750302635278484) (lf 828750302635278484)) (lf 12550824091) (lf 68725987057749) (lf 3260675))) (node (node (node (lf 4630814725) (lf 3293515) (lf 4630814725) (lf 4630814725)) (lf 1368103) (lf 9445602264933595480224) (lf 1013431976714698912)) (node (node (lf 9887797121271134789636) (lf 98965710602256) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 1433647) (lf 6241755205) (lf 1957999)) (node (node (lf 117108525670547) (lf 16912769148) (lf 117108525670547) (lf 117108525670547)) (lf 103915996881045) (lf 1531274456545771540) (lf 14020088513050138345532)) (node (node (lf 1286173) (lf 14362173526) (lf 1286173) (lf 1286173)) (lf 33538661785629) (lf 121510733455517) (lf 3457297))) (node (node (node (lf 4764803079) (lf 3277149) (lf 4764803079) (lf 4764803079)) (lf 26940786663461) (lf 1745093) (lf 129757943185572)) (node (node (lf 113261375774854) (lf 116558433779736) (lf 113261375774854) (lf 113261375774854)) (lf 16040583343) (lf 1695823) (lf 7449747505)) (node (node (lf 7822230220957885309060) (lf 105565196386356) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 101167016493206) (lf 1540282755446259734) (lf 1720444884026638398)) (node (node (lf 8117414157133615890572) (lf 2031851) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 139101174472877) (lf 9298154428528259072156) (lf 3490077))) (node (node (node (lf 1122313) (lf 3178861) (lf 1122313) (lf 1122313)) (lf 8560118009301034123400) (lf 14430036103) (lf 1044962122311188646)) (node (node (lf 10134659219) (lf 117658213859356) (lf 10134659219) (lf 10134659219)) (lf 4362477585) (lf 13893165199) (lf 1666398938913718322)) (node (node (lf 963853893275631750) (lf 123158187999296) (lf 963853893275631750) (lf 963853893275631750)) (lf 101716973658265) (lf 14832853203) (lf 141304358969569)) (node (lf 106113677861009) (lf 8523341883) (lf 6376054863) (lf 3244331)))) (node (node (node (node (lf 1335443) (lf 3522881) (lf 1335443) (lf 1335443)) (lf 10773096719422698307588) (lf 141300197744829) (lf 1585320401457348688)) (node (node (lf 11342520453) (lf 3506557) (lf 11342520453) (lf 11342520453)) (lf 7315234853) (lf 1695949) (lf 1958123)) (node (node (lf 46730922074117) (lf 14362001443) (lf 46730922074117) (lf 46730922074117)) (lf 1482805) (lf 5704933395) (lf 16980599003)) (node (node (lf 1269787) (lf 17046683715) (lf 1269787) (lf 1269787)) (lf 35738222026805) (lf 68725987057693) (lf 3350935))) (node (node (node (lf 13221568645) (lf 3391829) (lf 13221568645) (lf 13221568645)) (lf 10847144907794593103878) (lf 581699) (lf 1153045214430625952)) (node (node (lf 112710479126669) (lf 117657408552976) (lf 112710479126669) (lf 112710479126669)) (lf 4228243495) (lf 7315496973) (lf 8523735119)) (node (node (lf 117108525703317) (lf 105564391079976) (lf 117108525703317) (lf 117108525703317)) (lf 846776247694688404) (lf 121510330785941) (lf 139105067180253)) (node (node (lf 51131384569877) (lf 139652339056726) (lf 51131384569877) (lf 51131384569877)) (lf 95509714830349899919622172) (lf 123709890928797) (lf 3277077))) (node (node (node (lf 4765048839) (lf 3408225) (lf 4765048839) (lf 4765048839)) (lf 10920688686960707141640) (lf 117111747289221) (lf 1892455)) (node (node (lf 10035389090457605734408) (lf 10201423896) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 35737416622121) (lf 5436465167) (lf 7047094321)) (node (node (lf 1677910023) (lf 117659824472116) (lf 1677910023) (lf 1677910023)) (lf 12416622761) (lf 122060220809414) (lf 141304358887647)) (node (node (lf 4228046863) (lf 17047576702) (lf 4228046863) (lf 4228046863)) (lf 139100905971869) (lf 69825498701915) (lf 3178789))) (node (node (node (lf 13745036271621) (lf 3375473) (lf 13745036271621) (lf 13745036271621)) (lf 10994736881380318609442) (lf 127007486173319) (lf 7047274537)) (node (node (lf 10403111059) (lf 15771861020) (lf 10403111059) (lf 10403111059)) (lf 106114751766697) (lf 1712209) (lf 1859795)) (node (node (lf 1261021641035644936) (lf 16644571200) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 136902151184537) (lf 16846151899) (lf 141304224751809)) (node (lf 864779649611399312) (lf 12953575599) (lf 140202833862875) (lf 3359023))))) (node (node (node (node (node (lf 286725) (lf 3473717) (lf 286725) (lf 286725)) (lf 319523) (lf 1144019871287689390) (lf 140202699579599)) (node (node (lf 84122371432583) (lf 3506545) (lf 84122371432583) (lf 84122371432583)) (lf 1433763) (lf 15638077639) (lf 136904835915945)) (node (node (lf 1220629) (lf 11275624488) (lf 1220629) (lf 1220629)) (lf 797232803100295312) (lf 15101206735) (lf 140754200363192)) (node (node (lf 88520954929301) (lf 14362001475) (lf 88520954929301) (lf 88520954929301)) (lf 4094124059) (lf 53332555817045) (lf 1157564759124213952))) (node (node (node (lf 1409359877) (lf 3342661) (lf 1409359877) (lf 1409359877)) (lf 99517145063557) (lf 141300197728433) (lf 141302345490641)) (node (node (lf 6198790635083801870468) (lf 3441023) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 15906250925) (lf 1794243) (lf 8389500973)) (node (node (lf 46732801122309) (lf 15436374118) (lf 46732801122309) (lf 46732801122309)) (lf 1387137825643986964) (lf 14295916691) (lf 9372081034554964132026)) (node (node (lf 102814874558611) (lf 14227955796) (lf 102814874558611) (lf 102814874558611)) (lf 68723570860061) (lf 105180088500219139439820828) (lf 3358983))) (node (node (node (lf 13221666949) (lf 3359063) (lf 13221666949) (lf 13221666949)) (lf 15503532199) (lf 1728707) (lf 15906660549)) (node (node (lf 918828892453732493) (lf 10200834072) (lf 918828892453732493) (lf 918828892453732493)) (lf 11879702695) (lf 14832738501) (lf 131407143362735)) (node (node (lf 117108525670533) (lf 123156577386536) (lf 117108525670533) (lf 117108525670533)) (lf 12819308695) (lf 990909030104334484) (lf 1153060609606779068)) (node (node (lf 103914654638229) (lf 138553498501216) (lf 103914654638229) (lf 103914654638229)) (lf 103916399665309) (lf 121510330736797) (lf 3473689))) (node (node (node (lf 13355786375) (lf 3539297) (lf 13355786375) (lf 13355786375)) (lf 101716168335525) (lf 56630687883271) (lf 13208364209916567142438)) (node (node (lf 7674638256168252850316) (lf 10469269532) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 35737416605737) (lf 100949364644900102929432590) (lf 1657384043480219696)) (node (node (lf 10268893331) (lf 16644472884) (lf 10268893331) (lf 10268893331)) (lf 16711688377) (lf 1794139) (lf 1153061709118554302)) (node (lf 1288081174635397134) (lf 9298010295745849426076) (lf 69825498701903) (lf 3375401)))) (node (node (node (node (lf 1106053) (lf 3277117) (lf 1106053) (lf 1106053)) (lf 1368227) (lf 1441187619047702576) (lf 1144037465621446862)) (node (node (lf 10268778631) (lf 3252619) (lf 10268778631) (lf 10268778631)) (lf 1417261) (lf 127557309087940) (lf 1908905)) (node (node (lf 29139004465171) (lf 12886237248) (lf 29139004465171) (lf 29139004465171)) (lf 3557187603) (lf 14027432081) (lf 2056315)) (node (node (lf 101715631349909) (lf 15435874371) (lf 101715631349909) (lf 101715631349909)) (lf 12685107355) (lf 51133398294557) (lf 3187075))) (node (node (node (lf 4630618117) (lf 3162443) (lf 4630618117) (lf 4630618117)) (lf 11611185285) (lf 7121298999747529801888) (lf 141302345474209)) (node (node (lf 42333143965709) (lf 83572547584016) (lf 42333143965709) (lf 42333143965709)) (lf 15906349229) (lf 6241787981) (lf 15906480301)) (node (node (lf 99516071190675) (lf 2031651) (lf 99516071190675) (lf 99516071190675)) (lf 103916265447589) (lf 8043744303020015894674) (lf 1711436586065690716)) (node (node (lf 119857237680274) (lf 139652204838996) (lf 119857237680274) (lf 119857237680274)) (lf 35738221912093) (lf 139103322218715) (lf 3178765))) (node (node (node (lf 1006706695) (lf 3490135) (lf 1006706695) (lf 1006706695)) (lf 15503515783) (lf 14295867589) (lf 15637979301)) (node (node (lf 5301985295) (lf 105563317338136) (lf 5301985295) (lf 5301985295)) (lf 12819226791) (lf 14832738445) (lf 1144045712696787118)) (node (node (lf 7822122132367603810436) (lf 16644374568) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 12819161239) (lf 1540282755446358086) (lf 1720444884832075870)) (node (node (lf 8117288054694580748428) (lf 138553901154406) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 106115557138589) (lf 8265136760400524181660) (lf 3326235))) (node (node (node (lf 13355901063) (lf 3424615) (lf 13355901063) (lf 13355901063)) (lf 8560118009301034123428) (lf 15503843527) (lf 131407143297191)) (node (node (lf 1812127763) (lf 105563585773596) (lf 1812127763) (lf 1812127763)) (lf 35737416572945) (lf 14027448463) (lf 811091)) (node (node (lf 14429659287) (lf 13087801408) (lf 14429659287) (lf 14429659287)) (lf 106115288703145) (lf 6376087635) (lf 141304359002361)) (node (lf 106113677893777) (lf 4362592303) (lf 6376087639) (lf 3506473)))) (node (node (node (node (lf 1204359) (lf 3440961) (lf 1204359) (lf 1204359)) (lf 29140078370853) (lf 175926223011888) (lf 1585320401457348688)) (node (node (lf 9731907717) (lf 3391869) (lf 9731907717) (lf 9731907717)) (lf 7315267629) (lf 127557309087880) (lf 876643)) (node (node (lf 29139004497941) (lf 1597603) (lf 29139004497941) (lf 29139004497941)) (lf 12148170899) (lf 1728595) (lf 8523833435)) (node (node (lf 828746454143238280) (lf 2031811) (lf 828746454143238280) (lf 828746454143238280)) (lf 16845856923) (lf 53332555767837) (lf 3293443))) (node (node (node (lf 9463472261) (lf 3342667) (lf 9463472261) (lf 9463472261)) (lf 56628003282983) (lf 9445602264933327044768) (lf 1153045214564941984)) (node (node (lf 86321394720901) (lf 105562780467216) (lf 86321394720901) (lf 86321394720901)) (lf 3288719399) (lf 7315497029) (lf 8523735143)) (node (node (lf 117110136283283) (lf 17046683683) (lf 117110136283283) (lf 117110136283283)) (lf 846777897163571364) (lf 1531270608053633044) (lf 1711436585126035516)) (node (node (lf 51129237069845) (lf 15772336214) (lf 51129237069845) (lf 51129237069845)) (lf 68723570810925) (lf 139103053766813) (lf 3522833))) (node (node (node (lf 1543626759) (lf 3293533) (lf 1543626759) (lf 1543626759)) (lf 22542605918217) (lf 14295801989) (lf 127558517031076)) (node (node (lf 26939175837705) (lf 117657945423896) (lf 26939175837705) (lf 26939175837705)) (lf 16040452239) (lf 5436465223) (lf 7315726417)) (node (node (lf 1237015) (lf 12080144436) (lf 1237015) (lf 1237015)) (lf 104465954029718) (lf 12617996332616565440534) (lf 14093884496544365527102)) (node (node (lf 4228079639) (lf 16912449643) (lf 4228079639) (lf 4228079639)) (lf 139101174472861) (lf 9298167940976408625308) (lf 3522845))) (node (node (node (lf 13745036271623) (lf 3309933) (lf 13745036271623) (lf 13745036271623)) (lf 8560118009301034107016) (lf 15503777927) (lf 1071984270166769830)) (node (node (lf 10403094675) (lf 123155772080156) (lf 10403094675) (lf 10403094675)) (lf 106114751783081) (lf 16040845519) (lf 2056419)) (node (node (lf 1253401) (lf 126456722931776) (lf 1253401) (lf 1253401)) (lf 136901614280857) (lf 16846135515) (lf 141304358969537)) (node (lf 123705863905425) (lf 8523341871) (lf 8523604055) (lf 3260715)))) (node (node (node (node (lf 1597587) (lf 3547567) (lf 1597587) (lf 1597587)) (lf 10773132750418740527108) (lf 141300197744817) (lf 193520556818512)) (node (node (lf 92919001391241) (lf 3539325) (lf 92919001391241) (lf 92919001391241)) (lf 7315365933) (lf 1679555) (lf 1925347)) (node (node (lf 46732801155093) (lf 14362632278) (lf 46732801155093) (lf 46732801155093)) (lf 33538661834789) (lf 6107619411) (lf 16980598971)) (node (node (lf 1946378259) (lf 17047249022) (lf 1946378259) (lf 1946378259)) (lf 35738222026781) (lf 68725718556749) (lf 3416479))) (node (node (node (lf 10000375941) (lf 3424597) (lf 10000375941) (lf 10000375941)) (lf 11745435815) (lf 680003) (lf 1859683)) (node (node (lf 112711552868493) (lf 123154966773776) (lf 112711552868493) (lf 112711552868493)) (lf 4228243471) (lf 14027432133) (lf 8523735087)) (node (node (lf 99516071190661) (lf 11274838056) (lf 99516071190661) (lf 99516071190661)) (lf 846777897163456660) (lf 117112149942421) (lf 141304224653533)) (node (node (lf 51131384569869) (lf 126458870415456) (lf 51131384569869) (lf 51131384569869)) (lf 95509714816837451367415836) (lf 139103322218701) (lf 3293463))) (node (node (node (lf 79187223900077411688054791) (lf 3440993) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 10920940892388331929636) (lf 13758931077) (lf 56631493189671)) (node (node (lf 114910844690577) (lf 15771828248) (lf 114910844690577) (lf 114910844690577)) (lf 26941189333009) (lf 6375989319) (lf 1657385143260479568)) (node (node (lf 5838675991) (lf 123157382692916) (lf 5838675991) (lf 5838675991)) (lf 12416622745) (lf 122060220809366) (lf 141304358887615)) (node (node (lf 6375530511) (lf 16913465468) (lf 6375530511) (lf 6375530511)) (lf 139100905906333) (lf 6510338139) (lf 3227941))) (node (node (node (lf 22541666164741) (lf 3408241) (lf 22541666164741) (lf 22541666164741)) (lf 1433773) (lf 127008023044231) (lf 16712016103)) (node (node (lf 12013723795) (lf 16644276252) (lf 12013723795) (lf 12013723795)) (lf 97318390276241) (lf 6510223439) (lf 1859763)) (node (node (lf 153933305790484) (lf 138551351017536) (lf 153933305790484) (lf 153933305790484)) (lf 136901614182553) (lf 14967070875) (lf 141304224555201)) (node (lf 1008894837687255184) (lf 17114341567) (lf 123710025162959) (lf 3277107))))) (node (node (node (node (node (lf 155655) (lf 3506485) (lf 155655) (lf 155655)) (lf 417827) (lf 1581121) (lf 1008928926708973774)) (node (node (lf 92918464454791) (lf 3539313) (lf 92918464454791) (lf 92918464454791)) (lf 1532079) (lf 15637995657) (lf 15638257833)) (node (node (lf 15944596496403) (lf 12080021539) (lf 15944596496403) (lf 15944596496403)) (lf 864788446912544912) (lf 14027448465) (lf 17181909176)) (node (node (lf 101715094462613) (lf 14362894422) (lf 101715094462613) (lf 101715094462613)) (lf 4228341787) (lf 68725987057755) (lf 1157564758855778496))) (node (node (node (lf 2483101701) (lf 3227975) (lf 2483101701) (lf 2483101701)) (lf 12148088997) (lf 141300197728417) (lf 141302345490593)) (node (node (lf 1155085) (lf 3473791) (lf 1155085) (lf 1155085)) (lf 12684992677) (lf 1053962173398220994) (lf 13429788191944845393964)) (node (node (lf 83418980732527781374738436) (lf 876579) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 11363464594523139899412) (lf 14698602707) (lf 2072701)) (node (node (lf 120407060603027) (lf 15772319828) (lf 120407060603027) (lf 120407060603027)) (lf 35738221977645) (lf 105181121531399715726917660) (lf 3383707))) (node (node (node (lf 13221798021) (lf 3408215) (lf 13221798021) (lf 13221798021)) (lf 11745419399) (lf 1859779) (lf 15906660517)) (node (node (lf 918828892453707908) (lf 10939990040) (lf 918828892453707908) (lf 918828892453707908)) (lf 12819243183) (lf 15906480325) (lf 140203773255855)) (node (node (lf 117110136348821) (lf 126455112319016) (lf 117110136348821) (lf 117110136348821)) (lf 12416508055) (lf 120960574849172) (lf 1139548160517701820)) (node (node (lf 121506840682645) (lf 139653010145376) (lf 121506840682645) (lf 121506840682645)) (lf 139100906021045) (lf 139103053717661) (lf 3490073))) (node (node (node (lf 11208351879) (lf 3228003) (lf 11208351879) (lf 11208351879)) (lf 92919941079177) (lf 12027664488512300269574) (lf 13208364209366475784230)) (node (node (lf 7674638256168252850312) (lf 10940022812) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 26941055115281) (lf 14027448519) (lf 1007715)) (node (node (lf 118207768879251) (lf 138550545711156) (lf 118207768879251) (lf 118207768879251)) (lf 12416524441) (lf 6376104027) (lf 1153061709118423230)) (node (lf 88521223381137) (lf 1564735) (lf 6510338127) (lf 3408169)))) (node (node (node (node (lf 1204357) (lf 3350935) (lf 1204357) (lf 1204357)) (lf 1466531) (lf 175926223028284) (lf 1144036915530088654)) (node (node (lf 11342520455) (lf 3449251) (lf 11342520455) (lf 11342520455)) (lf 3288703013) (lf 114362498449544) (lf 16712016041)) (node (node (lf 46731190509587) (lf 548899) (lf 46731190509587) (lf 46731190509587)) (lf 11289668610479358230546) (lf 123709085556881) (lf 8523849851)) (node (node (lf 6789122479188201341064) (lf 15436636262) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 16845873339) (lf 68725718605853) (lf 3227907))) (node (node (node (lf 2483200005) (lf 3244363) (lf 2483200005) (lf 2483200005)) (lf 12148056197) (lf 9445602264933595545776) (lf 141302345375905)) (node (node (lf 42333143932933) (lf 10939924496) (lf 42333143932933) (lf 42333143932933)) (lf 15906218125) (lf 7315529805) (lf 139104127393965)) (node (node (lf 117108257235091) (lf 2031779) (lf 117108257235091) (lf 117108257235091)) (lf 103916265447573) (lf 1744981) (lf 1711436586065690684)) (node (node (lf 119859250954395) (lf 123159664394326) (lf 119859250954395) (lf 119859250954395)) (lf 68723839311917) (lf 123709890977949) (lf 3293453))) (node (node (node (lf 1543577607) (lf 3539287) (lf 1543577607) (lf 1543577607)) (lf 8486285992611741450374) (lf 1679557) (lf 15906414757)) (node (node (lf 113809185431687) (lf 10201096216) (lf 113809185431687) (lf 113809185431687)) (lf 11745419407) (lf 15906480269) (lf 7449976913)) (node (node (lf 7822230220957885309074) (lf 138549740404776) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 104465954128038) (lf 1540282755446358038) (lf 1720444884832075838)) (node (node (lf 8117414157133615939724) (lf 139653412798566) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 139101174472885) (lf 9298167940976811344028) (lf 3391773))) (node (node (node (lf 13356032135) (lf 3457383) (lf 13356032135) (lf 13356032135)) (lf 8560081976655523119240) (lf 13893165191) (lf 1071984270166999238)) (node (node (lf 5570224147) (lf 10469531676) (lf 5570224147) (lf 5570224147)) (lf 4362477609) (lf 14966972615) (lf 811059)) (node (node (lf 14429642899) (lf 116561118134336) (lf 14429642899) (lf 14429642899)) (lf 106115288703129) (lf 6376087579) (lf 141304359002337)) (node (lf 123705863938193) (lf 69823350956079) (lf 8523604059) (lf 3522857)))) (node (node (node (node (lf 1335431) (lf 3473729) (lf 1335431) (lf 1335431)) (lf 29139809902597) (lf 106115691421873) (lf 1585320401457348688)) (node (node (lf 92919001325701) (lf 3416479) (lf 92919001325701) (lf 92919001325701)) (lf 4094009381) (lf 127557309071496) (lf 1007723)) (node (node (lf 46731190542357) (lf 14227767331) (lf 46731190542357) (lf 46731190542357)) (lf 1532083) (lf 5839167571) (lf 8523833403)) (node (node (lf 828750302635278472) (lf 16912449603) (lf 828750302635278472) (lf 828750302635278472)) (lf 9224227824150620029082) (lf 68725987057741) (lf 3318163))) (node (node (node (lf 10000343173) (lf 3359055) (lf 10000343173) (lf 10000343173)) (lf 56627600613383) (lf 9445602263833815416992) (lf 9445746397716005126304)) (node (node (lf 112709673787525) (lf 13087408144) (lf 112709673787525) (lf 112709673787525)) (lf 4228259887) (lf 5167947789) (lf 7449927759)) (node (node (lf 86321931657349) (lf 17046986878) (lf 86321931657349) (lf 86321931657349)) (lf 846777897163571348) (lf 12544200348022960848916) (lf 141304224768237)) (node (node (lf 33537050976269) (lf 16644751446) (lf 33537050976269) (lf 33537050976269)) (lf 68723570810909) (lf 123709890928845) (lf 3522835))) (node (node (node (lf 2617434119) (lf 3318163) (lf 2617434119) (lf 2617434119)) (lf 26940786647049) (lf 1613957) (lf 129757540286628)) (node (node (lf 10035244958226898321416) (lf 123155503644696) (lf 10035244958226898321416) (lf 10035244958226898321416)) (lf 8781505959783715618958) (lf 6376005711) (lf 7315726385)) (node (node (lf 1677910035) (lf 13087703092) (lf 1677910035) (lf 1677910035)) (lf 104465551376534) (lf 122609976631495) (lf 141304358985967)) (node (node (lf 6375563287) (lf 16913358972) (lf 6375563287) (lf 6375563287)) (lf 103915996946589) (lf 1826911) (lf 3359007))) (node (node (node (lf 22541129293831) (lf 3342701) (lf 22541129293831) (lf 22541129293831)) (lf 385069) (lf 127008023109831) (lf 1071983720075411622)) (node (node (lf 12013707411) (lf 126454307012636) (lf 12013707411) (lf 12013707411)) (lf 97318524493969) (lf 14966972559) (lf 2056403)) (node (node (lf 13745439023113) (lf 12885778496) (lf 13745439023113) (lf 13745439023113)) (lf 106115288604825) (lf 14832853147) (lf 141304358772929)) (node (lf 123708011454617) (lf 12953575611) (lf 8523604047) (lf 3309867)))) (node (node (node (node (lf 873787397950718084) (lf 3178821) (lf 873787397950718084) (lf 873787397950718084)) (lf 99517413531813) (lf 141300197744801) (lf 193520556802128)) (node (node (lf 10268844169) (lf 3359103) (lf 10268844169) (lf 10268844169)) (lf 11879686309) (lf 1794253) (lf 2056427)) (node (node (lf 29139004465157) (lf 15033172003) (lf 29139004465157) (lf 29139004465157)) (lf 33538661720085) (lf 5839151123) (lf 17114816731)) (node (node (lf 3959660571) (lf 117661971955796) (lf 3959660571) (lf 3959660571)) (lf 68723839311931) (lf 51132995575837) (lf 3449251))) (node (node (node (lf 11074117765) (lf 3473749) (lf 11074117765) (lf 11074117765)) (lf 96218610196615) (lf 811075) (lf 13060772241828601151522)) (node (node (lf 112710479093893) (lf 16644177936) (lf 112710479093893) (lf 112710479093893)) (lf 7449600047) (lf 14832771277) (lf 69826438291535)) (node (node (lf 117108257235077) (lf 13087604776) (lf 117108257235077) (lf 117108257235077)) (lf 12416606375) (lf 120960574963908) (lf 139104127525053)) (node (node (lf 10478164998020038606868) (lf 15033262176) (lf 10478164998020038606868) (lf 10478164998020038606868)) (lf 106115557187765) (lf 123709890863261) (lf 3375385))) (node (node (node (lf 9597689991) (lf 3473761) (lf 9597689991) (lf 9597689991)) (lf 10920940888539839889416) (lf 14295801989) (lf 13208364209916567371846)) (node (node (lf 6493974569610265067656) (lf 16644243480) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 3288719401) (lf 7449731143) (lf 1657385143260479536)) (node (node (lf 47830433718279) (lf 126455917625396) (lf 47830433718279) (lf 47830433718279)) (lf 16711622837) (lf 118211594469526) (lf 141304358756543)) (node (node (lf 6375858199) (lf 17047683198) (lf 6375858199) (lf 6375858199)) (lf 7084401006900703232156) (lf 53332690001999) (lf 3309861))) (node (node (node (lf 22541666230281) (lf 3441009) (lf 22541666230281) (lf 22541666230281)) (lf 1417379) (lf 8486466157489704943750) (lf 1908967)) (node (node (lf 14161207443) (lf 138548935098396) (lf 14161207443) (lf 14161207443)) (lf 106114751766673) (lf 5436465169) (lf 1728691)) (node (node (lf 1261021641035644936) (lf 139650862661696) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 9150449853405299277976) (lf 14698569883) (lf 141303956119745)) (node (lf 1008911880453062800) (lf 140200686117039) (lf 140202833862871) (lf 3375413))))) (node (node (node (node (node (lf 286727) (lf 3522869) (lf 286727) (lf 286727)) (lf 811043) (lf 35738356260913) (lf 1144037465621479638)) (node (node (lf 9731907719) (lf 3359091) (lf 9731907719) (lf 9731907719)) (lf 1532067) (lf 15637979273) (lf 2040041)) (node (node (lf 29138736029715) (lf 12080930868) (lf 29138736029715) (lf 29138736029715)) (lf 1466419) (lf 123709085573265) (lf 16712007864)) (node (node (lf 101715631349911) (lf 15033172035) (lf 101715631349911) (lf 101715631349911)) (lf 94905178124558541550665754) (lf 53332555816989) (lf 1157563659344150720))) (node (node (node (lf 4630585349) (lf 3293511) (lf 4630585349) (lf 4630585349)) (lf 11342749829) (lf 141300197695665) (lf 141302345474257)) (node (node (lf 15944059559941) (lf 3506559) (lf 15944059559941) (lf 15944059559941)) (lf 11611185293) (lf 1679437) (lf 16980484301)) (node (node (lf 83418980840616371454885892) (lf 1335403) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 1387141674136010772) (lf 14430134419) (lf 68727732019261)) (node (node (lf 120409073885339) (lf 16644735060) (lf 120409073885339) (lf 120409073885339)) (lf 35738221977629) (lf 105181121517887267174711324) (lf 3178761))) (node (node (node (lf 7231862348606289805445) (lf 3424599) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 15503581351) (lf 1613893) (lf 15906709701)) (node (node (lf 3154255887) (lf 92369177608216) (lf 3154255887) (lf 3154255887)) (lf 11879702671) (lf 13758931085) (lf 1144045712696983758)) (node (node (lf 117110136283269) (lf 11275165736) (lf 117110136283269) (lf 117110136283269)) (lf 12819259543) (lf 1761367) (lf 1153060608667254972)) (node (node (lf 121506572181645) (lf 15435915366) (lf 121506572181645) (lf 121506572181645)) (lf 139100906021021) (lf 139103053652125) (lf 3522841))) (node (node (node (lf 13355835527) (lf 3359079) (lf 13355835527) (lf 13355835527)) (lf 101716168319113) (lf 12027736546106338197510) (lf 128108608413863)) (node (node (lf 7674638256168252833928) (lf 92369446043676) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 3288703017) (lf 14966989007) (lf 1007699)) (node (node (lf 10268893319) (lf 139650057355316) (lf 10268893319) (lf 10268893319)) (lf 16711622825) (lf 6241869907) (lf 1153061708313116862)) (node (lf 106113677893785) (lf 4362592315) (lf 8523620447) (lf 3424553)))) (node (node (node (node (lf 1335429) (lf 3375425) (lf 1335429) (lf 1335429)) (lf 1859747) (lf 1441187619047702576) (lf 1843297)) (node (node (lf 84122371432581) (lf 3187075) (lf 84122371432581) (lf 84122371432581)) (lf 4094042157) (lf 1044949476048404616) (lf 893035)) (node (node (lf 46732801122323) (lf 1597475) (lf 46732801122323) (lf 46732801122323)) (lf 1482931) (lf 15101206673) (lf 8389615707)) (node (node (lf 720660063086346376) (lf 1597547) (lf 720660063086346376) (lf 720660063086346376)) (lf 16845889723) (lf 53332555767885) (lf 3252619))) (node (node (node (lf 4630683653) (lf 3260747) (lf 4630683653) (lf 4630683653)) (lf 6641602578041397330052) (lf 9445602264933595545760) (lf 1153045214564942032)) (node (node (lf 9887797121270329483268) (lf 92368640737296) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 8707709976289488437388) (lf 5436448781) (lf 1135037413930401964)) (node (node (lf 99516339626131) (lf 16912449571) (lf 99516339626131) (lf 99516339626131)) (lf 101716973625493) (lf 1531274456545771588) (lf 1711436586065559612)) (node (node (lf 119859250946194) (lf 126458199326806) (lf 119859250946194) (lf 119859250946194)) (lf 68723839311901) (lf 139103053766869) (lf 3326221))) (node (node (node (lf 2617319431) (lf 3178845) (lf 2617319431) (lf 2617319431)) (lf 1384489) (lf 13758931077) (lf 129757943185604)) (node (node (lf 113811198713999) (lf 13087473688) (lf 113811198713999) (lf 113811198713999)) (lf 16040452263) (lf 8707854109071898083468) (lf 7449944145)) (node (node (lf 7822230220957683957892) (lf 139649252048936) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 104465954128022) (lf 1540278906820018198) (lf 1720444884831944766)) (node (node (lf 8117414155484147122316) (lf 2031723) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 106115557073053) (lf 9298167940976811278492) (lf 3440925))) (node (node (node (lf 7305658333200028598407) (lf 3506535) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 8560118005452542083208) (lf 15503909063) (lf 1071984270166999206)) (node (node (lf 82814444134824463330082835) (lf 116558702215196) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 3288670225) (lf 16040714439) (lf 679987)) (node (node (lf 14429642887) (lf 117660629778496) (lf 14429642887) (lf 14429642887)) (lf 136902151184565) (lf 14967087323) (lf 141304359002305)) (node (lf 123708011454621) (lf 8523358271) (lf 69825364418639) (lf 3162411)))) (node (node (node (node (lf 1597575) (lf 3506497) (lf 1597575) (lf 1597575)) (lf 29140078338053) (lf 106115691421857) (lf 193520556818524)) (node (node (lf 10268778629) (lf 3441021) (lf 10268778629) (lf 10268778629)) (lf 3020201997) (lf 12175328519692063703106) (lf 1941739)) (node (node (lf 29138736029701) (lf 14228414548) (lf 29138736029701) (lf 29138736029701)) (lf 1466515) (lf 6107603027) (lf 17114833147)) (node (node (lf 828750302635262088) (lf 16913031292) (lf 828750302635262088) (lf 828750302635262088)) (lf 1548349) (lf 53332555702301) (lf 3326211))) (node (node (node (lf 11074084997) (lf 3375445) (lf 11074084997) (lf 11074084997)) (lf 10846892702916925472774) (lf 565315) (lf 1153045214564843680)) (node (node (lf 95118293082253) (lf 116557896908816) (lf 95118293082253) (lf 95118293082253)) (lf 7449485359) (lf 7315628109) (lf 7449927727)) (node (node (lf 99516339658901) (lf 98967321215016) (lf 99516339658901) (lf 99516339658901)) (lf 828761849185206420) (lf 1531274456545656852) (lf 141304224768221)) (node (node (lf 51129237020685) (lf 138552827412566) (lf 51129237020685) (lf 51129237020685)) (lf 68723570745373) (lf 139103322218709) (lf 3178773))) (node (node (node (lf 4764917767) (lf 3375457) (lf 4764917767) (lf 4764917767)) (lf 57727112224777) (lf 14295867589) (lf 129757942939812)) (node (node (lf 10035389090457605750792) (lf 126454038577176) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 1450033) (lf 7449747535) (lf 7315529777)) (node (node (lf 47830433718291) (lf 116560312827956) (lf 47830433718291) (lf 47830433718291)) (lf 12953526453) (lf 118211661586583) (lf 141304358985951)) (node (node (lf 6375858203) (lf 17046683755) (lf 6375858203) (lf 6375858203)) (lf 139100905971885) (lf 53332690034775) (lf 3522847))) (node (node (node (lf 22541666164743) (lf 3285391) (lf 22541666164743) (lf 22541666164743)) (lf 876603) (lf 118211393151111) (lf 1908841)) (node (node (lf 14161191059) (lf 10469859356) (lf 14161191059) (lf 14161191059)) (lf 106114751783057) (lf 16040714383) (lf 2056371)) (node (node (lf 1261021641035644936) (lf 15772155968) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 136902151184553) (lf 14967070931) (lf 141304224751841)) (node (lf 123708011454609) (lf 140200686117051) (lf 123710025195735) (lf 3326251)))) (node (node (node (node (lf 1089541) (lf 3227973) (lf 1089541) (lf 1089541)) (lf 95119098552453) (lf 106115557171361) (lf 141302345490653)) (node (node (lf 11342585993) (lf 3383707) (lf 11342585993) (lf 11342585993)) (lf 12685025453) (lf 1695939) (lf 1941613)) (node (node (lf 46731190509573) (lf 15033720928) (lf 46731190509573) (lf 46731190509573)) (lf 1387141674136125476) (lf 14430150867) (lf 17114816699)) (node (node (lf 6107144219) (lf 123159530176596) (lf 6107144219) (lf 6107144219)) (lf 33539064504349) (lf 68725718556701) (lf 3514795))) (node (node (node (lf 13221601413) (lf 3490133) (lf 13221601413) (lf 13221601413)) (lf 127005338443943) (lf 1614019) (lf 1892579)) (node (node (lf 112711552966797) (lf 138548129792016) (lf 112711552966797) (lf 112711552966797)) (lf 7449468943) (lf 15906513101) (lf 140203773452495)) (node (node (lf 117110136316053) (lf 116559507521576) (lf 117110136316053) (lf 117110136316053)) (lf 12416606359) (lf 120960574963860) (lf 1153060609606910172)) (node (node (lf 10478164998020038557708) (lf 15772418144) (lf 10478164998020038557708) (lf 10478164998020038557708)) (lf 106115557187741) (lf 139103322218653) (lf 3408153))) (node (node (node (lf 10134560903) (lf 3490145) (lf 10134560903) (lf 10134560903)) (lf 10920940892388331929608) (lf 1630279) (lf 13208364209916567371814)) (node (node (lf 7674566190327676371080) (lf 138548666662936) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 35737416622097) (lf 7449862223) (lf 1657385143260282928)) (node (node (lf 5838659591) (lf 12080472116) (lf 5838659591) (lf 5838659591)) (lf 12953526441) (lf 122060220711062) (lf 140204578824383)) (node (node (lf 1288081174635429910) (lf 139654889193596) (lf 1288081174635429910) (lf 1288081174635429910)) (lf 9298023808194401697964) (lf 69825498701911) (lf 3227943))) (node (node (node (lf 9739988966106397196292) (lf 3457393) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 1532077) (lf 14027382981) (lf 15638257833)) (node (node (lf 14161240211) (lf 139648446742556) (lf 14161240211) (lf 14161240211)) (lf 106114751733905) (lf 6510223437) (lf 137454121795762)) (node (node (lf 153933305790472) (lf 14227767363) (lf 153933305790472) (lf 153933305790472)) (lf 1531963) (lf 9224371956933029675162) (lf 1157564759124410592)) (node (lf 1335331) (lf 17114325179) (lf 140202833862863) (lf 3391797))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x278623085dd0a95 0xe9c3a285c511f5 0x223442d49e3872e 0x185c4f3c7c113cb) (w 0x27a608d859102f6 0x1d3a4f5c30f069d 0x14542a649ed8e1a 0x1cac373852e93df)) (q (w 0xfdc1fe828893e3 0x27ce373874e87ef 0x15424fac7750c71 0x27de3de87a51086) (w 0x27ee2f089f982fe 0x1542060c4c70181 0x46c19049fd8bc2 0xf2c1b6833493ff))) (q (q (w 0x280e30185589403 0x224a502c89f1085 0x282642c8a07912a 0x22505c6170e56) (w 0x19ba506c07700f6 0x1acc3a64a0f8df6 0x284e11283389423 0x6ba50ac6f50ec1)) (q (w 0x285e0e581d10716 0x153450cca050f79 0x2876377854c9437 0x14fc02181310039) (w 0x1bd429f4a1f8a7a 0x1cfa511c73f1443 0x14542984a258e2e 0x28a644f889c944f)))) (q (q (q (w 0x1cbc3a78a2b9122 0x28be38685f3145b 0x28c619c82670669 0x28ce2fd84690abd) (w 0x51c51ac4530a81 0x1cac503887a946f 0x44c1904a398db6 0x1bbc51ec3a71477)) (q (w 0x27f60ad89fc947f 0x29064bc837b1271 0x25c2521c76b1449 0x25ea522c7790eee) (w 0x291e52289c30efa 0x1d0a3e6c8950f99 0x20da524c7170ede 0x2042525c843113e))) (q (q (w 0xde45204a4d912a 0x1dcc3b5897a949f 0x277c3bc897c94a3 0xdd44a54a5394a2) (w 0x1d0a520ca41149e 0x227c42b4a4f8e2e 0x186c52bc89d14ab 0x152c525853294b3)) (q (w 0x1e9444386f094b7 0x29763ba8632910f 0x297e1b883731295 0x2002530c76b0e01) (w 0x11c40374a63911a 0x27743b7897894cb 0x2122533ca5313b6 0x1c22534c86d1102))))) (q (q (q (q (w 0x225441c47098d1a 0x2372536c85914d7 0x1a2c3274a6f8d0e 0x295652a884294e3) (w 0x217a539c46f0ce1 0x29de40b8a7590c2 0x29343ff4a798c36 0x29f653a861894f7)) (q (w 0x237253fc46f0ab9 0x290446388cb06ee 0x2a0e446883a9503 0x1b9c3a547cf8f9e) (w 0x2a1e44c872e950b 0x258a544c44b0a79 0x297e52f893706f6 0x157a545c7170e81))) (q (q (w 0x2a3e2fe8a8d88e2 0x293a548c89f101d 0xbe41444a938eda 0x2a5e2258544952b) (w 0x2a6649f813f126d 0x219c54dc89f10f1 0x2a7e3468706953b 0x2a864b1813f134d)) (q (w 0x1f423cac7950f75 0x215441847bb8f3e 0x2a8e13c84970fea 0xcd2552c24106a1) (w 0x2aa60998aa78626 0x1fda555c4710039 0x152a3fbc2790f32 0x9041a94aad93e6)))) (q (q (q (w 0x2ac618b834e955f 0xa22559c3d90e85 0x171429f4ab58e36 0x16c42e184a4956f) (w 0x186c53b84109573 0x124a0ecc1db03b2 0xa220edc4910976 0x22543ff4abb853a)) (q (w 0x24b44c9801c957b 0x2afe43088049327 0x14cc1918ac1907e 0x2b16536861c9587) (w 0xd4a563c3d90669 0xffc1444ac98476 0x2b36548889c9597 0x29ec2094acf8822))) (q (q (w 0x2b4e562853695a3 0x1c0a56ac861107d 0x11045554ad78ed6 0x2b6637e855c9557) (w 0x9ba312c6250e85 0x219a56dc2090416 0x1c4c3a74add913e 0x2b8637e835095bf)) (q (w 0x1292571c7190afd 0x1bbc2994ae58b66 0x1fd63fa827895cf 0x2272574c5b71525) (w 0x6942bf489d9536 0x219c32e4a9b8a52 0x2b3450848678f4a 0x2bb62cc81be95d7)))))) (q (q (q (q (q (w 0x2bbe105820d06a1 0x72563c30f158d 0x2bc64cd816702c6 0x2bce0f383d30869) (w 0xc84531ca63112d 0x44c2cc83b50e5e 0x287e55c8a1e95eb 0xc9c55cca630e5d)) (q (w 0x2be62cc872e95ef 0x151429084c90949 0xaa411780410a82 0x1144327865304c6) (w 0x98e38389b30416 0x151257dc70706ba 0x742e1844b0286 0x287c2908523094a))) (q (q (w 0x2a5e2e18a96943f 0xc8257ec4510a81 0x2740c74aff94f6 0x2c0e05980dc9603) (w 0x2c1627c80710929 0x193a583c09d0329 0xd744644b09897e 0x1cdc37f4b0b86d2)) (q (w 0x25b43b989aa961b 0x2c465268892961f 0x2c4e3ff88950fc9 0x104a58ac135032d) (w 0x2c5e178810315fe 0x84458cc4510ca5 0x2c7629084a49637 0x2c7e2a280411631)))) (q (q (q (w 0x237a590c44b0b82 0x16042e083271572 0x2c8e2a0853d0206 0x12f44558b170a89) (w 0x2c5e22584950a16 0x2c5c592c0371631 0x1da44704b17874e 0x210c2a585d50bbe)) (q (w 0x1ba439788910f4a 0x2c8446f8599162e 0xd8c1a088cb074e 0x1c1a590c7071192) (w 0x1bd45904b2786ba 0x2c5c37486ef1646 0xd8c46583a70896 0x2c5e46487071636))) (q (q (w 0x148c37f870b1645 0xe9c58d8b17003a 0x112c1b1833d1196 0x1b4105845f0882) (w 0xc8258bc8c90e0e 0x20042a58b1b8dde 0x225c3d2879d1086 0x40c2ef872f1122)) (q (w 0x14fc47083b50b32 0x1c642b9871d11be 0x1bfa590c5210e16 0x14845908b23867a) (w 0x2c9c4648b17094a 0x234c3838a1f1182 0x117c220846f08d6 0x19ac333806d0416))))) (q (q (q (q (w 0x104a58bc8db0cd2 0x1ffc1934b2185da 0x152a594c79b0422 0x22344234b2b8bc2) (w 0x152c597c8a3165b 0x2cce1f784109663 0x232a59ac7170ec1 0x222c3c64b3786c6)) (q (w 0x2cee00487f11673 0x193c32982a90d5d 0xa8c1548272967b 0xf5c1444b3f8d5e) (w 0x2d0644687e687af 0xf141eb487d90fa 0x2ce659c882c87af 0x1cba5a1c4970012))) (q (q (w 0x1cba5a2c79b1126 0x2d2630e8b479412 0x125a5a5c45d1679 0xc3c19b4b399672) (w 0x2d3e2ef854a969b 0x14ba5a8c69f0c9d 0x179c30d4b5394da 0x2d5e353864e96ab)) (q (w 0xa225acc2290665 0x2b921e3c3c707b6 0xb340684ae58b8e 0x2d6e52b874e859b) (w 0x2d761f785e70c36 0x4023cbc7990f2d 0x1c7437f47998626 0x2d86097801c96bf)))) (q (q (q (w 0x230418783350282 0xea41d788c91616 0xc5437f4b63872e 0x2d9e53e88a696cb) (w 0x184c39586cd0e95 0x1e7442b88911146 0x152c42188470f4a 0x237c2ef870d0b22)) (q (w 0x14543b9877911c2 0x2dae430884a96d3 0x111c5a88b630e65 0x110441b88910a5e) (w 0x12525a8c5910a2a 0x210c2a54b6d8126 0x232c28a8b510f4a 0x11225a8c45f16d2))) (q (q (w 0x20ac5b7c78b103a 0x17845a84b71892e 0x199c036820b11be 0x234423788d30cd2) (w 0x4bc5534b51962e 0x2dce4078b32954f 0x152c5bac8430f4a 0xbb428a876b11c2)) (q (w 0x2de618a828896ef 0x177c1218b77118d 0x232c5a8876b11c2 0x234423788d316d2) (w 0x185a58bc45f162e 0x2d4642187a510ae 0x164428a8b698a96 0x2dee108865296ef))))))) (q (q (q (q (q (q (w 0x14c25bec7190dfd 0xa225bfc5930242 0x1c6438d84a50d5a 0x2b941e387470e86) (w 0x2e06333870095cb 0x111c3294b17962e 0x2e16386872e9707 0x2e1e32982110645)) (q (w 0x10325c4ca090c39 0x185a5c5c61714ee 0x225c3954b8d94da 0x2e3e298883b0f3a) (w 0x2e461908a7b0819 0x27f25a3cb470c2d 0x1c7c1444b9396a2 0x2e5e588872c972b))) (q (q (w 0x27f25ccc3a90826 0x27ea5cdc7a51086 0x1e843e349fb82b6 0x2e76280861a8f8f) (w 0x225a5cfc11511d1 0x1b9c2984a839506 0x225c41f8ba18e5e 0x2004402879d0f3e)) (q (w 0x1e3c3c680089003 0x1e7441d8530907f 0x1cbc19088970dde 0xd8c381483b9002) (w 0x2e8e3df8180912f 0x2d3a5d2c2110cad 0x14542988ba79496 0x2eae264864e9753)))) (q (q (q (w 0x2eb616582c30859 0x2ebe19186ef0a61 0x1c0a5d8c7ff1072 0xd744b34bb386ba) (w 0x2ede2f38616976b 0x20ea5dcc07d02fd 0x1caa5ddc11b0752 0x2de41a74bbd8966)) (q (w 0xcca5dfc20b048e 0x27943f34bc1861e 0x1fb63d087ec8fcf 0x201a4f2c23f0511) (w 0x2cec13c47a18f42 0x2cee1b18782900f 0x2d325e1c2291781 0x46c5d84bc586ba))) (q (q (w 0x14dc1088b82978f 0x2e0e08d8839178e 0x1ba45e3c8010641 0x2eec1d4811b1793) (w 0x2f2e49c89371777 0x1da23f8c7f104f1 0x20b424b4bcd87ca 0x2f461de8288979f)) (q (w 0x2f4e1ea83c30511 0x1cca5eac97711d6 0x1b9c3974bd79622 0x20e4449852f17b3) (w 0x220443f4bdb8f36 0x1b8c5eec85d10ff 0x17543b44bdf8c3a 0x1ffc44a87be97c3))))) (q (q (q (q (w 0xc8a5f2c18117c7 0x2f9e3ff883915ce 0xcd25f4c0410669 0x46c1914beb854a) (w 0x2e7e08d8b9e97db 0x1d125f7c35d1781 0xd744f54bf18d52 0x2fd6354865097e7)) (q (w 0x104c40888951705 0x14ca5fbc593074e 0x2fee3298bf9888e 0x1efa5fec6e90e9d) (w 0x1e240044bff94d6 0x164c298478b8f16 0x1045b04c0191fa 0xd745e98bef066a))) (q (q (w 0x199c5934b61861e 0x1fa644087e89807 0x60412c8c058f86 0x20b43c7878d141a) (w 0x11ac25284a7092e 0x277c3b4871d05da 0x55c2ea85dd0bae 0x11042a7854b169e)) (q (w 0x274c335823108be 0x301e4ca892f13aa 0x243c4cb6f0f11 0x1ec0ab858f16df) (w 0x55c5b74c0980ee 0x604604817a9817 0x1e6c3de8bb117ce 0x301c42188450f4a)))) (q (q (q (w 0xd8c1a0894d12f6 0x14544ca892f0486 0x28642a74bb18236 0x14cc5cd883697cf) (w 0x199c22f8653088e 0x84408d85150cd2 0x26dc60189651762 0x302a5d8cb1708de)) (q (w 0x5ec299807700f6 0x14543de88370302 0x27f2603c58f0236 0x2ec43834c0988be) (w 0x164c30b4bb18cce 0x2dde2ef8b769817 0x2e4a606c1530aa1 0x1a745ca4b938bc2))) (q (q (w 0x185c3858be0972b 0x1e7c449885f0e5e 0x104c40888170f36 0x14c45ff817a8f3f) (w 0x303e5ff853097c3 0x3046100820517d9 0x304e2c8845f1725 0x199c60ac3630e0d)) (q (w 0x16445dd896f182f 0x306658b846f1826 0x304c60c8c0312b1 0x2ec658b846f1762) (w 0x2d86105824716c1 0x1e3c3c68a0d13f5 0x1d2c35c8497105a 0x2dec5f686e90616)))))) (q (q (q (q (q (w 0x254408d8533088e 0x163c2c188eb16c2 0x199c03684410b26 0x25d44b489090cd2) (w 0x20dc3fe85df12ee 0x1e7445188430f4a 0x117c28a8b4f108e 0x215c30b82431272)) (q (w 0x177c5a788430f4a 0x117c4b78a530a2a 0x1de458b846f0e4a 0x77430b48479762) (w 0x204442c817b0822 0xbb45c1879b0f7e 0x19a433382431282 0x46c22f8ba90236))) (q (q (w 0x2d845c989b896c3 0x301a5b0c76b08be 0x2664121894f1736 0x117c5b0876b1266) (w 0x1ff46088b6e96f7 0x10dc0bd815702ba 0x1ef40c080270b1e 0x145408d88370a66)) (q (w 0x2dec5a788430f4a 0x2dee5b0845f0a2a 0x1f025b9c2ed16e5 0x2ea64098b83911a) (w 0x304e2088c0782f6 0x5ea60cc3ef02aa 0x216c3ce87c103b2 0x1ae427d84e30c36)))) (q (q (q (w 0x1e3c41684970bc6 0x20d460c8a0d0f1a 0x26c408d8b730f4a 0x117c17689831232) (w 0x138e18a839483b3 0x1f043ce88131665 0x250417681d90302 0x160c5bd89b90486)) (q (w 0x1dac08d8b610b1e 0x1e945b9893683b3 0x14545a788430486 0x1e3622f895912ce) (w 0x2d3a3c7c10302f5 0x1e323cec5df16a2 0x2c5c42381d91806 0x7665d8846f0ed6))) (q (q (w 0x2d3a3e0c7170ec5 0x2fdc478482d8a2a 0x26cc4a08ae505da 0x20e65268838906b) (w 0xe9c5bf88478826 0x2b9417688ff10b7 0x145441689d9129e 0x117c220878d106a)) (q (w 0x1f0433486670416 0x90c123835d0682 0x76423587030cd6 0x2c5c23786671762) (w 0x2dfc47f478d9086 0x27644b3851515ca 0xd741a087c11372 0x20d6381820b048e))))) (q (q (q (q (w 0x1cfc28a85810f39 0x293634b869d1366 0x1e225b0c6e90e95 0x1ec50685330b1e) (w 0x239c28a879d02ae 0x2e7c47888e311da 0x256451f8b7e8f13 0x1e242c986170bbe)) (q (w 0x2b945cf817b0302 0x90c123835d149a 0x82c22f8441106a 0x76423587030cd6) (w 0x2c5c23786671762 0x215c41b87fd0f7a 0x25ba3c4c78d0f4a 0xd043e0478d86c6))) (q (q (w 0x20d6381889712fa 0x2b944a88b7f11d5 0x82c4bb824706ba 0x29360ad817a91c7) (w 0x1e9441b836311c5 0x1e3428a882d1086 0x19ac41a87030882 0x11ac3c4845f0cce)) (q (w 0x7662378bb103b2 0x30223c4ca911085 0xbb4237899d16ea 0x1dac4d58243127e) (w 0x7645c0877912da 0x11ac57d4835962e 0x238e33486670882 0x1c6439b8a890949)))) (q (q (q (w 0x2c1430d47378dfe 0x17042a281030302 0x1cda548c8570f7a 0x1a5c3274ae5963a) (w 0x2a462288a9115ca 0x144c37f869d0e6d 0x2a443d28843169e 0xcf4237846b11c6)) (q (w 0x199c22f84410e0e 0x2e0441a85e70cd2 0xfbc20648e3962e 0x2bee2f089b89523) (w 0x17042258b1f0039 0xcf439b8ae50a46 0x238c4ec846b0e0e 0x199c036820b0882))) (q (q (w 0x20d45c0876b0cd2 0x20d622e86528e6f 0x2e4a471cba902fd 0x11bc4ce4ae58b32) (w 0x1e6c449872a960b 0x12942948b5e963b 0x11044d5846b089a 0x2dce0ec89a50cd2)) (q (w 0x2dcc3a48c150f05 0x1944022801d062e 0x183c220869f0c9e 0x1cdc5c0806d0416) (w 0x25b25b9c6670cd2 0x26a439683a9182e 0x76460189570e6e 0x27f458b4b7396e6)))))))) (q (q (q (q (q (q (q (w 0xbb45cc4b7b88be 0x1e944218b7a9727 0x203a3d2cb731122 0xea417684131736) (w 0x1e943868b0f16e7 0x26a45c08243127e 0x300c4ab845f0e6e 0x6023d2cb1703b2)) (q (w 0x1e945824b7b822e 0x110450f41d983b2 0x186a3d2c06d0416 0x1ba43974a1f8bc2) (w 0x1ffc4498b058642 0xf945c847ff8f36 0x1c7437f8769060e 0x20442064ba98a42))) (q (q (w 0x1f1455f83209763 0x154452a861a957f 0x2bd4377879c97ef 0x23aa57ac70d0b32) (w 0x25bc23587a515ca 0x25dc0ec8b1708be 0x25ea572c46f182e 0x1cdc3338ae5182a)) (q (w 0x305e22e854495cb 0x104c4088b291631 0x23f41d3811305da 0x19a4333846b0f4a) (w 0x275458b8ae503b2 0x275639b8243129a 0x224c038879b1745 0x12f4081872f092a)))) (q (q (q (w 0x112c29e85410b02 0x186a3cdc70b0dea 0x114429e489390b2 0x1e6c25285731653) (w 0x1bd434e83a90882 0x2c5c0ec866708d6 0x253a3cdcae513aa 0x1bfa60cc9410bbe)) (q (w 0x14f260dc523062e 0x1c74252844b1756 0x177c4b387690dea 0x2c825d5c9610baa) (w 0x185c42f8861102e 0x16641d78bab183b 0x24dc4a887a511d2 0x19a4220895912c2))) (q (q (w 0x11bc2358c030cd6 0x1c1c1a0836306ce 0x2c124b0c1d90cce 0x28325d5c899100a) (w 0x275c49989991672 0x112c2528ba91832 0x13e42ea85dd092a 0x1c40ab856d095e)) (q (w 0x6f40df861d0c2e 0x1f4442f818102f6 0x2bd45d588610f8a 0x117c089859904c6) (w 0x300c33586690882 0xea458b836708de 0x199c383846b15ca 0x1e7a131c96103b2))))) (q (q (q (q (w 0x1e7447f879f85da 0x1f442c08b1e8fa3 0x1bfc00e851308a6 0x1e6c47388f11836) (w 0x117c10587a504c6 0x11bc33586690882 0xea41a0833d06ce 0x1c1c036846b15ca)) (q (w 0x98e4b081d90cce 0x1e6e3ce879f13b1 0x16642a2814311f1 0x144c229879b0b02) (w 0x252460d86ff003a 0xea4131869d1366 0x117c105896115ca 0x1b433586690882))) (q (q (w 0xd0419e836708de 0x7660ec86670e0e 0x300c0ec89d512c9 0xda438341d98e6e) (w 0x1cde53b861c84c7 0x6323cdc08f01bd 0x98c0ec479f82a6 0x227c3f141d98cce)) (q (w 0x164c5628b7e8fa3 0x4845e348f98a2a 0x147c2ad4949876a 0x27562c0872a92c3) (w 0xe461c983910dfd 0xe4e35183b30e59 0x1e6a506c66704c5 0xe2c1ef479b8166)))) (q (q (q (w 0x1c7c1ff8768958b 0x2b9605081968e3f 0x205c2094af586f6 0x217e30e885f10c2) (w 0x23aa58bc2eb0825 0xdcc3834b39876a 0x2f1e1e48bd09753 0xcda5e8c2a507c1)) (q (w 0x227436e4c1f845a 0x8ba611c74b1843 0x193c32980370d56 0x3096284844d092a) (w 0x46c28a88470a65 0x2cf422384511356 0xbb423789b9184a 0x19a4333820b129e))) (q (q (w 0x25f41d4831913b2 0x27143bb89df0efa 0x211e1218b8103b2 0x276632984c50ca1) (w 0x199c423826311c1 0x211c5938966908f 0x113432748478cce 0xa2438e84a50d56)) (q (w 0x1104105871f0ed2 0x26fc33586690cce 0x7645c088470ee2 0x26b238fc24708d6) (w 0x1dc450688d502b6 0x30960ec8b81108e 0x30942aa8b230e0d 0x19a4333871f0eae)))))) (q (q (q (q (q (w 0x1c1a334cb81108e 0x199e33386690682 0x46c47987a5133d 0x19a60ec89bf0226) (w 0x19a438fcc070825 0xbb43b589c30752 0x283446a877312e2 0x7645c088470ee2)) (q (w 0x256a333c66708d6 0x211c3b886671806 0x104a333c1d91702 0x167c4a44669875e) (w 0x199c12189428f4b 0x7645c088470ee2 0x17cc1f7874e8ccf 0x2526541872e908f))) (q (q (w 0x1d4a506c6870e0d 0x19723a9c65d0dca 0x289a591c54f0dd6 0x300e08a8b818b3e) (w 0x10bc21a82fd07ed 0x25264a48530980f 0x1d2a612c70d0b3e 0x167c2984c278d66)) (q (w 0x6740cf8aa29853 0x30b644e86e09857 0x22344514c2f8e96 0x9ec13f84029863) (w 0x19ec31f86709867 0x340058170986b 0xb2414f8302986f 0x1c1261cc433085e)))) (q (q (q (w 0x17ec2ac4c3b8efa 0xc3c5f48bee987b 0x14942fb855897d3 0x3106293855c987f) (w 0x5b44c94c4382da 0x311e0a98178988b 0x31261fd85fd0ec9 0x210a625c5f313b9)) (q (w 0x292c29847d18fa2 0x2184437484393de 0xa22425c84b0cc6 0x5e2525c3bf079e) (w 0x29a42a74c0f981e 0x1b41a84c4d8cc6 0x1044c94c4f80d6 0xc3c19a8bc101e2))) (q (q (w 0x314e27786ca98a3 0x2a7636e8a9d0cb9 0x1c1a62ac63f0cdd 0xb2c1264c578d02) (w 0x1bf4570834f18b3 0xd3c6278c5898b7 0x31660b5855d06a2 0x10cc21a83f91495)) (q (w 0x1acc425854a98bb 0x317e372865c9097 0x18e2630c59f0e5d 0x31962dd8c638a12) (w 0x21aa398ca830e61 0x1c346174c319862 0x21b6440886c985f 0x2bba633c1d70379))))) (q (q (q (q (w 0x316662c8c6982d6 0x31ae2fb85ad0c65 0x1502636c0971629 0xd40c84c6f8c96) (w 0xe245e84c71832a 0x10ca5e8c337066a 0x91c1a64c738586 0x31de1fa828898eb)) (q (w 0xd3263cc4470919 0x1ac43364c7b87f6 0x31263ba8c4898fb 0x1952051c0a30925) (w 0x1acc4d04c7f8d3e 0x2aee1628aba9903 0x2aea641c0630ce1 0x10d419a833b0622))) (q (q (w 0x321e09f8540990b 0xcca644c0390ca5 0x1bec19b4c8b8df6 0x323e1648432991b) (w 0x22648c4cd0189 0x2a461547978f2e 0x1952054c1bd037e 0x31cc1a64c938546)) (q (w 0xe242014c7387f2 0x32561f78a2e8807 0xf82565c4011595 0x1ac43b143e1850a) (w 0x3266167834c992f 0x326e38b84010ec6 0xc3c4f582cb06a1 0x327656687508597)))) (q (q (q (w 0x100a64fc6b3081e 0x124a201c9eb0596 0x2fac19b4ca188e6 0x328e2fe855a97d7) (w 0x32962f983ef193d 0x329e11883e506a5 0x22ca654c6b30db9 0x1ac43b44cab85de)) (q (w 0x20e641c840e995b 0x32be1d7859f1929 0x2062658c62b032d 0x22a420788199036) (w 0x32d616183529967 0x74265bcacb13d5 0x2cbc2a64cb9807a 0x1c34597c5f3108e))) (q (q (w 0xc3c20183349977 0x32f617788aa8807 0xf5a65fc3fb13d5 0x372660c30f1936) (w 0x3092661c06100ca 0x52a662c1150a2a 0xd32663c0130016 0x30c43a84cc980d2)) (q (w 0x21ae446886a9997 0x18ca446c5b70a7d 0xf041444ccd8baa 0x117c63e4ccf87a2) (w 0x33460908c2898fb 0x334e13d828507c5 0x335666782c90f81 0x10ca66bc6f70ec5))))))) (q (q (q (q (q (q (w 0x210a65ac3f9196a 0x32cc42348438a2a 0x1f5a66cc3ef0e1a 0x160466647d79036) (w 0x336e323873e999b 0x211a66ec70d0e99 0x1a845b84cdf8e1a 0x338e40c841099c3)) (q (w 0x339666f83ef159d 0x1cfc673c6f30ca9 0x1bdc34b874099d3 0xf342178335190a) (w 0x33ae2f989ec990b 0xb3201fc03f0181 0x1a7439140c180ca 0x1a7634c86c6859b))) (q (q (w 0x1b2223ec44108f9 0x110c29546c78d32 0x936105824c8a57 0x1aba364c6990d95) (w 0x82411746af8d2e 0x1b2e1ab8cbe845f 0x314a391c2091575 0x4dc50046998d32)) (q (w 0x1a9634786a49403 0x8e211bc203046d 0x81418642398406 0x112621b8448861b) (w 0x119a232c43908c9 0x1a4c31e44678872 0x86610082188c7b 0x2bc210dc2010435)))) (q (q (q (w 0x242c5ea4abb926a 0x2f561ae8be895e3 0x30ea3cdc1e50f35 0xd9c54f4be986de) (w 0x2cfe34b8b3e98a7 0x3382211c42319a9 0x233c5b14cbf8d1e 0x1e4e3c9800896c7)) (q (w 0x16a004c7910011 0x1ed4077405b8f46 0x1e463f7827881df 0xb0213cc7f304f1) (w 0x1fec18642c18ff2 0xe1e4048386861b 0x125a3d1c82b092d 0x20c424b47b5905e))) (q (q (w 0x125e41984968fdf 0x1bc231ec8650c79 0x227c3ea46f19112 0x16e44f805a8fab) (w 0xe1a160c89f0581 0x22543784387912a 0x1ec644087b08de3 0x1f4a3e2c8610f89)) (q (w 0x206c3d947d39036 0x3be40d80ee8f67 0x1e8a3c8c88f0f21 0x222c3ed47a3911e) (w 0x1f7e44587de8fb7 0x20923f9c88b103d 0x222c31e47f99116 0x2643b80088c7b))))) (q (q (q (q (w 0x1ed213cc87704f1 0x21543d647b590ee 0x1fee42a88208f5b 0x214a404c855104d) (w 0x21543c9481b90aa 0x1fbe42a87ee8f27 0x1ea23e5c80d0f95 0x20343d747a9901a)) (q (w 0x127e24f801c8f5f 0x72221c4430039 0x243c00e443f887e 0x207e4c7801c901b) (w 0x72220c4410039 0x126c00e4445888a 0x128e251801c8937 0x72410c93d0039))) (q (q (w 0x25ac00e48259302 0x20ae4cb801c904f 0x72417c99b0039 0x263400e4831930a) (w 0x214e467801c9067 0x7242ac9890039 0x22d400e486192aa 0x6e00d84a4803b)) (q (w 0x1292432c9130949 0x5c25240118022 0x12964948864802f 0x207a0ffc1ff1019) (w 0x83c222480d924e 0x18f6103863c888b 0x209240fc9031041 0x242c4134821922e)))) (q (q (q (w 0x209e498882a904b 0x20c2415c935105d 0x248c419482f9236 0x20ce46288529063) (w 0x2182429c91f10a9 0x22b400e4855920e 0x21865df8352803b 0x32fa20ac4150845)) (q (w 0x23145b14423886e 0x1be463f873290cb 0x21de2a285410b02 0x151429184530885) (w 0x23f2440c5b70a7e 0x201a444c3a70752 0x854445c30b0612 0x264a447c3270642))) (q (q (w 0x274400880170036 0x59c0b1843e912b 0x22b63ff8810913f 0x4841d3859f0826) (w 0x59c0b18992916b 0x243e1218670919f 0xcda489c2ab0e85 0xd3a494c2250626)) (q (w 0x4f440f493d9596 0x17ac3f74955825a 0x1acc4ae496b8be2 0x261611183369303) (w 0x26261d483af11d1 0x98443ec87d0dc5 0x2636177807d0a02 0x333c20a83fd0865)))))) (q (q (q (q (q (w 0xbdc17e8c7687fb 0x10ca20ac435085e 0x333c17b898f87f2 0xff42174997882a) (w 0x266e020833287fb 0x2d8e28c85171685 0x14da5dfc11515a5 0x31de0c08bff97fe)) (q (w 0xc8263fc4ff17bd 0x32fe55e8a6b15ce 0x1d1c3a182a31569 0x20ee5e4883a956b) (w 0x201e1198235100d 0xa225e4c7170ec9 0x2b7a66ac2fd05ee 0x13fc24b4adf8bb2))) (q (q (w 0x1bd42ae4ce189f6 0x33be088818099db 0x1b72678c5db0c2d 0x96a679c68f0d22) (w 0x221267ac2030402 0x21c4c94cf78f8e 0x335445e4cf98126 0x1a9267dc92d13a2)) (q (w 0x185a439c7ef10e6 0x160c2ec8adf14ae 0x33fe2ec861699fb 0x160c6784d018b06) (w 0x4240aa817a9a07 0x341e1ab8bc09a0b 0x29ac51489f30a61 0x342630b885910ae)))) (q (q (q (w 0x13cc685c6011129 0x202a686c7c11792 0x1ee21ddc3bb04f2 0x161c67f47b98012) (w 0x343e236848c99ff 0x280a688c4c90e85 0x17045444d1388d2 0x34560a3853e9513)) (q (w 0x209268bc1050f25 0x346600880170036 0x346e059809301cd 0x37268ec76f1791) (w 0xd5c1a74d1f816e 0x348e27f861c9a43 0x5fa1f8c3f10e9d 0x1872692c07702b2))) (q (q (w 0xfec3bf4d278b22 0x1caa694c4350856 0x1b5c30e4d2b8d2a 0x34be388872e9a5b) (w 0x5bc62243a38746 0xad415b874c988b 0x34c63b78a8a856f 0xcd2699c30f0671)) (q (w 0x34aa69ac30f06ae 0xa3c3994d2b8d1e 0x34e61ce8d2e9a6f 0x602093c7b9024d) (w 0x1ef23dcc07b0232 0x137c32e405b80b6 0xf341e588fc9a77 0x34fe1e68d349a7b))))) (q (q (q (q (w 0x35061ab83cd1781 0x214408481050b4d 0x350e5e787b5107e 0x351619c86f70e85) (w 0x351e34a86910e95 0x35261f487150e9d 0x1d2a6a5c46f0cd9 0x35362f1861b09ae)) (q (w 0x10fa690c30f1a41 0xf9c2064d4f808a 0x3b42984d51873a 0xa4c69b40ed8212) (w 0x34de28f8a7e8527 0x6046a9cc0504c1 0x353e1048d4e9aab 0x10424bbc9771a31))) (q (q (w 0x1c543a64d1987d6 0x356600d84409aaf 0x27c625484ad13e1 0x5fa6adc7f9179d) (w 0xb8c3fa4d5d93ce 0x5c4174d5f85b2 0x26ce4d9801b0022 0x15726b0cc450ab5)) (q (w 0x10326b1c47102de 0x35245514d659032 0x2e0c409840c9a93 0x35a651487509acf) (w 0x225264ecc9d0821 0x1ee26b5c5c70b66 0x51469a4d6d8f8e 0x28a43a74d6f8796)))) (q (q (q (w 0x35ce38c88949ae3 0x20fa6bac45f0abd 0x34966928d050f72 0x179c6bbc70d168d) (w 0x2e5e5cb840c9af3 0x17662f185d90fdd 0x14fa6b4cd6910ad 0x1ac43a84d7b8a3e)) (q (w 0x29dc30b4d7d9452 0x35fe3b58a8a94ef 0x97c602cc0502fd 0x360e5c181769b03) (w 0x34226c2c5910c2d 0x166430b4d878b22 0x83410483329b13 0x36364f3861a9b17))) (q (q (w 0xf2c6c54d8f8302 0x11c46ac48e591ca 0x338430e4d5988d2 0x364609984409b17) (w 0x1b8c6c9cbdd0c31 0x28de28f8a369b2b 0x365e285844f0929 0xeb43518bd70825)) (q (w 0x3666237855e97af 0x122a6cbc0931b2d 0x1bfa6cdc4930072 0x310c2ac84450eae) (w 0x367609985408eaf 0x155e2ab8aef18b5 0x185c6cfca6d0a61 0x266e4cd83349b43))))))))) (q (q (q (q (q (q (q (q (w 0x2cd46d1c2d10d8d 0x34446bf4da59792 0x1c3457584109a23 0x15ce2b982cc95d7) (w 0x369e238816f0abd 0x1d2a6d4c5270885 0x1d2a52bc61714ae 0xfbc64e4dab8e1a)) (q (w 0x124a6d7c5e71b5b 0x13a43644db188be 0xb7e16f8d189b67 0x19726dac05908c9) (w 0x186a6dbc4d709a6 0x8ec1a64db98bca 0x36f630085589b77 0x199e33686670cdd))) (q (q (w 0xea43964dbf8e92 0x174c24e85cc9b83 0x174e28186368b9b 0x28e6359870d1471) (w 0x308e359870d1845 0x3126e1c7770e09 0xa8401d84cb038e 0x310a6e2c0df01ca)) (q (w 0x18843124dc788de 0x37262db85448c4b 0x1b821fec3fb07f9 0x5ac0c84dcb90fe) (w 0x373e34f86569b9b 0x1c12641c0611905 0x282430c4dd18ee6 0xd4403081929413)))) (q (q (q (w 0x3756373854c9ba7 0x15326ebc5c511cd 0x198a6ecc61714aa 0x5ac2ad4ddb88c2) (w 0x377e35487409bbb 0x2d1a6f0c6a90e8d 0x33441da8de38dce 0x164430b885914d6)) (q (w 0xff63b783fc9bcb 0x1b4167866b0499 0x37a63b787c09bcf 0x33826f5c08f032d) (w 0x2b842ae4ded8f5e 0x18c40f4def82d6 0x37ce28086e29be3 0x110a6fac7af015d))) (q (q (w 0x14045ef4df78116 0x1acc3a84df985e2 0x37f61f785e71bf7 0x37fe3708bdd0c39) (w 0x38060c8805f032d 0x380e5a386e71bb1 0x1cca702cc8d0ca5 0x2dc0734b899712)) (q (w 0x1aec38a8aa29c0f 0x152c3a8874f09ba 0x1d92704ca051452 0x19342a14e0b8baa) (w 0x4a409a881e9c1b 0x19b40ec866e9c1f 0x3846502854c83b3 0x384e09a808f0319))))) (q (q (q (q (w 0x385633d863f0c9d 0x307a64cc2d11931 0x147c2ae4e17828e 0x386e22885449c33) (w 0x38760a38133103d 0x2fca70fc24b1869 0x3842664c30f1992 0x186c5ae88570dce)) (q (w 0x1b0466b8c7a9c23 0x1a41264cd7848e 0xf4c2e28a489c43 0x2d6e5ad86169c47) (w 0x389633d863f03b1 0x10b2713c6b90e95 0x29a432e4e298546 0x1a1c3814a698aa2))) (q (q (w 0x38b63ed8bce9c57 0x1acc613889d0db5 0x38be28f853c913b 0x1d9c3b28c991729) (w 0x50460f4e319596 0x38d61e48b589c67 0x2c8e5028add1645 0x1b826e5cdcb0f85)) (q (w 0x16dc3a34e3789f2 0x167c1da8a2c9c73 0x7dc4cb4a2d8e1a 0x2f0e1ea8bc2932f) (w 0x376271dc16f1c31 0x38f62c285d70a36 0xa4e1d682930825 0x140c31784290c61)))) (q (q (q (w 0x15ac2984e3f8bf6 0x18fc37f456b8aca 0x14f4021853e9c83 0x2ffe5ff817a9c87) (w 0x5ea58ac0951629 0x1a1c3804e458226 0x39263588e249c8f 0xc82725c5df1815)) (q (w 0x17846ec4e4d9582 0x39460a18c169c9f 0x394e35f846b0cd9 0x18c272ac2250675) (w 0x2f450b4e5789f2 0x17ec2818630942f 0x396e2ff87669cb3 0xc8272ec4550919))) (q (q (w 0xaa41174e5f8242 0x21de22888769cc3 0x1dbc731c3d30e85 0x2fc35582ae9ccb) (w 0x39a623784909ccf 0x1aa438b83d10e81 0x39b63ed82189cd7 0x63a737c37b153d)) (q (w 0x39c609a81d10066 0x104430d86d10ea1 0x2dac40c8857114e 0x20b42ef884d140a) (w 0x156c276855c9ce7 0xdbe1b783349ceb 0x150273bc76b1791 0x64273cc53f0986)))))) (q (q (q (q (q (w 0x104273dc37903ce 0x1ac432e4e7d85d6 0x30c6618865c9cff 0x18d2740c67b0e01) (w 0x16d42a24e8383de 0x1564035855a9d0b 0x11de23b855e9d0f 0x1572744c51f1d0d)) (q (w 0x46c2994e8b80d2 0x2662746c4370876 0x191c3804e8f8d66 0x1d92511ca231b92) (w 0x2a226d1c7611b46 0x4e455b4e918a3e 0x10a40c94e938a3e 0x11cc2484e95831e))) (q (q (w 0x3a662dc8e1a9d2f 0x386a74dc5090c61 0x148c29f4e9d827e 0x11de0b484769d3f) (w 0x2bf2750c2ad0d5d 0x18fc3294ea38a46 0x2b8e2fb8ae29d4b 0x1d9a753cabd0641)) (q (w 0x122a754c4e709d2 0x1bd439f4eab88a2 0x12ec25f853d1d5b 0x3ac604b848c9d5f) (w 0x2fd2759c2ab0d5d 0xbb43704eb5853a 0x3ae643f86de9d6f 0x29fa75dc3a9063d)))) (q (q (q (w 0x29643a84ebd8a4e 0x3afe05c80e694b3 0x1232760c6611315 0x157c0458ec389ce) (w 0x178430b4ec582d2 0x3b262288e2e9d8f 0x193a765c5250ab5 0x1be4730c6531cc2)) (q (w 0x3b3e121826e9d9b 0x652768c12d1d45 0x3b560b38ed38116 0x102a6e9c1671ba5) (w 0x10e45954ed785da 0x1dac3824b2b8876 0x3b6e1fd83529db3 0x14f276ec6fd069d))) (q (q (w 0x1db45124edf8b6e 0x90c1a84ee18b6e 0x3b9609f83369dc7 0x3b9e01c80430325) (w 0x3ba603080631bdd 0x2a2a775c455113d 0x1a1c1314e299c52 0x652777c9911ddb)) (q (w 0xa9c1174ef18142 0xd641128b4c9de7 0x3bde1d4840c9deb 0x208277cc0930919) (w 0x269400b80110036 0x156c23d8da8934b 0xc441994da98abe 0xbcc54a4efb844a))))) (q (q (q (q (w 0x164c5c68b7e952b 0x3bf6022822e971b 0x295a77fc63f121d 0x48c3cb4f018e1a) (w 0x16445ed4f03821e 0x5c00d88329e0b 0x2b8a46dc8db0022 0x5a571c5ab0a4a)) (q (w 0x1f02783c5030a12 0xe241444f099596 0x3c2e3a1873f0556 0xce01e803304d1) (w 0x36f2445c88b0641 0xed457c4dbd8a4a 0x5ac2af4af98e1a 0x3c3e35586549e1b))) (q (q (w 0x1b1a77fc67f1dfd 0x31ca788c2d309ee 0x134c2334c738dee 0x8041028eba9e27) (w 0x3c562c088429d77 0x3c5e2cc83af168d 0x28326b3cd6702f5 0x179c52b4f1986ba)) (q (w 0x60278dc70d0d66 0x3bb44614f1d8f8a 0x3c860b5855c9e3f 0x2612791c6b30cbd) (w 0x5bc5524985828e 0x3c962fe8f0c954b 0x9ba793cf191255 0x5c2111c223006a)))) (q (q (q (w 0x150a794c24101f2 0x28a44f94f2b88a2 0x31561238c549e5b 0x602542ca850a99) (w 0x3ba40ca4f2f80fa 0x3cce37e83369e63 0x2fd279ac5b71d91 0x147c57e4f378452)) (q (w 0x3cee37c8b189e73 0x197a79ec63f1a95 0x1bd42b04ccb9996 0x17546134f3f8ed2) (w 0x1c342ef8c269e83 0x309c72489209e87 0x80c7914f458e96 0x177c3a54f23840e))) (q (q (w 0x16445134f478e1a 0xdac1de8efa944f 0x3c9c75d8904877b 0x3d26506892a9d77) (w 0x3d247a5c3631255 0x3d2655e8ebb1212 0x1c027a6ca751d8d 0x20445904f4f8ee6)) (q (w 0x24147a483a91ea3 0x24ac1b389011e4e 0x12527a4cf4b1212 0x3c8c4904f4b897e) (w 0x24ac7a487069e47 0x1c0a7a4c92b0d0e 0xc541a64f538ee6 0x3d5e17f82709eab))))))) (q (q (q (q (q (q (w 0x1c027acc3670e0d 0x2840c64f5b8ee2 0x3d7e2c78d229ebb 0x24aa384c3670e11) (w 0x304478f4f619c8e 0x123a608cf27120a 0x230c6d9811b17f2 0x389461a8eed048e)) (q (w 0x19dc33c80711242 0x20b467a825908be 0x201450287e915aa 0xbb460887fd1006) (w 0x241428a82010406 0x3382416c9331e4e 0x2e7430d80810f52 0x1f1453a87130302))) (q (q (w 0xc8c3fe8805110e 0xc10288c30236 0x24341038201000e 0x3c9c4828515124a) (w 0x242441689330bbe 0x1dac3bb891d0ef2 0x24ac7b08f49125e 0x242441689011cde)) (q (w 0x1ddc3bc876b123a 0x3d24497892b1ec2 0x1e1b48dc28007 0x24bc103c7770e01) (w 0x1de444b47a99e92 0x24367a4892f105b 0x962492c6f50a85 0x1534480817505da)))) (q (q (q (w 0x3d143738f590646 0x1fb43d08a051452 0x814101886310ae 0x242479389050402) (w 0x1dac49985df121a 0x24747a4892f0e02 0xd476642058f52 0x151429e84951eb2)) (q (w 0x185c27c858108a2 0x245479382050c36 0x1dac49985df0006 0x24747a4892f0e02) (w 0x98c46140038f52 0x63a001c6870006 0x139c31c42058142 0x230e25585a68f53))) (q (q (w 0x353426986e7169d 0x24366048efe920b 0x37a2001c0031255 0xd9c381491d87f6) (w 0x353644d872e9813 0x24ca78fc1030a81 0x2054723876b1666 0x24bc1768cf50fd2)) (q (w 0x3c9e1b189091d76 0x1144764873b1c29 0x19dc33c87011242 0x242475d892f1e4e) (w 0x2834001891906c6 0x24cc2378f22925f 0x1a1c2288f4f0922 0x97417680711212))))) (q (q (q (q (w 0x2464100820319ea 0x1fa43fe8add0006 0x30d2497c92f1006 0x248469b846f068a) (w 0x24bc33b86790e0e 0x2402497c0031232 0x1a2449789339eb2 0x7fa497c92f1202)) (q (w 0x387c621849108aa 0x19e4038892108de 0xbb467a82590cee 0xc48c82010406) (w 0x20ea001c8030fd2 0xc49941ff8b22 0xe00189010d12 0x1a1c0018c151211))) (q (q (w 0x24bc60889148007 0x59475e40038006 0x80e28f888c8403 0x1dfa401c3610321) (w 0xc49549018c1e 0x233677788cc8007 0x3a8231ec43d0c79 0xd746644909899a)) (q (w 0x246674688cc922b 0x3aba490c76f1cd5 0x1c5c688492b897a 0x21ce3478872925f) (w 0x2f5a499c77b132d 0x177c708499785d2 0x534006815097af 0x181c250860a829b)))) (q (q (q (w 0x181e3b5892e82a3 0x27c2305c40119ad 0x27c45e492f8b36 0x2344c949f19296) (w 0x3c46204c119296 0x332610e8d409883 0x335e2c1858f092d 0x33d600181111a2d)) (q (w 0x1d1c6a286f51c19 0x5141ec85c50e86 0x8d403b825c9a23 0x2dbe0018b6e9a2f) (w 0xc9a6a2c76d1669 0xe5c2988ac19582 0x383639f87410b02 0x1c12708c4c50e8d))) (q (q (w 0x28644f74e6b86ba 0x2a0c6144a1982f6 0x2a0e37486ef0e5e 0x8da746c7170dfd) (w 0x55c2a64ea1809e 0x4c005814e9d5f 0x55c2308b429d77 0x2d0e00189ef0a96)) (q (w 0x14fc6c8c1471b21 0x125c2c4852e9d7b 0x3bbe001879716de 0x29ac2cd8bbd0a5d) (w 0x24240234f23940e 0x2bee2f38afa9e4f 0x23ea7a2c7550dfd 0x1ea43194f498b32)))))) (q (q (q (q (q (w 0x3d862df87448f53 0x18d2713c6e71c4d 0x31ea31ac5030bfe 0x284a7b1c35f0486) (w 0x1b42af4a13861e 0x18c2af4f6580d2 0x30b43a84f6780be 0x3da62378c3e985b)) (q (w 0x1d2a77cc4531df1 0x15327b5c7130bd2 0x119a7b6c15b0bd6 0x17bc55148299052) (w 0x27fa7b7c0030bd2 0x1aa439f4f718612 0x3dd637c85429ee7 0x3dde30d84ab0c2d))) (q (q (w 0x2a2615c0031855 0xc44740a98006 0x201e0018806911f 0x223c5c0030f15) (w 0xc5b140098006 0x1e5e001879696c7 0x1e4a41fc003107d 0xc3fa47938006)) (q (w 0x1fde00187f68feb 0x1e423f8c0030fe1 0xc13c47918006 0x35260018d4884f3) (w 0x357a551c0031545 0xc1dd4d5f8006 0x34960018d248777 0x49a6a1c0031a85)))) (q (q (q (w 0xc70441278006 0x222e001888a9c13 0x207a001c0031e05 0x4a44c94f038262) (w 0x22412082709ef3 0x1fce3f984489ef7 0x3df609481351325 0xfbc2f38bfd1721)) (q (w 0x3e063da88509eff 0x14c3cb4f839186 0x6cc08581df03c2 0x14c0f04f85823a) (w 0xc0d0805383be 0x213c7c288c3021e 0x135c24b87a30f96 0x1a4430b861b1eee))) (q (q (w 0x205c53a880f0faa 0x230e33e8f3c8f97 0x35ea7c2c15f0a99 0x185c4c1897f0b02) (w 0x29ac53a8b2b1232 0x204440b87cb140a 0x3dfc081840d101e 0x27b456f874f0e2a)) (q (w 0x1f2e2f383ef0ea2 0x315a595c11b1721 0x3bb446b4f7f86d2 0x3e2633f866e9f0f) (w 0x22a27c5c63f0486 0x1f2e1f787cb1aca 0x2043d3c78b0f4d 0x8643c987dc8103))))) (q (q (q (q (w 0x1fc43ef82369acb 0x3e362ef8d08846f 0x3e3e2eb85831b41 0x214a7c8c5df0ea1) (w 0x26fc00d8011002e 0x3e4e3cb8496937f 0x3e56293816d0ab5 0x172a708c4c31c21)) (q (w 0x3e5e3a087470e32 0xd47ccc4bd0919 0x3e6e2258e791c86 0x3e76138803704d5) (w 0x23ba7cfc6f70e7d 0x3e8e08d8fa18226 0x7427c4c6fb1f11 0x27927d2c2ad0556))) (q (q (w 0xd6c16549e58416 0x3d947b38a649f4f 0xd841a74a6582d2 0x25827d4c6fd02d6) (w 0x213c2d14fab82d6 0xb46b245a38f46 0x195a427c31f0642 0x56c50c4d658456)) (q (w 0x9ec14283dc9f5b 0x3ec60ac883e9f5f 0x2f3a7d9c3591781 0x2de27dac5dd0bae) (w 0xd4c1a78b798476 0x2de449e4fb786ce 0x4845824b7986a6 0x2c165038abd0b3e)))) (q (q (q (w 0x3ee609d835b183d 0x18c27ddcacb0ed1 0x30a7dec4c9097e 0xe9c72f40c3855a) (w 0x3efe01a848c9cbf 0x26127e0c4530a8a 0x56c2a6498586b2 0x1b43364fc38be6)) (q (w 0x1fe42334fc58cde 0x3c40cb4467979e 0x1c345084fc7832a 0x3f2e2f38c2e9f93) (w 0x198a7e6c7c702f9 0x179c3a54d759aea 0x28a47e7c6b30e1a 0x3f4e3518aa29fa3))) (q (q (w 0xd3a7eac3630e09 0xd327ebc34d1c42 0x38861878d211c42 0xc9a7ecc13d032d) (w 0x20a27edcb710062 0x117c60648298f2e 0x3bf43274c0d86aa 0x1a5c1408efd8ca2)) (q (w 0x4d40c642818d36 0x1a5e1b08dcc831b 0x1a6e0b2812d0325 0x6526e6c3ef0815) (w 0x3cc2204fdd82d6 0x4a42204fdf8086 0x3f860f2818f026a 0x390a7f1c51f1dbd)))))))) (q (q (q (q (q (q (q (w 0x156a7f2c5b70a3e 0x28a45564fe795c2 0x46c7d64aad940a 0xe641d287f69fd3) (w 0x29ee53d840a9fd7 0x201a7f6c6b31b5d 0x2eea7f7c3090616 0xeb45514ff18b22)) (q (w 0x1fe3d3807e9fe7 0x1fc23d3c24f0601 0x16243954ff58fb6 0x2cc06f4ff78e1e) (w 0x3fee403825a9ff3 0x103a745c06d1d15 0x1adc5514ffd87ca 0x400618e84129fff))) (q (q (w 0xa061ae83670501 0x1c1a801c3a90f95 0x4e40c842818502 0x29de53b8412a00b) (w 0x309a803c3ef15d5 0x1a1c1404b319662 0x32ce6598fc88503 0x355a804c2110ca9)) (q (w 0x34945e74d5787d2 0x40362878630a017 0x3382807c5811d91 0x404630b861b0b0a) (w 0x404e0ab815d0f2d 0x2a8c38883a10e59 0x405e3868c26a02b 0x3bd280ccce10c35)))) (q (q (q (w 0x12ac371501b8206 0xfb41f487f4a03b 0x408662f8a10a03f 0x195a791c5151e45) (w 0x197a811c4850902 0x1acc61390258dca 0x40a604a818ca04f 0x1232815c13d0325)) (q (w 0x79c802502d89f2 0x397c3778b7ea00b 0x40c61788410a05f 0x20fa140c28113a1) (w 0x17842a649d18246 0x1dc0ae817ca067 0x137c26a86e0a06b 0x40e63b68bc8a06f))) (q (q (w 0x404c3cb84630a9d 0x9dc1868886a077 0x118469d42778d2a 0x13746d5430d9686) (w 0x2f3a5a1c5ef0a96 0x2441f8277061a 0x2656e8a050a2a 0x9de3da88510b49)) (q (w 0x34fc6a080410295 0x1ed603e8260861b 0x21463a2870b0e95 0x55c69dc43716dd) (w 0x40fe0138b6ea07b 0x5f426d802716e1 0x12c44f7856b0a9e 0x136e28a85310a66))))) (q (q (q (q (w 0x37044ba504182b6 0x202a821c68f0d2a 0x2b1a13cc3b904f2 0xd421dcc13706b6) (w 0xd8476d480b86b6 0xd841fd834e9db7 0x399638b8e64a08b 0x329e8138ca71bf5)) (q (w 0xa22823c24b0ce1 0xd441fa83f90416 0x982824c281069e 0x202a016c023005a) (w 0x208c224504b861e 0xb6e16d87f09047 0xc9a826c1031a7d 0xfc2827c213074a))) (q (q (w 0x1aec3a843f18e2a 0x414e3548654a0a3 0x1c5638a83810e9d 0x14c429984b116dd) (w 0x3c241fd890aa0ab 0x1fc282bc2810f82 0x1a9282cc2e705ba 0x16245e7505b896e)) (q (w 0xb9416d505d8b36 0xe941cc8ffa85b7 0xacc03f825c85cb 0x233441f87f105b6) (w 0xf9c1f587f080ff 0x201c03f825a8567 0x12cc371407f919a 0x9dc25b901c85b7)))) (q (q (q (w 0x417e01e8ef2a03b 0x159480e50618caa 0xb6c24b501da06e 0xfec68e42db99c2) (w 0x418e10a8b70a06f 0xc2c18488070cbd 0xec419350658dda 0xfec3b250678426)) (q (w 0x41ae0b38826a0d3 0x8ba836c6f30c9d 0xbb4371506f8d52 0xfde14083f6a0e3) (w 0x2d2a144c2810511 0xa044304b4b8502 0xf1e14083c690c3 0x2cf25e9c28117a5))) (q (q (w 0xa045e34b3d8502 0x292e1408a4a978f 0x1c8a62ec28118b9 0xa0456547238502) (w 0x333e1408cce9597 0x33021ebc28107ad 0xa0465b4cc18502 0x24f6140893c996f)) (q (w 0x1052008c2810021 0xa0460344158502 0x2ad61408ab4980f 0x5a66ac28119a9) (w 0xa0400d40178502 0xff614083fc8037 0x38c26acc2811ab1 0xa044994e318502)))))) (q (q (q (q (q (w 0x3c2e1408f0a9267 0x2a52784c2811e11 0xa047834a958502 0x3ede1408fb69e0f) (w 0x27927ddc2811f75 0xa045bc49e58502 0x2de614c821a8503 0x96a839c01110a9)) (q (w 0x6c41350758466 0x140c783801120ef 0x5c41850798a12 0x3ba83dc0110036) (w 0x3d7c5b840ef8336 0x41fe53a907d886e 0x41ce00d801720e5 0x10bc21a82f907ed))) (q (q (w 0x8341048336a103 0x420e2a38afa841b 0x207a842c87f0db9 0x10ca843c0110036) (w 0x2a52844c3f7152a 0x422e21a842f07ea 0xf046678a95131d 0x12fc39f498fa116)) (q (w 0x423e3548a8aa11b 0xc541ca8f290699 0x11a794c2810512 0xea439950918166) (w 0x8943458e04a127 0x4256374831e9c0b 0x41da752c67f1d49 0x1fd283bc011002e)))) (q (q (q (w 0x239a84bc399074a 0x46c4ad5099875e 0x4254397509b91aa 0x1bc618386f0a12b) (w 0x232211ec23d04dd 0x42765cf88c10242 0x2a8a84fc3c7149d 0x8947d950a1874a)) (q (w 0x36ea852c3d92147 0xf5457890a79596 0x2f4a578c90b061e 0x429e50983d5214e) (w 0x64a405c2411015 0xf3c84450a98142 0xefe3ba9081077e 0xefa840c76d213d))) (q (q (w 0x1004840508986be 0x427e3b687170eca 0x42ae3b284011e15 0x2aba856c7170eda) (w 0x17c413b4aaf82ce 0x3912857c4b10aca 0xfac5514e4582b6 0x42260f79088a163)) (q (w 0x422a859c3cb2145 0x42d61af81ef07a6 0x395285bc1f5131d 0x54c4214e5587b2) (w 0xbcc17c8f28a173 0x40b2794c3fb085a 0x40b60c0861b00e2 0x1d8285dc68b0921))))) (q (q (q (q (w 0x42f623e84ed09de 0x2f243e084f30c09 0xa0656582808c0b 0x79430d85011165) (w 0x43060189054a17f 0x3ba861c4bf091d 0x17c13440ef8616 0xfec17c8432a18b)) (q (w 0x430419350c78eea 0x421e00b9086a183 0x432605083650329 0x23fa865c3f50511) (w 0x2b1c47f50cd8b26 0x1b82867c103022a 0xc3c77150d18d6e 0x3b8c37d890ea1a7))) (q (q (w 0x134c24b50d58d0a 0x186c6808f772026 0x435e21c85df0232 0x43664bd8ac711d5) (w 0x24c286dc0f110a9 0x409a86ec2091a82 0xe5414450df8462 0x42d63bd90b4a1c3)) (q (w 0xef43458a9504e5 0xfe486543bd844a 0x42408c8796a197 0x439621b8b70a1c7) (w 0x9a2873c6bb0e99 0x9da874c3d7058a 0x43ae2308c270e26 0x43b677f86991f15)))) (q (q (q (w 0x742877c6bb0db9 0x7a410250f1878e 0x43ce2df909e840b 0x422c62e82f31495) (w 0x1cc287ac1e705e7 0x1cc6668859f076a 0x8244838bc51259 0x19c434c866e978b)) (q (w 0x23ec08a88dca1ef 0xc3c85389dca1f3 0x43ee7938656a14f 0x2b2a87ecbdd0dc1) (w 0x43fe1a68269053e 0x4406479811511a9 0x1e4a881c1531975 0x2a7c4b1510582ba))) (q (q (w 0x1a6280dd01b220f 0x3e241a9910985a2 0x3b8e12190d51dc6 0x29d44f790d70a95) (w 0x32da7c4c51516d6 0x229c3a750d5919e 0xd344f783e516d6 0x100c11d870d02a6)) (q (w 0x2b1c1e58bd312f6 0x435e18783350e92 0xc3c5f590490805 0xf2c578897ca217) (w 0x1dcc3844af18362 0x443e0ad8cbaa21b 0x15a4888c4b104ed 0x77c299875109c2))))))) (q (q (q (q (q (q (w 0x1f5c53588a703c6 0x21145b58cbb07de 0x54c42189ef109a 0x329a65dc9910a2a) (w 0x21245b5886d114e 0x44560ad89ef2227 0x17cc65d90d31392 0x14ca65dc1b10c1e)) (q (w 0x2f5c53584f918f2 0x17c03589ef108a 0x31e62ef851502a6 0xf946c390a513b5) (w 0x27042ef8c7906a6 0x23744c982411976 0x3bd409b812f0282 0x164c6cf4c79a036))) (q (q (w 0x43a265dc5151c96 0x32bc4ed90a30662 0x264c0448aaf0482 0x361e496813b0256) (w 0x66c270804b1f25 0x78c2998751004e 0x29ac453817903be 0x21145b587c70fae)) (q (w 0x27bc2ce858b109a 0x17cc1f7815b1086 0x23ec77a8d8711ba 0x264480d851518f2) (w 0xd345e18aca8097 0x4bc0a089930482 0x2774496830f214e 0x202c4c9404b8096)))) (q (q (q (w 0x3bd409d812b119e 0x118c004480b861e 0x1ccc0cd84b90042 0x22640de81bf0a9e) (w 0x2b542f587d3140a 0x303c4218841106e 0x2628a859f1852 0x14b40788c370295)) (q (w 0x1b9454344b98a8e 0x167c614800915aa 0x14541cb83d713b6 0x428c0ad892d1322) (w 0x12e486982cb1392 0x23ec40588dd1dea 0x5c2004d01b0096 0x8ec1a682c5218a))) (q (q (w 0x22025c30f17a6 0xcc40254009953e 0x12e2a390a3025e 0x3c400581670295) (w 0xcc610e90ca8297 0x435a25cd0b312f1 0x2f1419a8af10be6 0x4dc025480b861e)) (q (w 0x2396472890a8097 0x9045f783311049 0x2fcc165835117a6 0x4bc0a088e50096) (w 0xc3c0d884b91016 0x31ec4ee404b8012 0x2f1c397823b0e1a 0xcc6496830f072e))))) (q (q (q (q (w 0x30a456a88991426 0x12e669f89db0b3e 0x2b5444c83312145 0xc344ed859f1852) (w 0x3c40a589930276 0x25e447d84b90a5a 0x432c564414b8a2a 0x4122198c3c9178e)) (q (w 0x52c1988fb3043a 0x2a7c187892d12f2 0x2680d80090096 0x12e4f78a551739) (w 0x293a004c009220d 0x229c813414b8ed6 0x8764248b6b10da 0x1a0c5079109121d))) (q (q (w 0xcc61a886fb06a6 0x12e653588591d8d 0x23962c8880b8a62 0xd4a509c5931085) (w 0x9bc1628c1101e2 0x93c345822304d6 0xf5c11d82251dea 0x88e49689db2146)) (q (w 0x293e1b3835912c5 0x16b444a40098012 0x141c286889494ab 0x237487c8be0950f) (w 0x2bc63598c5e953f 0xa22607c68b0925 0x164c7274c798d52 0x2fd41444d8791f6)))) (q (q (q (w 0xb0c1eb8efb1916 0x1a2c161c26f04e6 0x8f26cfc2250142 0x10c21f82891822) (w 0xccc3298bf50626 0x93c77d833b1916 0x8f63458225125a 0x1aba77dc1eb0855)) (q (w 0x3ece3298651098a 0xb0a80dc8191109 0x3292161c22515b6 0x3f344264ca585e2) (w 0x13ec2308bf69f9b 0x16445f050a58bba 0x25cc3b989cca14f 0x3f4e3508fd2a167))) (q (q (w 0x43162d685bd0035 0x135e37184d70db9 0x1d4a869c5011179 0x21245b5886d114e) (w 0x11842f786bd0a96 0xbce0f782f28d7b 0x22523a9c5bd14a9 0x172a52ac5f90bfe)) (q (w 0x11b400b50d78ade 0x7a465788faa1d3 0x233c0ca51079de2 0x2c5605081e9162a) (w 0x167c56a88992125 0x2b54820510999a2 0x1ff44028a050f8a 0x1f1c0bd50418642)))))) (q (q (q (q (q (w 0x1ba482051179136 0x46c1d491171b82 0xb8487750418012 0x445e22f854aa1df) (w 0x124424a84e508f9 0xcc61218330a233 0x29a62f7846114d1 0x1e0288dd013092d)) (q (w 0x103a88ec4050e92 0x86416b87db0566 0x6fc108802904e6 0x1a8c40c87d3064a) (w 0x44244208a831002 0x23ec0908cd10b3e 0x1454050868b162a 0x442600483a9049e))) (q (q (w 0x1a2c11384550cad 0x17c41f390b0a23f 0x1a8c858cfad1ace 0x46c1d489912082) (w 0x245dd85890b36 0x56c858504182a6 0x4104140828b1322 0x46c5dd859b0b12)) (q (w 0x44744ee910911ba 0x244ed83a9125a 0x42c62848894a083 0x28144b58a1d0641) (w 0x1ef417487f5157a 0x1c7c1f383eb0f7e 0x166c0ad8d6702f6 0x442608d896b9776)))) (q (q (q (w 0x2644820836511ba 0x410600489db0752 0x89c22a8f27223d 0x1f1456a84da9e4f) (w 0x136e3fe8805140a 0x9465f87bf02f9 0x314c820511d8062 0x11547679118a083)) (q (w 0xd944678167044e 0x3ff288fc0a10d16 0x81447d4ffd9032 0x1e1a102c1030242) (w 0x5ea820d041080a 0x313c220512197c6 0x32ee0908cba989f 0x3eb2820cc532081))) (q (q (w 0x449608d91238bc2 0x2724893c6b11f15 0x229c6138dab2253 0x54c2f989ef16d6) (w 0x7d44ee8ef10e1a 0x29044e089790eea 0x9a2895ceed049e 0x4104895512d844e)) (q (w 0x44be33f8ecea257 0xfcc898c6b91545 0xe4c675874b07e2 0x166c2c48a07114e) (w 0x27bc421884516d6 0x33ae386811b0be6 0x1232793c0991e4d 0x33ac4ee513389e2))))) (q (q (q (q (w 0x166c2c48aa2a26b 0x33ae0ad8ceaa26f 0x25e446e877513ba 0x410462980091322) (w 0x1dcc67589c4a273 0x27044c3897111aa 0x4104004912b2272 0x33ac52389da99d7)) (q (w 0x14547274ceba082 0x54c4ed912b8b22 0xc5c4c9513999d6 0x2abc0f390292277) (w 0x2e3447d83fb208a 0x2a0446e89010bc2 0x33ac004824f0a2a 0x240689c904112f2))) (q (q (w 0x2404405c11b1015 0x276c2c880090a2a 0x3bb4465490199d6 0x202c82089012273) (w 0x2428a897b0b22 0x3762405cceb2082 0x14542a3815315f6 0x1ae4414513d8b22)) (q (w 0x3d1c3668b8ea27f 0x45062c885150e1a 0x3bba8a1ce6f1201 0x3c8c298810f0246) (w 0x1184450805714d6 0x1c3446b8c271662 0x17848a188e10662 0x2428a913d2256)))) (q (q (q (w 0x2404405877306ee 0x44ae6758591119a 0x28a442c91410c25 0x1454298883714d6) (w 0x39bc46f513d8b22 0x44f2895c9012256 0x140430e513d8bbe 0x450e28a88e4a283)) (q (w 0x13ec5b851458236 0x14cc0bc861b004e 0x160c3e38a6b10ae 0x21344228a050b1e) (w 0x14540a989ef1086 0x299c2ef89950236 0x4104004912b228a 0x44544e54b7199d6))) (q (q (w 0x177c1bb8b710662 0x1dcc895914514ce 0x410467589011016 0x106c7aa43318012) (w 0x440c883480b952a 0x27044ed851506ca 0x2dc62a3911e9203 0x39b41594ceb91ba)) (q (w 0xbc4541840f064a 0x1e843e981bf014e 0x167c45e88411032 0x81447d81f319a2) (w 0xa041458b151de2 0x93c28a836519d6 0x244ed83a9125a 0x237448089dd1382)))))))))) (q (q (q (q (q (q (w 0x1a84411490192f2 0x14c484981230006 0x57c5358a071e0a 0x17846c28e4f10b2) (w 0x24042c883a90a2a 0x244ed89791322 0xea44c8896a9203 0x25e4480811b13b6)) (q (w 0x43d447d49018012 0x3d8c2ff86c692d7 0x2e5418a90690ec6 0x27741fd90c707c6) (w 0x334c1cb8121184a 0xc64179908b11f6 0xf8e0fa89db125a 0x29b62988a6d0c25))) (q (q (w 0x2a0428a83e31381 0xf8e46e8405049e 0x14542f08b8d12d5 0x10141278a81125a) (w 0xcc400483e311ba 0x167c5f043e39202 0xd7c179496b91f6 0x56c4c8913485e7)) (q (w 0x30962fc8894962b 0x14544b5892d2111 0x276c58a815b0236 0x240600483e31202) (w 0x46c48088e51381 0x276c004851507c6 0x23960b1835087c7 0xcc61f183310e11)))) (q (q (q (w 0x9aa1dfc1ef077d 0x3e4a1f1c2090416 0x3292480c46308c2 0x272447d88bd074e) (w 0x352258ac1e903e6 0x78c3a884d9057e 0x21345b587d7114e 0x2f5c72789ef0956)) (q (w 0xfbc67e85df0a2a 0x136628086e083c7 0x17cc22f844714b5 0x3bc43168493092a) (w 0x28428a8b71040a 0x1d243c242058d16 0x9bc86f89c88c5b 0x229c4678227225e))) (q (q (w 0x27bc4248b6b10da 0x177c34580a102a6 0x18b252dc2051382 0x106c7bd462d840a) (w 0x40a47bc4aaf955e 0x329a5ebc1e71eba 0x2dfc41b8add1452 0x27245578bd711f6)) (q (w 0x177c3a485151dc6 0x2e3447d4ca59382 0x296c652862c99d7 0x816004868b040a) (w 0x346c17a80b321e1 0x13e428088bd03ca 0x16045028857143e 0x24b428a8e4f13de))))) (q (q (q (q (w 0x2e3447d81350bc2 0x54c28a88cf0bc2 0x18b6198800905eb 0x14042c08b53143d) (w 0xbec14f88bd0e8a 0x88432b8273088e 0x24b428a82810d52 0x18b43458a5b8e2e)) (q (w 0x27743b689c10142 0x81646e8331040a 0xc8419183a50431 0x23741b282048c5b) (w 0x1fdc7c79018840b 0x27025a9c515074a 0x25e4533877b0bbe 0x44442984ca58e4a))) (q (q (w 0x1e4c80f4e6d8a66 0x27043b68c4a9eab 0x227b1c5e10662 0x8161028f631fd2) (w 0x1c4c7b58c272251 0x5740ab903e9ec7 0x24b484f8c4a9ef3 0x22527bdc5bf0baa)) (q (w 0x27027c9c5ab0b76 0x1ab444a502998ca 0x427c51285ff0bf2 0x24b41b282810b7e) (w 0x1f2c1d281e2a07f 0x41064ee899103c7 0x68440787d503c1 0x1fd43e480c705be)))) (q (q (q (w 0xe6467e8793107e 0x1f2c1f7815f074a 0x23ec4c881e5117a 0x48c08789dd1976) (w 0x4847bd88fa8343 0x270419880090f93 0x1aa487f8a8a9977 0x2f2456583470696)) (q (w 0x25411385f313ba 0x17544968365119e 0x29c05589009ef7 0x28144e481bf0a9e) (w 0x20dc35f87d301de 0x16ec29888951082 0x9ec78585810b56 0x1c5c1408d451792))) (q (q (w 0xe9c2f985eb13ba 0x7a40f988fb117a 0x2428a83652192 0x2374102892d1322) (w 0x4202053c5d50662 0x3dec05350818b7e 0xcc446e82051976 0x1f3c29840a79382)) (q (w 0xe9c0ea8581037a 0x2f2413d88fb1e16 0x24b438b828121e6 0x1f2462581530baa) (w 0x24053851506ca 0x270419888dd040a 0xd940818196814f 0xfbc6fd47c991ba)))))) (q (q (q (q (w 0x2b2c52a8bc88f9f 0x1a9c35487cf13ba 0x14cc2c0844719d2 0x29ac49685151086) (w 0x27bc5b588a7108a 0x1f240f488fa9977 0x44bc4e48cbb0242 0x27044678095044e)) (q (w 0x1d423e4c8dd06ca 0x229c3e789c9224e 0x32ee1f789ef16d6 0x23ec39f81211e29) (w 0x1c5c140903f0d52 0x24b43e48cbb13ba 0x1f2646e83651382 0x22f41d382f1193d))) (q (q (w 0x7a40f989c911f6 0xfbc3a48ef11dc6 0x13bc0508c0e9977 0x22542ff8d4509d2) (w 0x1aa439f85ab0b76 0x32ec4ee87170502 0x24b41b287c902a6 0x7423e4c9c111ba)) (q (w 0x29c3e44c0f872e 0x29e19882050012 0x29c4bc8a81216d 0x24b4198824f1382) (w 0x1784053c8dd040a 0x338415887f68f93 0x1c6c3548b5d0512 0x26443a187470e16)))) (q (q (w 0x6847ae4b5d925a 0x3e340d0c1530206 0xe645ae85811bb2 0xfbc67e8397074a) (w 0x2428a87490f96 0x1f2405382050662 0x44b265dc8dd06ca 0x8ec46782c9012a)) (q (w 0xf6c1e382811e12 0x2b2c3024f15925a 0x2a2c3a186a90b66 0x24b438b8f150c0b) (w 0xd9465d89dd19d6 0xcc400485150a8e 0x29c30788dd040a 0x7c98f92))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,15089819494550180372486),(3,139104932864153),(4,6235476935654773530676),(8,119860593524869),(11,119860593524871),(13,119860593524883),(14,657604719426961424),(22,10920940892388331790341),(25,6789194545579405975685),(31,108313439240333),(37,3579091736499086082065),(41,1288081174635429895),(45,84929621543246900267909127),(63,3300654586388159879863221498903696558469988356),(64,19948751844240868136501252),(81,574467049676703749769207529604),(83,614069340512605505202665725976),(84,386578382959305069783817540949021120692241),(96,13825794191),(97,1067465272343003277),(118,12544200348019135275027),(119,130869245478018421174206483),(147,207993875794555023565875363844),(165,1148557009912299708),(166,954862087519273109),(168,139653010940118),(198,55616491367525793297137797),(208,190088020258886506270276440655865333436568600171438101),(236,9187550532977523703905),(237,127557107761288),(241,2576128492271751886425419048984598),(255,4612122914324513988628),(256,127008022667411),(257,1139534415213011092),(258,77682634256467102534393941),(259,139104932921569),(262,101167217795220),(268,1315075283132653572),(269,1315079681447600132),(270,12655038448898946088998),(273,1116993874805727356),(279,810742502202318980),(283,32038674249289998237229062),(284,1324114368627269638),(286,9335169497371063525545),(294,1035923583082487942),(305,16712007833),(315,2515281263158786803703400460992540),(316,307041168638452088749129302044),(320,9408668234492650209430),(324,102266259734690),(329,14020966716625669070893),(345,1783483730917580844),(347,1720444884831576111),(352,124825649438156246720233486),(353,9335097437577800917128),(357,101167217893526),(358,1144052860663316666),(365,67798091974239577311694488451628417072),(367,175926222905361),(370,27038962371691805898150786875138827040799370395652),(377,9445746381769663594653),(378,5132063699066119428376518181167157),(390,76472380379406792505098386),(408,9297920179767735935061),(439,9187347846801680384148),(451,126035017979635242799349786),(456,124258908332187),(457,1711436586065240109),(465,1711436584052023325),(476,139100368904345),(477,307041168527758110209454997532),(478,7121271974300468134024),(479,77077322904561673680732317),(483,1139514621251829917),(491,1139514621721690274),(496,9298023808193663434908),(497,1044936280432255139),(504,210015244501051),(507,1148524020670759074),(510,9408978994412817498272),(513,9371810781740125044884),(522,77378373745326614956474513),(529,4612176960270029594628),(543,887298196832829572),(544,896305396087570564),(545,950348591616016516),(546,124804368744580),(548,178125984538628),(562,1468220762757849094),(563,262474119257666047147430658054),(571,999917328669024391),(574,1035945575865442438),(587,15053020595190753755202),(589,923326993851793540),(591,932334193106534532),(593,986377388634980484),(594,119860593524899),(604,187473242849367),(619,1657384043480211504),(620,13577299091390355341329),(621,765078984022701108640138575892),(625,1126004373065261210),(661,981902380739747986),(683,69521167678161807784345734),(693,1531276106215890964),(697,1144052860663341242),(721,2150173130585465956269840052797468),(742,1135030266232471708),(745,1153045214564835488),(748,122408425186410819356295234),(770,5192928284428645644056821851504797),(771,1148557009912176828),(773,9445881510650816430255),(786,9335178524913900683425),(790,762659318182941565120581632004),(794,9445881507354093674656),(798,26643054691),(819,9187550532977523703934),(820,1441220604597764125),(843,968380033495408788),(844,139654017376430),(845,7933059319581075726472),(846,139654017630414),(850,1639378441399271468),(855,138554371571884),(862,38387232159450403762200638),(867,131407076245678),(868,139654017433774),(869,140200686035094),(888,1878099459092267090),(900,17181909161),(906,1720444882952626235),(911,2398346971949840908308),(913,105015844151461),(920,37783433354946641343717405),(923,176478126571600),(937,1117016417478754461),(939,636378257146731710388489994372),(964,2810177),(965,1751936540138848260),(966,1121513967375269952),(967,153941627314198),(968,1751958533056086060),(969,1823994134176776196),(970,3318039),(971,1842008532686258180),(972,7748447747163028619411),(973,7674552683927042113669),(974,4685909894469455069254),(975,6789122479188067024919),(976,3547445),(977,14352044320389790793794),(978,562996686222671901),(979,864788446912544809),(980,1153045214430617760),(982,3318029),(983,3350797),(984,3481873),(985,3547409),(986,89464347790445215033270289),(988,1261054627659587589),(989,3514653),(992,1153061709319880894),(994,3514649),(995,3547417),(996,614069340512605500254729019416),(997,572010483352567861),(998,3416349),(999,1720444883556876353),(1000,2810153),(1001,3547421),(1002,3383583),(1003,3547423),(1005,3252517),(1007,3252519),(1011,2892073),(1012,3481897),(1014,3547433),(1015,14942340130748496445506),(1016,1783483730447679532),(1017,218258158952452),(1018,1819512527466643500),(1019,1842030525603495980),(1020,3252551),(1021,3318085),(1023,15385147558008749203476),(1024,11400650838089163833364),(1025,869282699281612948),(1027,2150190453584585897409895756611588),(1028,3318087),(1029,77680605182212025919783074),(1030,80273342496875),(1036,3547457),(1037,3318109),(1039,756685010740740136),(1040,954843394345042004),(1041,224305472905220),(1042,864771401797632064),(1043,1134987379439861884),(1044,30830486412040401280090116),(1045,1143994578694602878),(1046,139104932921537),(1047,963850593599782998),(1048,1035908187637710950),(1049,684627416702812184),(1050,1044959372659425413),(1052,1535763211222482992),(1053,4612100396326377136148),(1055,1787965337157812228),(1057,3468402264857574031380),(1059,1720444884831887425),(1061,314468205850249235566319681574),(1063,6247145584145743035067464222392326),(1064,945862663279975253389777682526),(1065,1008886589873487968),(1066,810728206269186100),(1069,29319587441478195239845917),(1071,3579082725450198777904),(1072,1040435979876663446),(1074,75261240684760147736109080),(1075,15237506058024618049606),(1077,3449191),(1078,3481959),(1081,37480722203628425615786028),(1083,14020484852909775757372),(1086,1337628469936914480),(1087,3481969),(1088,9335065928322052685958),(1091,1860053722890649650),(1092,1134992872366907445),(1093,51177427936563469212387987540404125700),(1094,1139534415078768788),(1095,51177427936563469212387987541813526534),(1097,228704928907344),(1098,136354073264332),(1099,140754200363201),(1102,38387896264764402701156432),(1103,887298197302730884),(1110,11843372695856515293204),(1114,4612068860133399461917),(1121,15973802199),(1126,548888),(1127,136349710737540),(1133,981897982155882520),(1137,176473294159880),(1138,828760199112368275),(1148,3579060210201847570461),(1152,2150190460839210870385628521054212),(1154,945892588104301574292467490895),(1156,16913375373),(1158,12618613370846498709529),(1159,1044962122311188649),(1161,9445872513899875238061),(1162,136901949825159),(1164,186922681524277),(1166,140204713033921),(1168,140204712665261),(1170,1130524467044843668),(1172,828761848581095571),(1173,1153060607123661005),(1175,14021056788617746849869),(1177,9335065917328412917905),(1182,9408668237791386419350),(1188,37783433282889047305846804),(1194,7859069664260307075112),(1200,122060220833942),(1205,614065412204582456365148192788),(1211,981897982156210240),(1216,1035926878865449012),(1218,959366238378991749),(1220,810733703222796349),(1222,32644834489234025563234321),(1223,77380587377133458709299360),(1225,136349240836228),(1227,68725651284013),(1229,846777897163571333),(1234,981901280825409620),(1241,981902380337037398),(1247,1008926177124515936),(1256,119989023840511190087385094),(1258,1711489362825265260),(1260,127558517104804),(1264,12618036870511105556559),(1265,626473226892776360596723966005),(1266,1040433780048076967),(1267,2892057),(1268,37782510954692559136563222),(1269,104465954152598),(1270,1720444885033271358),(1271,1540282755446382614),(1272,136348636086288),(1273,1720444882952806462),(1274,9408852908468268966048),(1275,1265563178176659478),(1276,3468379737509561810952),(1277,436896997308571656),(1278,1540284404713701401),(1279,11363577188362316300313),(1280,869294245831483545),(1281,1148536116574019782),(1282,3383639),(1283,3416445),(1284,1715924790651093072),(1285,4612235516962065334364),(1286,2039992),(1287,1071984270166614182),(1288,1720444884832018494),(1289,29319919505400513654079508),(1290,1153061708313116883),(1291,544759511306622050728527675525),(1292,3468379745755899019284),(1293,1265563178176757782),(1294,1540282755446104086),(1295,193520556761168),(1296,138003474981012),(1297,77380587629357581253386388),(1298,1153061709319864540),(1299,12544348973408069525524),(1300,3383679),(1301,3137917),(1302,38388006882168002063015965),(1303,4686035995259021279292),(1304,6936791021115222950025),(1305,123709488226454),(1306,117112082432133),(1307,118211795656837),(1308,38388006945228844958449744),(1309,11363464594523139842073),(1310,11363487112521276694553),(1311,11363568183911840456729),(1312,101715093749800),(1313,1148557009912430812),(1314,1157564209166024768),(1315,1157562001754161216),(1316,1148557007965921468),(1317,869298643609600157),(1318,153937466564628),(1319,12416524340),(1320,1157565308677881920),(1321,1157562001888608320),(1322,1148554259522642124),(1323,4686022494356415168604),(1324,4685968444013859700798),(1325,347130056125335972197788741449729725620309),(1326,9408852909568585900192),(1327,101715093651496),(1328,140204713124072),(1329,3121461),(1330,999917325045055623),(1331,141295700901952),(1332,314470019275912684101796749334),(1333,3416405),(1334,29319919527918515348176916),(1335,15637610520),(1336,129757540286633),(1337,1044962122311327910),(1338,3514721),(1339,3579091739246523285552),(1340,176478126587984),(1341,1391648023146627120),(1342,1932097572764876880),(1343,127008023134358),(1344,101709120864280),(1345,37782326446705681365180436),(1346,115465033918161135642271766),(1347,1117016417277452433),(1348,139102516822221),(1349,1153061709319864508),(1350,122060220317831),(1351,1148541614467235975),(1352,175930383802428),(1353,1148557008301686972),(1354,869296994543542434),(1355,117111746961556),(1356,6198795141428650868776),(1357,9224371956933029240979),(1358,33249445004553216240173104),(1359,74959156884855732812005398),(1360,1116976830227316788),(1361,262470492037476332793191841836),(1362,968375086901174407),(1363,846777897163399315),(1364,959370087072440467),(1365,968383332164452484),(1366,15237582613719651237950),(1367,77682044068786020201734279),(1368,104465953898643),(1369,9445872513898734067869),(1370,77380587498732848208527522),(1371,1139527817807241364),(1372,1391681012522254396),(1373,1143998428126150782),(1374,3416373),(1375,1265544484197122068),(1376,1535760461839237140),(1377,25692699239112873404039188),(1378,9298023808193998979227),(1379,1139511872942481556),(1380,855785096015585430),(1381,140200551743650),(1382,3137857),(1383,210560839303216),(1384,169878909059120),(1385,3579082728199984545812),(1386,3514709),(1387,1148557009912398008),(1388,118210789007510),(1389,1044936279962443912),(1390,3383655),(1391,1720444883154198590),(1392,116010826121366),(1393,1139534415481462938),(1394,828755250907390100),(1395,1531270607113969684),(1396,1148557008301629628),(1397,4686036001304858837040),(1398,85838345315539249942134796),(1399,12349366422),(1400,13208440781555660283974),(1401,77380587377133459179020441),(1402,1121489226686472340),(1403,37783433282875301464145940),(1404,14020097521897922011165),(1405,139652338819167),(1406,14295908500),(1407,1445688469291941908),(1408,720660063086346385),(1409,53198639728292136364343429),(1410,15385147554160458506269),(1411,828750302635278481),(1412,1044959372391325892),(1413,136901613223960),(1414,9482765988852080984242),(1415,9482747966750613733440),(1416,3121473),(1417,2531625),(1418,5030607102131703434100565283971125),(1419,1441187618913329169),(1420,127558517170340),(1421,1387154318989631508),(1422,1878069772278399068),(1423,8560307184677592531077),(1424,175926223011881),(1425,124825649627337670324174870),(1426,1044959372659204229),(1427,16712007861),(1428,14765695186),(1429,25692072022796618007199769),(1430,3449175),(1431,4686022481711024578582),(1432,38387896242240905932324934),(1433,175930383802416),(1434,1153061709319880926),(1435,1121498022241894424),(1436,7084252354570109820981),(1437,9482770506747238678713),(1438,1135034664614461636),(1439,76171071437359852419358856),(1440,3449129),(1441,115465033918169381509677135),(1442,1878069772278267964),(1443,4612235510914550038588),(1444,4612235510914415722556),(1445,9298203972522273767557),(1446,101167217803412),(1447,12618144956902162448454),(1448,188572754493532),(1449,32154218092820564882562269572170860864648694317076),(1450,193522570109008),(1451,1139538264241840324),(1452,846777897163571373),(1453,4686022487209388245054),(1454,2854839792377774216790634378735388597202403372),(1455,1148542164491976882),(1456,1720444884026638387),(1457,262468981064678267941168398340),(1458,137454121795771),(1459,1724931989905834064),(1460,3579091739247999860806),(1461,3514711),(1462,1044949475913769093),(1463,2804215883863232135172),(1464,1116985626589323351),(1465,309514329482519480019330605081),(1466,188574767521840),(1467,4686035998007800537158),(1468,1315111018065862660),(1469,1261037034399662085),(1470,1139534965237235890),(1471,12544222866021097578525),(1472,12544348967910376710164),(1473,3449113),(1474,1711437685778513980),(1475,93095848417497919166758932),(1476,4612172460519632535612),(1477,3579091739246523301948),(1478,3579091735399373381661),(1479,37783433354950489835978772),(1480,2398355985748044693524),(1481,4612235516959917514793),(1482,1148555905367113890),(1483,4612235516959917588540),(1484,4612235516959917514800),(1485,1860039978257006617),(1486,193520556818449),(1487,810733700538114069),(1488,114860497212360430753120276),(1489,228700096462856),(1490,129757942939685),(1491,12581251468754743345222),(1492,136904768397465),(1493,15790975927630359339028),(1494,9445602263833815408807),(1495,102770058275970783453151252),(1496,228702781161532),(1497,140754200363189),(1498,1144051206965936180),(1499,193522570109020),(1500,1261030437330010129),(1501,4612100396326712680473),(1502,14020088513049064480837),(1503,29319845709414273399365657),(1504,103366442524836),(1505,101167217877149),(1506,10939957300),(1507,869298644079460514),(1508,1153061709319749822),(1509,475423382946137693177195593753),(1510,1148555359906676799),(1511,14610298737421724516418),(1512,623979815286658158755778363540),(1513,851279847053607069),(1514,136901815607429),(1515,614076596945508035991717462150),(1516,1711436584052219964),(1517,15385147558010427047996),(1518,3023201),(1519,3984965147614998298672),(1520,3394583760612538630164),(1521,2531609),(1522,169876224376840),(1523,1265559329550417942),(1524,136904298733749),(1525,828761849185280148),(1526,11363577184513824161817),(1527,136901815607460),(1528,1139548159443697837),(1529,136901949825174),(1530,1139538264241578148),(1531,3579091736498750930966),(1532,1531332180906229780),(1533,102767254974397362526109716),(1534,1720444882952634419),(1535,3394583752915957235732),(1536,841875394796636959252603879444),(1537,12544348967910376710169),(1538,163279154626568),(1539,633902376256405123706014400657),(1540,140754200363177),(1541,1585320401457291293),(1542,103370500236973927715029079),(1543,8117288054694178029629),(1544,1116972981131706408),(1545,2398355979149095649300),(1546,16712007873),(1547,120960574455941),(1548,9371909852130196578344),(1549,137454121820307),(1550,3579091739246523285545),(1551,828761849185075333),(1552,1724939137671036976),(1553,38388006945228844958466096),(1554,9408956494009484296396),(1555,1720444884832018526),(1556,12544348966810663755796),(1557,262466865186185465618499870747),(1558,38387453524886736060530736),(1559,38388006954236043609112624),(1560,14130701413602044952646),(1561,139650863194285),(1562,136904701427878),(1563,117657945956485),(1564,633897540553135672388972970128),(1565,136904298733752),(1566,1013428127752904902),(1567,123709756727494),(1568,118210788761747),(1569,14430027923),(1570,136353871487108),(1571,1261090910469521416),(1572,1148555359034204353),(1573,139654620504151),(1574,272378244514514778272773226518),(1575,7342632901535245418628),(1576,9150431838457100951686),(1577,2039977),(1578,130857454854319),(1579,16711999672),(1580,69521167673649961417113753),(1581,69521019982594984262156422),(1582,77378373727307818400481437),(1583,13208422760010325221446),(1584,14020088513048594579485),(1585,1153045214430601376),(1586,1153060607928934560),(1587,85837238488378480580075540),(1588,118209849352345),(1589,9445746396066401747101),(1590,828750302903738501),(1591,1049455825259896980),(1592,828750302635278469),(1593,9445863475360981967008),(1594,1040435979876712623),(1595,3394583752915957219336),(1596,1139541010336301218),(1597,1148524020201046182),(1598,1044962122310475847),(1599,3984965147614998274096),(1600,1035944471051493460),(1601,1044962122310688903),(1602,633901771793477300343650123924),(1603,959382182505652377),(1604,1044959369370869893),(1605,1022420481855627428),(1606,1022418282630906004),(1607,77380070868302694383476896),(1608,1067447680156934276),(1609,1017921279804940452),(1610,4686035995259021303868),(1611,1153061709118161007),(1612,131403989008559),(1613,9445881522744840306863),(1614,4685968442362645954608),(1615,38387195225417763726524464),(1616,1044962121102721159),(1617,1148541614467727510),(1618,9482766000938252165184),(1619,945894395663963468229256208478),(1620,13577375654783514107952),(1621,864770297587703849),(1622,1148555358832672879),(1623,4686035992510108016669),(1624,77681785940469776760602760),(1625,38388006922689403593130032),(1626,9445602261634188050582),(1627,9408668239440653861014),(1628,66497856797758229383905413),(1630,684626311486185496),(1631,15384967400829514850324),(1632,77380661434328480975593634),(1633,6494006103054195196039),(1634,38388006850642804537008153),(1635,954848893111279751),(1636,1139516820744937641),(1637,314470019275912684102266372134),(1638,1153045210403168349),(1639,1139516821281816738),(1640,12544348966810663952413),(1641,1135011022027219100),(1642,869296994543485073),(1643,123314344747336099095494722),(1644,4686035992508765798448),(1645,9445872513899606802629),(1646,1720444885033402430),(1647,1720444885033214017),(1648,15053020599039849799746),(1649,238048629997616),(1650,572025877991792688),(1651,138004548583588),(1652,9445872506202152796324),(1653,74959156637158852818255925),(1654,138003139313814),(1655,1261023840260128773),(1656,193520556802139),(1657,202317321011248),(1658,14942159953224739758086),(1659,3023129),(1660,136349240926345),(1661,1116998822943662096),(1662,572010485097603134),(1663,1585336894333083677),(1664,1585336894333083733),(1665,193520556793941),(1666,153937332346899),(1667,106115490029732),(1668,38386973864503724162400276),(1669,9408956492909435797708),(1670,77380661434360918649176254),(1671,936862535100989575),(1672,1153060607123431581),(1673,140202162667727),(1674,990909030104211589),(1675,89464348038143194538647559),(1676,175926222913583),(1677,7674638256169058181253),(1678,1148557008100139198),(1679,53199119357155448965939336),(1680,106115624247446),(1681,193520556802125),(1682,14647975849154721423385),(1683,1585335794821406800),(1684,623996741465658408674394505376),(1685,208915598762076),(1686,1585326998728441905),(1687,1711436584052031547),(1688,1148557009039663292),(1689,103366241058964),(1690,106115490029716),(1691,127008023158934),(1692,1711436584052072507),(1693,342311506039324676),(1694,869298644079050780),(1695,139101174407316),(1696,139101174407332),(1697,168797668150216573936684183442075429158916),(1698,1148557009174143198),(1699,210015244607582),(1700,519972560299795235629690440237428496515116),(1701,1071984270166999255),(1702,1945623766688825404),(1703,108312969494662),(1704,175930249584699),(1705,10367538570177045364744),(1706,31433842382078812268691464),(1707,1720444884026400827),(1708,8043748802220791185540),(1709,12064648055249806393410),(1710,194065480204296),(1711,14905446628855839596585),(1712,1117014767808692356),(1713,14430126215),(1714,1062977068563013765),(1715,2398355985746165415956),(1716,1589840494832894014),(1717,1139547059999326365),(1718,1950105370647273477),(1719,117110941851805),(1720,1860056473280430142),(1721,1139548711078707404),(1722,886432171444096440866301599782),(1723,4686035998008270356540),(1724,572025878663102524),(1725,120960709206164),(1726,1860118046267129918),(1727,1148557009912430780),(1728,31433842382079911780335624),(1729,1896029188494884872),(1730,1585335794821480533),(1731,74959156637155004527558678),(1732,1585335794821480477),(1733,123323420585954960334340162),(1734,154487894032464),(1735,3579091732646768836616),(1736,7859209291242790887558),(1737,1661881595122647120),(1738,32644834489263166379917360),(1739,127557107327109),(1740,127008492937366),(1741,127557309087877),(1742,959382182505652371),(1743,9334881263145614327961),(1744,3579091739247865643028),(1745,9445881521098660233422),(1746,9445881522747927675086),(1747,14899929223),(1748,8523395679379461947524),(1749,1720444885033402462),(1750,572017632124346416),(1751,572017632325673008),(1752,127557308579911),(1753,139654017458350),(1754,1468220762757849127),(1755,13208337187768711651407),(1756,193520556703823),(1757,855785096216961193),(1758,140202431144134),(1759,9408961004756541432034),(1760,14020088513050138124341),(1761,139104932864184),(1762,66800826099900788803485832),(1763,15503909011),(1764,1139534415078654100),(1765,1265571975410614320),(1766,1441221704109490224),(1767,127556503502957),(1768,140204444229816),(1769,828760198239912071),(1770,1540298698834763798),(1771,9335047913923944972316),(1772,3579091739247999860758),(1773,108202919607636519172038694),(1774,122060220809369),(1775,1153060609606516909),(1776,1153060607593250989),(1777,4612122919274464043068),(1778,4612122919273994035229),(1779,131404995559591),(1780,1148557009173881022),(1781,6789122479188067098757),(1782,9924825746548594450498),(1783,968382783885197465),(1784,7342560826347343609896),(1785,13577290084191100600337),(1786,15089778950056423038980),(1787,7785255666367503343748),(1788,3984965147614998175761),(1789,1720444883556876350),(1790,1720444883556900929),(1791,4058752123909836505136),(1792,828750302635262087),(1793,37782510954696409709248534),(1794,882806694182461588),(1795,62870636653085369849487496),(1796,562167573797991605099480959979389916266540),(1797,1153061709118160991),(1798,5192923331761277002917761473871892),(1799,6198813158030546354216),(1800,1153060606586691772),(1801,55616491367525793297211525),(1802,136905037242564),(1803,959367887847833733),(1804,118211795796118),(1805,14765695124),(1806,7859128219301800099880),(1807,136904701427847),(1808,69520355926838725850808488),(1809,1148557007496159389),(1810,136905171460193),(1811,1720444882952806479),(1812,633902378470036933849577357485),(1813,17181909176),(1814,10810269458237556883522),(1815,120960709206212),(1816,77380661294714143345311906),(1817,828761849185149061),(1818,869295895300423853),(1819,1657439569220272176),(1820,9445872506202488479932),(1821,118211795796103),(1822,563003285842878486),(1823,8302025743298712838329),(1824,137454457340082),(1825,120960574963845),(1826,1261055727976554521),(1827,2097401),(1828,136904700715105),(1829,12987079838376353505309),(1830,1535760461839351828),(1831,436899747228958742),(1832,120960574529669),(1833,1148545463832297679),(1834,9334881263145614286996),(1835,1013431976714305617),(1836,1013430876867518624),(1837,9445881514501254799550),(1838,114362497958021),(1839,11363577191111095369757),(1840,8560307171481238175876),(1841,9445872513898734166173),(1842,1148557007965921437),(1843,7564011843719496237213),(1844,1044962121572974728),(1845,17181909173),(1846,462804624196584106184806590227570263031828),(1847,16711491737),(1848,66497856775238581711192197),(1849,38386973832974677473501246),(1850,118211594543254),(1851,1148557009912316094),(1852,117112082899092),(1853,9187347829757370876052),(1854,1441187619047546897),(1855,13208945174268498165830),(1856,17181909223),(1857,77379554490089513994952861),(1858,1013427027905642644),(1859,122060220809351),(1860,122060220833927),(1861,118211594215559),(1862,1148557008368713906),(1863,139645426655299),(1864,139102651064525),(1865,1139528917520195737),(1866,9482495732737499103368),(1867,1044962120297414791),(1868,123709353599124),(1869,1013431976714674336),(1870,120960574726297),(1871,120960574455955),(1872,1324083581899038729),(1873,14295400595),(1874,127006747730084),(1875,1878034033519509524),(1876,1153061706366836926),(1877,127557644714182),(1878,1153060608667254995),(1879,12617996332616565071891),(1880,936857587298803845),(1881,138554371571901),(1882,1139538264241610925),(1883,13577299091389214629929),(1884,1914090322020401200),(1885,954862087519248519),(1886,66498779337645340180627590),(1887,62871706577752443885592712),(1888,108207346826211459544408102),(1889,1004416529646256264),(1890,7933032305682778628231),(1891,193520556802135),(1892,14765711573),(1893,122060489285782),(1894,8560239617486827618436),(1895,8560329682881567031432),(1896,14295441555),(1897,828750302635278471),(1898,101165808427143),(1899,1441187619047702569),(1900,140204713124024),(1901,1148524018992881814),(1902,116011228922006),(1903,1139534415078768836),(1904,1148557009039925461),(1905,1144041311294529686),(1906,7859141737249454194841),(1907,887310291930628229),(1908,968375085223190663),(1909,108312768225431),(1910,2039961),(1911,462804790350056342200316504162916678811652),(1912,828755250907390102),(1913,810740302977540228),(1914,12148088980),(1915,1441220604597878837),(1916,959381083127947397),(1917,58337681405931764137042065),(1918,8707908162161353261224),(1919,15503769769),(1920,4686036005155297280092),(1921,64381498707634834069553192),(1922,15385147560759206117436),(1923,123709689569415),(1924,9445881522748464136354),(1925,77380587633858430155210914),(1926,122060220711065),(1927,1017926228882333860),(1928,16040902799),(1929,1468229559052197894),(1931,4612235510914549817373),(1932,2039989),(1933,572025879065796700),(1934,235846922043400),(1935,117112082825237),(1936,118211594469529),(1937,15385147574503235821645),(1938,1148541614467629209),(1939,138549807710341),(1940,42540468498600943404209442936702910616),(1941,120960574963860),(1942,1860056471401291838),(1943,1261030437329993745),(1944,7932928701997742473351),(1945,950360688592978068),(1946,139103322169557),(1947,1139538264241643693),(1948,14430150804),(1949,127557644738724),(1950,130857454854359),(1951,77077802650529023699435670),(1952,1720497661725851751),(1953,14093884498193163231319),(1954,9482775003198496850098),(1955,14093884498193632993367),(1956,1116978477884252253),(1957,1067480668794552456),(1958,235851754471511),(1959,140204444549313),(1960,228702781145129),(1961,1148554809747972280),(1962,2576128482901765028581510140182532),(1963,70124818809616195329859720),(1964,16712007849),(1965,140204444549345),(1967,193520556744781),(1968,9335178530961348853917),(1969,115461566119435808444997719),(1970,122060220457095),(1971,122060220211335),(1972,127008694296791),(1973,1720444884026613847),(1974,1540281106178916377),(1975,2576128491667288936085707345477676),(1976,11363577188362718978073),(1977,1153060609606779053),(1978,1022438075987951764),(1979,193520556818509),(1980,26296940792502048251895817),(1982,1116979029519540358),(1983,16711999641),(1984,12876304794493026664514),(1985,20605184100368234344513846969725632540),(1986,1540282755446358023),(1987,136904633532440),(1988,8701468188776658409987367395074069),(1989,15973802153),(1991,3579078225700204462100),(1992,14093884489946423287870),(1993,1139547060267884750),(1994,14899929235),(1995,633901773380077451713015414940),(1996,995408230879887496),(1997,959382183109771397),(1998,8560118009301034123397),(1999,1153060608667254963),(2000,7822122094977765023765),(2001,954848886466486293),(2002,8744747577974843482260),(2003,99517547618454),(2004,968389931314954393),(2005,122060220833945),(2006,423386199433093140),(2007,864795044384989340),(2008,14647012045846229434372),(2009,1135034664614199460),(2010,119687567288493311217205314),(2011,9187334327205899813014),(2012,99517748945029),(2013,9408965508355497230498),(2014,1067476821644779680),(2015,936857587298771077),(2016,990909029970133125),(2017,1540300897388216345),(2018,1071984270166999175),(2019,828750302635253896),(2020,1720444885033345086),(2021,38388006954236043810439216),(2022,1544748417559986184),(2023,1720444885033345121),(2024,1860056473481830497),(2025,309517956961044677848063229998),(2026,17181909185),(2027,8486358059002610696360),(2028,7859141725702904152197),(2029,51177427995990032112928328846229807124),(2030,968375085693083784),(2031,7342691439533838475398),(2032,492749102924242514252317917318),(2033,1139534415213011140),(2034,1139534415213011077),(2035,999917327125627030),(2036,423386199433322521),(2037,15089914069593136472110),(2038,572013784034975792),(2039,2150190453584401461496005454520324),(2040,4612122914324849532953),(2041,20771337592410081520240230993746149422),(2042,1319612968828518444),(2043,1711436585126027349),(2044,62870046285209169761992837),(2045,3300654586388159899674493626128887334977028100),(2046,1950163646374445104),(2047,2251609940426824538008949281472556),(2048,11806208970290171781141),(2049,572025878662881333),(2050,7859182271293958594710),(2051,572025879065534512),(2052,129757540286501),(2053,5679337159514763458467752835358745),(2054,1013431976714305681),(2055,14430150749),(2056,123323420671528301392281666),(2057,15089828501747556081668),(2058,517249969098023311461261407400700556984364),(2059,1720444885033345118),(2060,123323420585954960468557890),(2061,3023169),(2062,61147003087371706902721048117766389788),(2063,14905541226988472623148),(2064,945894393560854487196821405758),(2065,129755728085129),(2066,13208422760010325221414),(2067,115465624213968196417077286),(2068,9445872512798215635040),(2069,7859141721854412128389),(2070,871594419770074149619782328340),(2071,102770058298488782395449373),(2072,175926223028241),(2073,1540284404713799702),(2074,10330568516986596392967),(2075,140204712902849),(2076,1148557008301703358),(2077,8296352310013454361379438493581316),(2078,26296940792479508129169412),(2079,5192928284428571861559385548595350),(2080,5152346089627123116296825762914326),(2081,1711473419906539573),(2082,1148524019798188182),(2083,1044962122311188615),(2084,869295895099048086),(2085,99516943638678),(2086,139101174407189),(2087,11363487112520941248532),(2088,1720444882952634415),(2089,1139534963693428900),(2090,841824919413288674461464182788),(2091,9445881522748464136256),(2092,1783483730447704105),(2093,1639378441399410732),(2094,119688268305299409180672066),(2095,98967322140813),(2096,8707881124070914588813),(2097,2150158270771006131757024966680613),(2098,487302628465918862920328353238210247467012),(2099,11363433064927097757716),(2100,1153061709118423233),(2101,9297848146915528573052),(2102,138004548878532),(2103,9335119953376042066052),(2104,13577290084189959888937),(2105,981897982156111924),(2106,89464348038147043567673380),(2107,1135026966690889852),(2108,1135030815786934396),(2109,1035947774888738918),(2110,871541827770201222202708762628),(2111,1062184593820149784537173893124),(2112,9408979012004332454045),(2113,139644487065687),(2114,1914090322020597808),(2115,981897982156013608),(2118,9445872513898734297293),(2119,1153061709319471277),(2120,59243416400319521383055493),(2121,14020088505352482988085),(2122,114859316620739711664037924),(2123,14905446628856040955950),(2124,6198808639032118452264),(2125,8264952076524132671509),(2126,810733705034899477),(2128,17614096554156082120668584884350394414),(2129,12617949353),(2130,463924093772226582),(2131,37782510914158511343714324),(2132,828755250437603476),(2133,77380661434362018630697122),(2134,9408979012007554154658),(2135,2515281263158860604195441513873436),(2136,1117016417277452494),(2137,9482747976646218530880),(2138,9335065917327406284957),(2140,5571340099208631459860),(2141,108864805871752),(2142,77380661420840224095264902),(2143,871567822036807956724491993152),(2144,462835196014521888904536679894824343715846),(2145,8744801638765108428936),(2146,1013431426018943123),(2149,106115691282594),(2150,9371648620262064889941),(2151,628950011304280844876661334037),(2152,13577272069241694453807),(2153,136349106315345),(2154,631424380225577112433927069828),(2155,8265145769249046364316),(2156,58035228558554230237429788),(2157,6641507992001781465140),(2158,106115020120188),(2160,619027450555899340452879679642),(2161,15089819494548301324294),(2162,3911115110478942609412),(2163,1720444884831682607),(2164,119860459266183),(2165,34894767857393082219737992989214444870743651532828),(2166,139653480300713),(2167,13577375654783513796655),(2169,9408979012007553679517),(2170,77378373727303970109759641),(2171,9371990951566763212966),(2172,1116978479696093205),(2173,76170886807767536089759877),(2174,1589831148581290032),(2176,8264843990133075779605),(2178,122406949266701350246432772),(2180,2535563670042060123995713760043033),(2181,1144015472569794708),(2182,140204444229801),(2183,4686035992509906690073),(2185,103672178109383346920153182),(2187,1540340480276619346),(2188,8560325195776425787526),(2189,2150158273491163044391430960373764),(2190,210467942521330384915268796421),(2191,1117010366674706583),(2192,169876224393236),(2193,436896998315204628),(2194,436896998315434009),(2199,1040432680335081608),(2200,2576140874392338474293128824471596),(2201,936862535101046920),(2203,2535563671855448907461402672087084),(2204,136902083084312),(2205,136351455428740),(2206,4686035998007800537108),(2207,314470321433436478679359209476),(2208,193520556802065),(2209,563003285574426644),(2210,4612122915425703338009)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2612989,get4 s2612989 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2612989 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2b7c30984ff1c11 0x185628086149977 0x3c5653585e110b2 0x7c45bf8593117a) (w 0x145487a898f11f6 0x25e45408f5d925a 0x93c46e80a70f92 0x29e10283310012)) (q (w 0x28723e4c5f31f59 0xe5c1908533215e 0x2a4c55e8a6b140a 0x2f844ee87bf0f7a) (w 0x16fc0ad87c902f6 0x264439285150362 0xcc400480a70236 0x44743f94f7b9382))) (q (q (w 0x1efc1938bcf197e 0x2a7c0bd84db0b3a 0x46c0b989910a2a 0x32fa26dc8fb074e) (w 0x3e3655e8a6b2182 0x422e20990899022 0x1a9c226906d0e7d 0x3c2c7058a1ca0db)) (q (w 0x2af45028faf1cbe 0x1efc3de87171526 0x2a7c0bd89dd0b02 0x3dec47d815b0f92) (w 0x24b418c85151382 0x101408d8173040a 0x44941988009014e 0x277254fc009014e)))) (q (q (q (w 0x382e2ea85f3206e 0x14cc039807916dd 0x1f1c0778a6b02f2 0x27bc2ce884d108a) (w 0x56c08d85151086 0x29c4c8800900f3 0x24cc45e90b511f6 0x25e4496835f1c16)) (q (w 0x9e25b7c331153e 0x27027bdc381052a 0x1c5c7944b6f96de 0x12c45e4f2986be) (w 0x24b41af898f03d6 0x284c47d404b8bc2 0x46c2f0815b0096 0x2a7c4bc8b6f0097))) (q (q (w 0xcc40048205014e 0x81604f8272814f 0x426c509c7c911a9 0x271400483191cde) (w 0x29c19887770ed6 0x2dbc3b5908296df 0x2dba841c331014e 0x78e00488cd03c6)) (q (w 0x232c47590bf15e9 0x27bc502885703c6 0x2dbc19880a70ef2 0x2409081032106) (w 0x1aec1708dae83c7 0xe941cc87930fea 0x23345b787cb02be 0x78c0048123021e))))) (q (q (q (q (w 0x2bd673788ca83c7 0xcc4053877903c6 0x1fdc43990ee83c7 0x21e430d8ce109f6) (w 0xe642c78e0910ae 0xfbc7c78d09074a 0x1c9400485150f96 0x23348418b6f0662)) (q (w 0x29c3bc8af503c6 0x39bc47041e38662 0x29c198876b03c6 0x1c2400490831fd2) (w 0x3d7c68189008013 0xf1c3a141e38a96 0x1b6c5ee861a8663 0x2bd61628ab48db7))) (q (q (w 0x2b542a68ccd0a61 0x14543fe8805140a 0x15340a98ca696df 0x2f765028add1452) (w 0x2f22666c92107ed 0x39be38b876309e6 0xda446550839596 0x427e5068e470ef2)) (q (w 0x42d65ce89e71e5d 0x3f5285bc5df1f59 0x3f344f750bf8ef2 0x354e6a9817c9f9b) (w 0x223a860c2cf06a5 0x449484f50c7a0ce 0x437e2ea8faca193 0x43268648a451c8d)))) (q (q (q (w 0x42fc8648e6b12a1 0x1dc27d8d42a1e3 0x376430d8f5f1a02 0x1f1c08c851502fe) (w 0x27bc5028857109a 0xd7486c4d018bbe 0x448c3928103022a 0x42fc8648951213e)) (q (w 0x1b1a522d0f1148a 0xa94117509f859e 0x13242b78894a193 0x1b046678a8b1492) (w 0xfdc5e48de91cde 0x742490c92d1242 0x194c327803d0e76 0x43c61b088dca1b3))) (q (q (w 0x164c85c50f5948a 0x23ec43081212173 0xf441e990cb21ff 0x3ad675a90caa207) (w 0x23ec0f38af3085e 0x1454881892d171a 0x18fc87a892d11ba 0x19f449089dd0bbe)) (q (w 0x3212579ca451392 0x3e5a642c1e7026e 0x41227cbc64f089a 0x1aa41878fb9119e) (w 0x258c1e68c851f2e 0x2374296867d15e6 0x272431f90f5125a 0x10d2579c60f148a)))))) (q (q (q (q (q (w 0x3152642c42f1d6a 0xf4466790cb191e 0x24b433e863f190a 0x2bcc46e89c103ea) (w 0x2bce87a8a451392 0x264c0c6c0970319 0xd4c1a7824b062e 0x323e5ce88bc990b)) (q (w 0x43fa75ac1e719d5 0x270420c83d107a6 0x4d486c4f978ef6 0x216465d50d988aa) (w 0x14bc41b8a6b1452 0x4a40d74cbb8a2a 0x1d140e881cd0e32 0xa9c2238cbb0b02))) (q (q (w 0xa2c3548bf50c9e 0x32141f290cb07ea 0x2e3447d90d9119e 0x3ad47cb863f0cfa) (w 0x24b446e88cd0a2a 0x270465290f51392 0x1c945798a670ef6 0x54c4f54c85948a)) (q (w 0x3e5e49690ca9977 0x14547cb8cbb1bb1 0x19f479b877b1382 0x9243384cbb8c7e) (w 0xc444c9828908e6 0x28040f38aa721b2 0x3cdc65d859311f6 0x258c1e6863f0cfa)))) (q (q (q (w 0x272449688dd190a 0x1dec4e08ca521ea 0x194a124ca4515e6 0x2702579c64f20de) (w 0x24844ee4c8583ea 0x3e5e04589929977 0x41be22a822d0ca5 0x2b6e56d8a9504e1)) (q (w 0x333466786c11bd1 0x440e360866ea1ff 0x441e22a82271d49 0x92652289cf0491) (w 0x21e416b84d91179 0x3ad45ee8435082a 0x1366359892d0a2a 0x1bdc32a8eeb06a1))) (q (q (w 0x1aa412687410de6 0xfd486583f90e46 0x7d476a842f086a 0x24b432c84d91382) (w 0x43c470589cf014e 0xb2436344d991ba 0x10b47378de91c17 0x196426c89dd07f6)) (q (w 0x2eb418144d9a1e2 0x10b4217835303e2 0x4ec46782292196 0x258c4968d3f1a82) (w 0x273c05390f109b2 0x3d7464244d991ba 0x2a046cf8963131e 0x92426c86791296))))) (q (q (q (q (w 0x1366522892d11ba 0x210c297800305b5 0x10ac534858105ae 0x8d41f286e503a2) (w 0x3dac3a581350166 0x229c46790271bf6 0x21245b5911310da 0x29c4a586b313de)) (q (w 0x23ec43c8eb5139e 0x14545ee883716fe 0x106c70390ca8007 0xc0a9819485b7) (w 0x215c5ce88bd013a 0x233428a8eb517ba 0x43c43bd89c111ba 0x2b7451490268007))) (q (q (w 0x23ec42b8c0a94d3 0xc4b183b917ba 0x270446e851521e2 0xbfc64740038ef6) (w 0x229c6fd83e50856 0x3ad45028b6b10ae 0x33aa215c5151382 0x10ac2a6815317ae)) (q (w 0x2a046cf8963155e 0xc33b86791296 0x1dec5338ca51382 0x145446e892d09b2) (w 0xe1248a450e4a 0xc2440389010cc9 0xc84077886d0dda 0x21242ce858b20ce)))) (q (q (q (w 0x210c5b7801f109a 0x32d40a988cf13de 0x17cc5c689c103ea 0x237446685150d66) (w 0x29c4a590f10242 0x42e41a940ef939e 0x17540fa82cf1382 0xfdc81b83fd20ae)) (q (w 0x92487880ef13ba 0x333c46e83d1072e 0xf4c47d8121125a 0x291400183cd12c6) (w 0x28411d8ada81df 0x19dc87a86791296 0x23741e0824901de 0x2914001892d199e))) (q (q (w 0x32945c689c081df 0x23ec4b180ef0ef6 0xf341e98a450a2a 0x2ac05440038006) (w 0x448c4e040a9837e 0x3152077c1ef0157 0x46c3e442498592 0x272465d80030857)) (q (w 0x1e445e44d9948a 0x7bc0fb85f311f6 0xd7c025898f1382 0xc522892d1322) (w 0x13641ab89628097 0x3c44304079948a 0x10bc0778d3f061a 0xc0b98a450a5a))))))) (q (q (q (q (q (q (w 0x19f431f8f372196 0x1e48268a45125a 0x291426c89631392 0x3be1b5823c80f3) (w 0xf341e98b9f0f91 0x27740018079047b 0x2724496807921fe 0x3fa44b14079948a)) (q (w 0x13665228ca50006 0x1364332d04d1f59 0x1e45228003194a 0xc215896280f3) (w 0x160452444d9948a 0x1a9c54548439086 0x17540ad88429503 0x13644ee811b206e))) (q (q (w 0x1366522800312c6 0x13642f986650005 0xfec64d8e209087 0x2702557c357061e) (w 0x93c5574b6f8bc2 0x136442189dd0cb2 0x3bc4b14843948a 0x2914421894b0096)) (q (w 0x12c79489dc8097 0x5cc2a388431296 0x12e522892d0006 0x3294001866509b1) (w 0x12e52280790096 0x1e6025823d0005 0x1e44ee90df206d 0xf341e98003173e)))) (q (q (q (w 0x4152001ca450096 0xc9a025c9190616 0x1f1c722407997c6 0xa244f2910281df) (w 0x13662268b56847b 0xe522800312f1 0xc8a332c0971f2d 0x46c6d0484397fa)) (q (w 0x29165668bfc93cb 0x2abe77e829d0ca1 0x3bca5abc5bf1525 0x223a5ebc1d11ce2) (w 0x177c6d04be3a09e 0xda43824c0b8a2a 0x3c2436083c6990b 0x29ac3dc9054991f))) (q (q (w 0x326e45488a10f8e 0x3c2265dc3410ce5 0xf6c6474ceb8d82 0x1f0636387c0991f) (w 0x39c06f82c70601 0x151c57d8fac8603 0x37a603e8d5495f7 0x3832703c6bb2261)) (q (w 0x41b435384c3174a 0x10dc65f88109c1b 0x31e221bd08b0826 0x3bb44704c798e36) (w 0x5740ab84369c43 0x5ea21bc5150e3e 0x2bec4e24e71a026 0x1b7a57dc7770ed6))))) (q (q (q (q (w 0x1a7c36f4eb5857a 0x1dac57d8e209dd7 0x1c5c3024afb9c8e 0x1a9c2e3873e8c0b) (w 0x391c3b58e209de7 0x298257dcafb0236 0x2e9c48c4f5d8d0e 0x235a5d3c5150872)) (q (w 0x3e5e35886b31c4a 0x409e33c86b32109 0x3d52826ceed118d 0x206417684110f72) (w 0x1dc7e64f558f8e 0xfb4447505782ba 0x212a845c40b209e 0x212e33c823508c6))) (q (q (w 0x1345a787d104b1 0x36ba02ac05700aa 0x46c3e8ceed1f2e 0x46c826800305da) (w 0x355433c84669f2f 0x186c7bc821509f6 0x218c2999055169e 0x351c7aa8841109a)) (q (w 0x163c0ab83a51936 0x415c7c78a19086e 0x2e9c2ef851513ca 0x416c75c4c9b85da) (w 0x36844388ce110ba 0x1e443fb8b531f1e 0x177c392851507da 0xc1cc83a5174e)))) (q (q (q (w 0x326c17687d09d73 0x1acc64e47d18006 0x335c6d04c9b85da 0x3d5675c87f70d72) (w 0x20dc0c08f790a65 0x3de650c85150f7a 0x38245fe83a51721 0x44c475c4e099452)) (q (w 0xfa45d383a5080e 0x4062203c00307da 0xba442c8eb98fee 0xfb420384371f1a) (w 0x55c7bc8e0907d2 0x3e3c50c858f02ba 0x177c001851513ca 0x1f444a3904d174e))) (q (q (w 0x14541d28f54880f 0xfb41f48ba70bbe 0x3bb450944378006 0x1b7425688728fa3) (w 0x101c3e849e59d6e 0x1aec6d744078eee 0x43c0918793212e 0x101a3e8c11b119a)) (q (w 0x3bb484d4a139f2e 0x391c3bb84071426 0x1dc0bf440795f6 0x98433c82389427) (w 0x1f8480f829504b2 0x1044209879307da 0x205c3f5815d02ea 0x3e2408481191a02)))))) (q (q (q (q (q (w 0x177c00182ed0e4a 0x2bee4c08dae9433 0x2e9e3b587c912cd 0x2bee57d8b0b18ad) (w 0x256c00182ed174e 0x2e9e3b589670eee 0x257c5d38a1915f5 0x256c00182ed12a6)) (q (w 0x391c3b589670eee 0x35fa203c407126e 0x18e250cc3db0d52 0x31e43a34afb83d2) (w 0x1f025d3c3c70e86 0xe241ee47c19cde 0x1c5c5498f7307bb 0x38261768dae98f3))) (q (q (w 0x1e8443f904f13c9 0x20f61768841107a 0x27962f785e91cda 0x425a736cf6b1cd9) (w 0x5cc5854f5585c2 0x3e5e2df8ba69ef3 0xe5280cc6c118a9 0x2b2c44a8315034e)) (q (w 0x1d1435486a70512 0x24b480c8ba6a0ab 0x40641e39054a0af 0x160482ac717125a) (w 0x18fc72985e11b42 0x23ec33b86791392 0x258c4a582ed10b6 0x416e20385150006)))) (q (q (q (w 0x2d4e20883eb16a5 0x19f485cce5320a9 0x17846d085810c7e 0x252c176885b11f6) (w 0x101c28a800312c6 0x3ffe35a8ffe90b7 0x2af465f89e11fb5 0x104c4078811140a)) (q (w 0x133a7edc5151f1e 0x171c28590df8172 0x2d4a878c6a7089a 0x2214441881914ea) (w 0x1d147ff869f0dba 0x3f6c1cb83a50732 0x36847c785810b1e 0x416c42d89c90bc2))) (q (q (w 0x258c4c889cf0a2a 0x101c4a5800305da 0x18d4612485b8e2e 0x7a431ac6332052) (w 0x415c63c488391ba 0x22542fc85ab1792 0x18fc33e8e0d1ca6 0x1c5c00184050a2a)) (q (w 0x277442d89c10eda 0x2f825a9c40712c6 0x14540ad8fad215e 0x30943194c798e4a) (w 0x16fc63c88829c1b 0x1db44c889cf0362 0x1ac462648839382 0x3c2411a846302be))))) (q (q (q (q (w 0xe5c42087a117c6 0x1d0c7b985330562 0x14542df8883174e 0x1c5c4968991139e) (w 0xc4e0876d0cf2 0x21047fe8e6e9107 0x16ac2dd8531112a 0x1f02626c76d0b02)) (q (w 0x31343a18faf1e16 0x272444188fb074e 0x216c4e0876d16a6 0x258c49684050a2a) (w 0x1c5c4a5800305da 0x415242dc40713ba 0x18fc33e8e531ad6 0x258c09088fb13ba))) (q (q (w 0x29e42094883880e 0x281453a81e294f3 0x14543f187eb03c7 0xc741724b538bc2) (w 0x203c0f1881685cb 0x17845a982e50826 0x145444189c90cf2 0xc1768991139e)) (q (w 0x216c08781231296 0x18d20f1c40712c6 0x27043b681e90b7e 0x48446e88fb03c6) (w 0x258c4ee885b0236 0x31f464e41e3880e 0x19f41f785df1ce6 0x18d600182ed0c7e)))) (q (q (q (w 0x10dc605858f1fb5 0x177c31a89c91936 0xc1768991139e 0x18d653d8326886f) (w 0x11cc2408f7d031d 0x1d0c3d48d7290b7 0x23740f485bf2052 0x35f441b48839382)) (q (w 0x111c42d85330cda 0x19f431f8af3119e 0xf4607863490b7 0x115409a86530422) (w 0x258c2df81e910b6 0x2e4242dc67d0c7e 0x29ee2058a45948a 0x237442d88fb074e))) (q (q (w 0x14542f987c907de 0x78c21b89c105da 0x101c4b1894b0006 0x1c9428a89e490b7) (w 0x118441e49e58006 0x2814514854b1ed6 0x20f63598679106e 0x16943528c211ed5)) (q (w 0x407c3c8881b10e2 0x8cc12f45a587da 0x123443880710f22 0x152c36e845f0d4a) (w 0x13e43f68b2d10fe 0x30b445488a3114a 0x111c25885a51bf6 0x279441e85330a62)))))))) (q (q (q (q (q (q (q (w 0x14541d383a50732 0x19e400182ed0e4a 0x43ac2a545a58d66 0x422a3c8ca051452) (w 0x12c43c8880f0ffa 0x212c41e85330a62 0xbb4392851513ca 0x1e4635986790006)) (q (w 0x1af635e90630c69 0x1af41f68ad117c5 0x14cc29884b10b16 0x1c9428a884b107a) (w 0xc1768991139e 0x16943c885f30cf2 0x273c21b885b1392 0x78c4b1894b1322))) (q (q (w 0x2dd42a64437880e 0x273c28a87d100aa 0xc18e85df05da 0x78c4a584370f96) (w 0x156203800312c6 0x2f5c04e8bf5007d 0x2bcc46781d1031e 0x18fc33e888321b2)) (q (w 0x7a42df8103072e 0x46c46e80551382 0x258c21b812111f6 0x2ff418f403f880e) (w 0x203c4088a29157a 0x16962f983ef0816 0x3e142a5913f0ea1 0x102c4078a051452)))) (q (q (q (w 0x196401f85f307de 0x252c17689910a2a 0x43c091800303c6 0xfe2038963086e) (w 0x22142ea8e571d6d 0x201c3f187ed14d2 0xbb41d2839905ca 0x327a172c6b30cf2)) (q (w 0xbb44258793203e 0xb942d282130be6 0x16fc0f4803f1392 0x237447d80551382) (w 0x46c0908123021e 0x273c28a81e3086e 0xc17689631322 0x309201fc4071296))) (q (q (w 0x1a9c78587651cde 0x24b4549873f1f5e 0x6ba02ac76d0e2e 0x15f429541e38af6) (w 0x2d941ca80ff81fe 0x133406142e5862a 0x10de18789848187 0x2d8a2bdc30f1f71)) (q (w 0x146c7b6457d8876 0x1af621c88288b4b 0x367a1dec36b0779 0xd7c4c7437186e2) (w 0x1e462f38b9c8e7f 0x119a3e8c59f1505 0xd6411144678872 0x1f8e213880a8447))))) (q (q (q (q (w 0x2402405c68f1fa5 0x1a447ff481b8872 0x20f628d8f8e9053 0x4072425c76f1e51) (w 0x15f4777485b99e6 0x220e1da8b0490e3 0x3a02480c15b1c9d 0x56c38f49858eee)) (q (w 0x205c1f28410931f 0x2a0e1ae8ed893cb 0x101a582c5151b41 0x445c3364b639e32) (w 0x2f5e6298b6296eb 0x3d6a5f1c46d091d 0x1f3a605c8e114de 0x2ac46e4c0f8be6))) (q (q (w 0x1f244ee40ab97ae 0x308637b83548f93 0x2e9a3e4cbd70f91 0x16045e484db0802) (w 0x2f842ea85eb0be2 0x1f243b6815b1f5a 0x273c001892d0a2a 0x2f5c4b188dd0156)) (q (w 0x16043c28b5c8157 0x34241cb8399074a 0x273c4e087cb19fa 0x27741f785f3080a) (w 0x136e5eb89630006 0x2dc47788ee31629 0x136c4ee800306ca 0x2f5c055803f12c6)))) (q (q (q (w 0x28417a8a5a89b7 0xc4e78a9f0cee 0x2ac4e0836505eb 0x136c5eb803f12c6) (w 0x3b3c85e84928bd7 0x3aec11080550c52 0x42a4140903f1de2 0x19dc49680a1223e)) (q (w 0x17ac1b2876d0e2e 0xfc0558a9f09b6 0x2f5c4e7852d0a8e 0x36c202ac003080a) (w 0x1acc35e40ab80e2 0x19f45ba42818d72 0x203c4e48a050c7e 0x327420886b10d66))) (q (q (w 0x1c94111894b05da 0x1544ee83ef0a2a 0x27742f9800317ae 0x140c008422397ae) (w 0xf5c5ac44db8a12 0x23741ad8fa7196e 0x2f5c496830f02b6 0x17ae0a9822300aa)) (q (w 0x42e2314c3e51cf9 0x448c46e47c98c7e 0xee46c34a5b97ae 0x17ac02a851514b6) (w 0x3eb446e45eb97ae 0x8a465b4a5b97ae 0x15ec66088cf0666 0x2f5c4968a5b06b6)))))) (q (q (q (q (q (w 0x88c3b68055061e 0x2b2c1eb908e8667 0xccc2ea87650802 0x24b42f589c10eda) (w 0x2f5c111871700aa 0x88e55e884280ab 0x88a199c2150645 0x88e40788111452)) (q (w 0x121c22a889f0329 0x1d043798bf50caa 0xfd486587230d52 0x121e1b08435085e) (w 0x174a2f5c7a91c19 0x17ac7c988438bfe 0x17ae4e0876d2052 0x239a522ca450819))) (q (q (w 0x45447688f71a02 0x40c5638725219e 0x177c2c98dd894b7 0x145452d88e11182) (w 0x54c8808103158e 0x40c1ae8ac70806 0x1542038003080a 0x1a1c24844079dda)) (q (w 0x1c541dd4a5b88aa 0x104420682d905c6 0x3e2440b88a707de 0x1c9446e811b022a) (w 0x177c4a589cf00aa 0x357c20743bb8006 0x15c3c983ef07e2 0x1e746ec88191452)))) (q (q (q (w 0x164c1cb886310ae 0xcd408f810d1c96 0xd6c1dc830f11f6 0x273c02a81030a2a) (w 0xfc00185df1322 0x252c4e089dd0776 0x3d3440b410d880e 0xee6541803e823f)) (q (w 0x19f480c43bb821a 0x2b2c31f82e50512 0x163c68b8d4287e3 0x24045a990a50b06) (w 0x42408c851502b6 0x151c1f889c90cf2 0x1c5c02a852d0e4a 0xf644968991139e))) (q (q (w 0xf6469982110452 0x15408188dd21f2 0xeec4a5810d007e 0x140439b903087e3) (w 0x15ec5f590d4880f 0x1cde496835b061e 0xfc02a810307e2 0x36fa1ddc3bb021a)) (q (w 0xfc631f867b0d7e 0x4341dd83b91381 0x231c08a88e6821b 0xee635d8c9c822b) (w 0x1c2c4ee815b165d 0x258c1ec8ab316ae 0x43e408d85bf0006 0x43402a851511ba))))) (q (q (q (q (w 0x3e9c1eb43bb96c6 0xc3c2bd8335119e 0x24b402a810306b6 0xeee01f8b630776) (w 0xfbc208878913dd 0x277446e815b0be6 0x1dec4bc82ed0eda 0x2d8c08683bb1296)) (q (w 0x1e768128a108f13 0xd6c2bd88cf0805 0x1db402a81030f12 0x2d8c08683bb0ef6) (w 0x23421f403f807e 0x381449482c308aa 0x23741b2803e821b 0x1544b183bb8236))) (q (q (w 0x273c0d0478997ae 0x27742ef811b11ba 0xbd44e041a19382 0xfc02a811b11ba) (w 0xbd65eb896317ae 0x1e2417a81a12081 0xfc001805512c6 0xe5eb89c1139e)) (q (w 0xc0d0c359007d 0x24b402a8103021a 0x273c01f80a70cee 0x42001c00317ae) (w 0xb843fb40a78d5a 0xeec02a410d85d2 0x23ec0f48ae517ae 0xc08d88dd0242)))) (q (q (q (w 0x258c02a8103007e 0x6860d0800397ae 0xfc02a81031ca9 0x43e20d0c1a10006) (w 0x15400181a106e2 0xe5eb892d007e 0x110201fc6fb069d 0xf943a8405588e6)) (q (w 0x19cc37d86b106aa 0x153422f81530ce2 0x177c5028a29169e 0xbd637987428343) (w 0xd3437d83150479 0x43b211ec2431596 0x56c50d435985a2 0x32ec7374371949a))) (q (q (w 0x16cc4d286bf08d6 0x1c0c38b86070e86 0x181e50d817a8777 0xc8a111c2230821) (w 0x1e2618581572242 0x407c84b8ad1209d 0x1e24111879307da 0x88e03d80770bbe)) (q (w 0xee680f83b90fe9 0x181e28e81570c0d 0x407c1dc839914f5 0x1ec11182130f26) (w 0x177c30382ed00ee 0xe641d283b88447 0x27de4fb817a9253 0x1fbc78985670a95))))))) (q (q (q (q (q (q (w 0x3d5449448099012 0x159c0ae854c9253 0x2ab22b3c7ef1012 0x104464e880f0502) (w 0x1ba487342818bbe 0x286e4c2899e9013 0x10470d4a83934e 0x193c579873b153f)) (q (w 0x2ab62288b190e02 0xe5c1d383bb11dd 0x19ec001898f0ed6 0x413c7b58eb88777) (w 0x1f1c55e8a2910c6 0xfa41f687bf0f7a 0x177c1118c9d0302 0xbb41dd89ab0447))) (q (q (w 0xc556897f1346 0x3894358867b0c7e 0x88e17682228777 0x19ec31f8aad1505) (w 0xeee00183bb131f 0x2d94541c5211129 0xa24235871b1567 0x13644968c550cda)) (q (w 0x11443278b190552 0xa22563c67d0c7e 0x1c5c80c8e531566 0x2b1c358822313ba) (w 0x114458c864f0552 0x273c31f867d09b2 0xc4d3892d1322 0x2bcc0208dc89567)))) (q (q (q (w 0x18fc33e84511632 0x269c55989c115a3 0x421a1ddc3bb0006 0x2ab2559c5af0b82) (w 0x252c49f8ae58cf6 0xeee31f80030776 0xeec4b18ae512ad 0x23421ddc63f0006)) (q (w 0x18fc1dd88dd15ca 0x20b44b643bb8006 0x2b9687e861a905b 0x1e845148b610645) (w 0x2ada58ac86310ae 0x39ba597c1310a46 0xd8c6e14b5387f6 0x2d664f3817a96af))) (q (q (w 0x17840ad8b5d8c36 0x18fc556882c96c3 0x2d8e1dd80030cf6 0x29225b8c7ad0fe9) (w 0xb4c34c4b75a1fe 0x186c27c848f01be 0x84401b803d162a 0x2b1c58c8af30d62)) (q (w 0x18fc4b1867d08a2 0x24943a142d393ba 0x2184763841f0b02 0x10461b8b152196) (w 0x193c35882110552 0x2b1c58c82d315e6 0x42d445e867d08a2 0x151c31f892113ba))))) (q (q (q (q (w 0x258c00189a7125a 0x107e2f088dd1296 0x193c1548c3710c1 0x2c64214841d15e6) (w 0x18fc169867d08a2 0x1dbc00189a70a8e 0x252c65290b5117a 0x23741dd8979083e)) (q (w 0x10465c42d396c6 0x19f42288b1915e6 0x2c7a1ddc63f0b8a 0x2b444d3441f88ba) (w 0x2d8c16989c10006 0x24864f38ec685a7 0x244e38b89131449 0x186a492c79719c1))) (q (q (w 0x10ec5a74905920a 0x137435e443b8872 0x10347aa8410944b 0x2c62568d01f158f) (w 0x432a58ac63f0cfa 0x2bd421a4b1f8d52 0x17cc6ea4435885e 0x1a0c6044af5908e)) (q (w 0x2486490817a969f 0x3382341c6831eb1 0x28144864b638ad2 0xb4c0ad817b0f7a) (w 0x16bc2e08894921b 0xc8437783709793 0xb16162828897af 0xb4c48686831381)))) (q (q (q (w 0x28a43588a84921b 0x117c42b8673140a 0x2fd62ef8bf70c36 0x1252604c777169d) (w 0x2af45eb4c258a12 0x27725ebc17b0f7e 0x1d0c549870b108e 0x211e00189a70b6e)) (q (w 0x1c5c3b285d517ad 0x2a446b389dd07ca 0x28a440b8847072e 0x56c52687bd0f8a) (w 0x211e604896312f2 0x1ef2549c3ef1489 0x17cc52683711e5a 0x211c3b689dd07de))) (q (q (w 0xb4c4868c0912f2 0x211e3bc8b4e86e3 0x140445e89f11ead 0x151c42589dd17ea) (w 0x24b4121835f049e 0x27c56d484b908e 0x212c1e983c103f6 0x24b4121835f0e7e)) (q (w 0x27c2425c8471382 0x1f8c5fa82710a02 0x93c392884b14ce 0x24b4121835f080a) (w 0x56c33f88471382 0x243c64c86988fc7 0x1d0c17a86f70cde 0x17c89d42f58486)))))) (q (q (q (q (q (w 0x2b6c564834d1f3a 0xf0466784170842 0x2dd4121835f05ea 0x24b43bd873f0b6e) (w 0x269c3f1867f108e 0xb4c1b88003108e 0xdc6174901e85eb 0x20d21e0c5811d8d)) (q (w 0x3032423c63f044e 0xf943588673141e 0x68437389f30e96 0x6865148a050bbe) (w 0x1fd21acc3591f15 0x104a425c39b0756 0x425a1b8c40d06e2 0x9d6568837104ea))) (q (q (w 0x19fc0d0490d8f26 0xc2419049f38486 0xbd434188dc941f 0x398c0a442d385a6) (w 0x2ca42a286f50a46 0xbd6228877b0b6e 0x264a568c13110a9 0xa342094adb8262)) (q (w 0xcc25a7c3a5064e 0x40c70d43318b8a 0x27042db8bf585a6 0x5c00d843e9813) (w 0x303622e8457094a 0x41c08b80771219 0xc60489a6985b 0x2dac4538f629813)))) (q (q (q (w 0x9d427d87ef0ace 0x215c30b8f770c36 0x26444bc89f3101e 0x30242ef8659139e) (w 0x9d4882817e8acf 0x45c40787bd185a 0x56c57a49f3820e 0x252c4f98a051452)) (q (w 0x159c4e7899112f2 0x574486456785a6 0x1d0a486c107022e 0x28861e985c51442) (w 0x3caa21ac1ef0869 0x288447d4af58a26 0x44c0818003134e 0x1532510c56705a6))) (q (q (w 0xc4d385c515ea 0x1ecc4314af5940a 0x7ac1dd4c0981b2 0x2bd43de8bb9117a) (w 0xf4c3f1894b02b6 0x1dec4d388fb194a 0x44c2b384051442 0xeee16981030006)) (q (w 0x154454280771449 0x574509456782fe 0xeee1dd89628fc7 0x10d2509c5b71c35) (w 0xeea21ac3d30ef6 0x400413046838d06 0x1f0c3e287e9102e 0xc4c74a2182fe))))) (q (q (q (q (w 0x28824c7c6830776 0x1f1440b8c2d05da 0x351c08381170ace 0x177c2a884391452) (w 0x39245424a25940a 0x56c5148a050bbe 0x1484252844095eb 0x11cc229844b0a46)) (q (w 0x124c24a853f08d6 0x160427c8c2d8d02 0x5fc30b861b00e2 0x177c42b87bd0206) (w 0x82c2214af595ea 0x1be429186711906 0x14fc2a280390902 0x2bd201cc681185a))) (q (q (w 0x263c1dd82d302b6 0x263e0018a1a8903 0x159c54286cf1b19 0x177c0838117144a) (w 0x962367ca29140a 0x204c80f8b410426 0x5d448687930502 0x68411886cf02ba)) (q (w 0xbb44c789f30d02 0x25fc08381170cb2 0x5d6001893f1346 0x12040ba86811059) (w 0x1a0c16983bb0006 0x764274907282eb 0xe437c85210896 0x256c55b85450d02)))) (q (q (q (w 0x23a44ab85c5130a 0x110a0d0c1030006 0x1be4291847f208e 0x151429f803908a6) (w 0x57467a40398d02 0x281451483b90ace 0x215c1d5839b0f8e 0x160430b8a7710c6)) (q (w 0x24dc4a882ed0072 0x1a043808c530ef2 0x19640d081050222 0x177c483895312be) (w 0xc4ab898512b6 0xfa46af41a18206 0xeea140c413081a 0x5d60ba82d30342))) (q (q (w 0x2fd20d0ca1311e5 0x33ac19843bb8b8a 0xcc638b85c51226 0x682240ca9b0035) (w 0xb4c08181130776 0x27720d0c003134e 0x44c47d43bb82ea 0x1d6c61b83548acf)) (q (w 0x243c33784730882 0x2adc37e86f90a46 0x24b419882430d0a 0x425c03b87928663) (w 0x1044209817f07d6 0x1f22341c8190f8e 0x1af403b8a210cee 0x218c4fe8a1f09f6))))))))) (q (q (q (q (q (q (q (q (w 0xbb40ad8683109a 0x19642a383311296 0x171408381170206 0x388c4bc8991139e) (w 0x6841dd82d30ace 0xe40d0c003134e 0x23fc2e289350206 0xcc6169811302ea)) (q (w 0x3a021ddcd8d02fd 0x68419885678ed6 0x183c64786048663 0x1dac48b85471436) (w 0x26ac169811311de 0xcc400181a102ea 0xcc637c84d88343 0x259a302c1a112c5))) (q (q (w 0x68430281750ace 0x181610987f082eb 0x492341c51b0a99 0x496466878b0f6e) (w 0x29da342c17511b9 0x231c46082ed074e 0xe47ac85810b8a 0x1a044c288d5118a)) (q (w 0x232474087791196 0x1a144c288d50bbe 0xb4c081800311a2 0x1a1201cc17511c2) (w 0x22ba01cc0390ace 0x97a0bac2ed05e2 0x13a400b42d385de 0x432c43044bb8976)))) (q (q (q (w 0x98458983268acf 0x64403881030d0b 0x148429e46bd832a 0x39ba3dbc5af0d9f) (w 0x1bf41a647c9999a 0x110c0a48542905b 0x129400d8011002e 0x28722a1c6a7181a)) (q (w 0x602430c7bd140a 0x1714731407980f2 0x243637a853c915f 0x18ba487c1f513e9) (w 0x148459449178a06 0x27ce0788148931f 0x286e59489171505 0x288a510c6f51dbd))) (q (q (w 0x336c3db4a238b6e 0x191c5104a258e32 0x191e2db8e390e86 0x30342a18ead1dbd) (w 0x129422145438b6e 0x1bd477980171443 0x150c76f8b2f1ca2 0x81a2a1c5b7181a)) (q (w 0x165c30e46478c8e 0x2bd616c84109507 0x1b9c5ee4b1387da 0xbbc6ca4bdd984e) (w 0xd325fac69f0a02 0x24343a14c2d8496 0x31362368490921b 0x169a541c4ff1505))))) (q (q (q (q (w 0x1ec80945a79f02 0x31f603d8cee98f3 0x2412647c07b16f5 0x104a482ca29140a) (w 0x1232171c3ab05c6 0x15c2334c9ba1d2 0x125202bc54b0a9a 0x4e42a244678cfa)) (q (w 0x142c2829086994b 0x32ee37c86549973 0x186c30b858719c1 0x33ae3598f6a99b7) (w 0x1144050868b0929 0x45c083879699df 0x2f765148bdc99fb 0x34063458451091d))) (q (q (w 0x2c62161c68b0585 0x1542484d178d16 0x211c0508ed108a2 0x2a2202acb150412) (w 0x139423e80170662 0x28467787b70922 0x44221433188a2 0x350e0a99032908f)) (q (w 0x3b326b9c1f30c61 0x18c2454d7d827a 0x105c6dd4d87892a 0x10326c6c6fd199e) (w 0x41c3034d9f874e 0x57423185509b63 0x147628e8eae9b77 0x2c8a6eac1ed2019)))) (q (q (q (w 0x1ed2591c15d08c6 0xfd427147b585de 0x3816262874489c7 0x3836116845d0ca9) (w 0x336a724c3ef13b9 0x13bc3634e4b8f2e 0x1584167866b1ca7 0x1d943b386f51842)) (q (w 0x39560b58a7e8cd7 0x1bd472bc5fd0ab1 0x2e4c4e94e639892 0x2e4e34a868f0ed6) (w 0x40aa739c3631ba1 0x32643634ead812e 0x2fbc3248d7e9d5f 0x273a5d9cbb31982))) (q (q (w 0x6c4064cc1941a 0x391a6bfc0170022 0x251c4af89751726 0x273c1b3835d06c6) (w 0x273a660ccc113ae 0x17543a84eb99dda 0x3b3e1a98fe707ca 0x2032777c7771c8d)) (q (w 0x369c2348f951b36 0x2a42785c5030d0e 0x37041d4889b1032 0x3c2e78589ce9e27) (w 0x19b2794c3631875 0x3c2c4d84f2d8cf6 0x2f541d4895e9e17 0xfbc5cb4f4d872e)))))) (q (q (q (q (q (w 0x274c34a868f1e9a 0x2e5c7948974972f 0x1d345158dc0972f 0xd544af897507ca) (w 0x3f9c37e835d06c6 0x20340b78f651d0e 0x3e5434886950d1e 0x33044e789d3172e)) (q (w 0x16ec6bf4a2b9362 0x42346bf4b978b56 0x15626bfc6f50a4a 0x18bc3808d7f0906) (w 0x28ac5cb89cf0eee 0x3272515c9b11e16 0x25d44a383ef05da 0x1a446e18fd506ce))) (q (q (w 0x25d25cbc9cf0eee 0x39ac4af8f131faa 0x2e5c4e986950d1e 0x2a9c552880c9aff) (w 0x3d344af88f7061e 0x2a446e08397075e 0x251c40c8a0706ce 0x1d4417688a91142)) (q (w 0x1df44ba83ef193a 0x35fc34886950d1e 0x17544e78b9713a6 0x28ae4d88cc11456) (w 0x14c2553cf19139d 0x19e454e4b979636 0x251c4ba8d7f85da 0x1a3c506836706c6)))) (q (q (q (w 0x271c22f86930d22 0x2754721469188de 0x27a445089a3140e 0x20340a985d51a8e) (w 0x1a3c6b1855d0ab2 0x1a4e3488c430d2a 0x268c08d8591171d 0x1a3c34985130a3e)) (q (w 0x2fe481646938d2a 0x144c28f89a30236 0x228453588a90f8e 0x5ea34ac8a714ea) (w 0x139c7df49d58236 0x114c3db80110a82 0x54c4ea89a31d22 0x358c2ae8559101a))) (q (q (w 0x351c45487c70d2a 0x179c621869313a6 0x2a9c4af89cf0d22 0x3ae446c8a2b137a) (w 0x1862348c9b11982 0x1862349c7f719c2 0x1a7c6e046958bca 0x41742c68124954f)) (q (w 0x496466883f179e 0x2fe62a28d7d0a79 0x33060908e4d19a1 0x6a2668c76d1b49) (w 0x1d0c07c838b0382 0x14842d58b288353 0x406c36f41c1934e 0x2b8c0d4855a9afb))))) (q (q (q (q (w 0x1c6472389b50a4a 0x6a600185ab0c66 0x6a60d48e470381 0x706377830b1f19) (w 0xd52571cb71015d 0x17dc0d44b7180da 0x2562726c77b1b4b 0x2afa75cc9570006)) (q (w 0x54c1a68177060e 0x26d255fc567048e 0x39367268f0ba17e 0x3934001898f134d) (w 0x41a24c7d0bf0b56 0x42fc4d34e4d8bf2 0x38e4326890c9e9b 0x16dc3bd8d41079a))) (q (q (w 0x140c2768fc08c9b 0x16dc3bd8a1b05ea 0x1dec32685430932 0x10b217acb57131e) (w 0xbd47a64543952a 0x19365d6834c85eb 0x8a4865842d0606 0x350418783cd0ef6)) (q (w 0x1c9486e83571266 0x24ce2348558921b 0x147c7f281491119 0x245e2fd89169437) (w 0x3324186816d2091 0x6b2186c35f061e 0x5b41a7810107ea 0x1d1a0d6c3170a4e)))) (q (q (q (w 0x15743108441014e 0x1cfc4c78a330ab6 0x1bd46ef40a78ef6 0xd3c8248417014e) (w 0xbcc0d6873f154a 0x29e4c7835f0ef6 0xd7c20b8ac9199d 0xfd4312855a87eb)) (q (w 0x1cfc05386f70dfa 0xd1c2a140a78ef6 0x2a521a3c35f062a 0x1d0458f842d072a) (w 0x263c17981ab06be 0xaba0d5c77b068e 0x1564220821f0066 0x378437a86210e72))) (q (q (w 0x2a5421690cb0696 0x1cfc1af81ab0e36 0xd7c0d6816f0ef6 0x29c4c7877b05e6) (w 0x13c427782d48067 0x18842ac84410022 0x12fc00841ab8b76 0xb562ac862f09ca)) (q (w 0xb542fd86a70021 0x127c24d889485ab 0x3e7c0d58dc305aa 0x363411d834d0356) (w 0xcc20b8421199e 0x5340d680a702de 0x1dec179873f061a 0xd7c17a852d131e))))))) (q (q (q (q (q (q (w 0xce1af8dc3125a 0xc4da877b0e11 0x3782019c03305ea 0xa9c77e40a78ef6) (w 0xc78541ab8ca2 0x1f40be41ad85ea 0xb563bd8f96854f 0xfe466780a72195)) (q (w 0xbce2fd8932814f 0x19544b18211175d 0x1aa43a086f3121a 0x29c2c08c77088e) (w 0x6043df8abd14d6 0x1dec7ea82d521f2 0x333c865803305ea 0xbca053c07d07f2))) (q (q (w 0x1efc53585310a26 0x1f42c08f930302 0x38fc44a42d58236 0xe5c3a3830d8d4e) (w 0x1dec08d8abd0642 0x8441868ce8868f 0x1bbc29984470f6a 0x46c53587e9068e)) (q (w 0x602186c2d50ef6 0x1f44c7830d0f86 0x2d5c1ab89630236 0x46c5d182f5035a) (w 0x1f417a835712c6 0x2ad2186cb57117a 0x1d0c21686f70c9a 0x272411a82d2868f)))) (q (q (q (w 0xc5158abf218e 0x29c5ab899105ea 0x1f0c3f487bf157a 0xb4e158807d0302) (w 0x333c16983cd12c5 0x43e41a3839707a2 0xbd43bd843511f6 0x258a053c0a716ae)) (q (w 0xc3405382d5121a 0x2d5c45e803305ea 0x1dec31c40a7835a 0x29c4c78a8703ee) (w 0x18da169cb57125a 0x2a1c1698f930bf6 0x263c3bd80a703ee 0x252c0d68b57125a))) (q (q (w 0x2252019cb570066 0x19dc3bd906d122e 0x7de6cd8442814f 0x11a41798da71f2a) (w 0x3e4c169c5fb0a06 0x24b433b898f014e 0x6b45ab88dd0066 0x29e2fd85d28067)) (q (w 0x3d320d6cc691235 0x5ac4da42d58b6e 0x1dec2438ccf196a 0xcc0fa8361000e) (w 0xb5400181ad0006 0x26ca0d6c03306c2 0x3b7c4d280031e42 0x4421f84410886))))) (q (q (q (q (w 0x6b43d484a50036 0x263c3bd8ed518ca 0xce019836103ea 0x6b64d980031349) (w 0xb562ac86f90ce9 0x194c17ac6f90ab1 0x1d421a3c037061b 0x14da1cac5e30d72)) (q (w 0x1f1c08c8181004e 0xfd642c8a6b10c6 0x105e228868b0cad 0x108635f84750cd9) (w 0x10d60b7816d087d 0x121e0bf802302f5 0x1e122a1c5fd2071 0x174e3a387450e2e))) (q (q (w 0x14f2310c63f1e59 0x39e2312cc0d0b6a 0x9c2be464d8dfa 0x60429b8531009a) (w 0x5b4080473982f6 0x1562080c527062e 0x1a9239fc4410886 0x203a486c7f710ea)) (q (w 0xe9c3e549339ae2 0x28ae33d8652931f 0x1c46388870f1015 0x5c254ac2ed1965) (w 0x2a9c32b417181e2 0xc9c19082110dd2 0x40241934aa58752 0x82c1078670954f)))) (q (q (q (w 0x2b2648d846f157f 0x2c7e301860120e5 0x24b25abc76b0f81 0x35125d1c8c51dda) (w 0x115c3574baf8bfa 0x32ce1d48ed698ef 0x3cfa65ac5bd1d35 0x2742664c4f109ee)) (q (w 0x16d463149d1821e 0x231677688c498c7 0x1abc107820913b1 0xd8463449d98ca2) (w 0x82413e89d898d3 0x356c232420f841e 0x2446493891108cb 0x249e32f8db50cb9))) (q (q (w 0x5400c800f1325 0x33a6343820e93b3 0x9bc1f1809f0609 0xf8e59389d8860b) (w 0xc126a2cce913b1 0xa0c105820904fa 0xc161768d5484fb 0x2b2634080391591)) (q (w 0x27646add0bf19d1 0x9b404f801c9ae3 0x3c00c82d705e2 0x1a341058209002a) (w 0x764ec82ed1206 0x276434083e31591 0x3d744ec43e382e6 0x13fc02c89108d1b)))))) (q (q (q (q (q (w 0x3e44370865d0cbe 0xe5450886b30dca 0x20c4346893515be 0x28a456e8d4507c6) (w 0x104440a887f101e 0x3c00c8825003a 0x24d200ecd71002a 0x741f28b5707de)) (q (w 0x35c44128d4507c6 0xa0c00a800f0032 0x764ec88c513b2 0x7433b836704f9) (w 0x83a13ec9d9080a 0x207c33c892307c6 0x54007801904fa 0x7433b89d9118a))) (q (q (w 0x746ad890a803b 0x17f44b0401d93b2 0x19bc7ad8698841f 0x18e213ec67b186a) (w 0x247a141ce110386 0x76674801d1dde 0x104a1cac3ef1421 0xfec3b343e385e2)) (q (w 0x20962d48b288d1b 0x64007801d1325 0x19d4418400f802a 0x762c4872e802b) (w 0x3c22084431cad 0x157419f8ed88ceb 0x110c22084450dfe 0x23164c98717001e)))) (q (q (q (w 0x1104735830f0ead 0x128c24f88950886 0x20823abc00f0936 0x20cc2c88d671e3e) (w 0x17540a9816b0c2e 0x205c53a85590aba 0x1d5c42a83a9081a 0x26fc2218441087e)) (q (w 0x127c46288270cea 0x2316007849b0946 0xc7a485cd031b15 0x1f1c3d084870432) (w 0xbb443186e90fb6 0x29dc30b8b470566 0x14f2488c3a9132e 0x10fc40689110b02))) (q (q (w 0x3fc4410800f0886 0x17540a9816b1066 0x110c22085590aba 0x126c24f8675137e) (w 0x2154462800f0946 0x3b644c946758eae 0x110c22286ff067e 0x19d44138717001e)) (q (w 0x3c22184410aba 0x20c43588620867f 0x1826304873e8c43 0x3c24f84a30c1e) (w 0x1acc00a4675867e 0x207c1768c9d0d62 0x370c3bb8709068a 0xcfc41583ef088a))))) (q (q (q (q (w 0x110c2ac85d50aba 0x327200ac00f0882 0x11041768aeb0c42 0x314c40f4621801e) (w 0x175400a88270c42 0xfbc33a89bf0ab2 0x126c24f84410946 0xcfc415800f0886)) (q (w 0x4643c940159326 0xb3c364433f8212 0x1822310c6710cda 0x544bb83631876) (w 0x3c251849b093e 0x126c24f88950e92 0x25da304c00f0946 0x128c24f80151ba2))) (q (q (w 0x3c304882b0936 0x127c00a897706c6 0x264c007849b0946 0x19d63438b3c8c13) (w 0x10fc2518445112a 0x3c24d8709893e 0x16e429e473f8e4a 0x111439286748eaf)) (q (w 0x2036007843f0936 0x2034413868715e5 0x93c18c843f088a 0xf04795480d801e) (w 0x203640689928783 0x14f2415c1570101 0x20c60078443087e 0x122c248809f0a21)))) (q (q (q (w 0x127c220843f0d16 0x203440f800f0936 0x52405090ba9067 0x10fc2a088330b72) (w 0x207c18c84430882 0x20360078831101a 0x182440681ad0e11 0x3c24f849b0946)) (q (w 0x13ec2eb911a8e13 0x20c618786fe901b 0x14f41878b0d1cd5 0x1cfc41381ad112a) (w 0x1824221843f088a 0x3c24d849f0946 0x324a0d6c70910aa 0x17dc743449b853a))) (q (q (w 0x1c260fa8a5c8947 0x6a239fc6e70a9d 0x2c2459e48338eda 0x123a488c48b118b) (w 0xaa425f822f006e 0x38124bbcb3d0c9e 0x15024ecc6f30986 0x1a463d4a5d827a)) (q (w 0x2b2618783570d96 0x2b9a56fc13f0669 0x29ac55e8e5f0242 0x2c2600881ac95cf) (w 0x2c362848f070036 0x18cc3d486390bf2 0x2c445904b578ee2 0x33a61d78c938e66)))))))) (q (q (q (q (q (q (w 0xc9437486ef1291 0x281c84a48019002 0xed46604949957a 0x35162c889de9983) (w 0x9826adc64b0e0d 0x165430e4c05980a 0x1c1c34389dc9ae3 0x2ca25dac9dd176a)) (q (w 0x10434384511d9a 0x3ca44be4d8b9c36 0x30563438c149b1b 0x2c844a74dd192fa) (w 0x8441938abd1022 0x238447f8113074e 0xea44a48f509bc3 0x37446f085c513be))) (q (q (w 0x27742c0894f0422 0x37862288ecc9ba3 0x277418c8dd11b15 0x39c27580dc9ba3) (w 0x252442c4e0583d6 0x38fe17b8a4a9c73 0x2c8272bc3791419 0x171447f83a7023e)) (q (w 0x1604307897d0f06 0x150428f87051372 0x1c1609e8045153e 0x316a6f0cde115f9) (w 0x98c63786fd1ba6 0x1c1462b89351576 0x3d42382c94f1cae 0xe9c49ac327157a)))) (q (q (q (w 0x253c081813911fe 0x395c108870512fa 0x32c454f470586d2 0x3b72637c13d006e) (w 0x1af4315853d1866 0xbb4637822f1576 0x277c33b864b0752 0x1c642826306d2)) (q (w 0x25f44a783190422 0x374438289c51cae 0x147c2a0400793ba 0x11402085408d7b) (w 0x314c00347058a3e 0x1e4d589dd176a 0x2aee82483150511 0x15625dacec30abd))) (q (q (w 0x157a619c66d09e6 0x42637c4ef09e6 0x30f2658c5c30b62 0xed41934c3d88ea) (w 0x15d40d74dd18226 0x148c6ce457583a2 0xedc35187329b3b 0x72c56281d0876f)) (q (w 0x2b161b08f308397 0x2a926e9c5f71d95 0x18fc5154e57940e 0x29762298a5c9457) (w 0x194a74dc13911fd 0x11443438afd0df2 0x3b5e2dc86309d87 0x1cc637486ef0e61))))) (q (q (q (q (w 0x1102333c63f0ccd 0x11f276ec04101ea 0x119e005809708ce 0x3c2e4bd8a471fa9) (w 0x3d6a78fc9891925 0xacc57a4f2d8d0e 0x35441498d250fe2 0x216440c87c7140e)) (q (w 0x254c2ea8d8510c6 0x104257ac59112be 0x12842e74f318566 0x1a1c7554f3f8932) (w 0x35de2ef8d769d57 0x3d36237803912b1 0x35666ac84690021 0x13a403480fd03ed))) (q (q (w 0x30d43108c6f1866 0x1a62378e250c7e 0x7de52c86d91939 0x15bc27384bd20e5) (w 0x30d60788f389867 0x285a742c4571d09 0x63a50bc49d0b7a 0x30e43b14f51826a)) (q (w 0x3d561758ce49873 0x1e6a7abc4bd0929 0x1e6e04b85052266 0x24da7b1cf5d12c9) (w 0xd143394f6598a6 0x3d927b6cdaf0d62 0x1a44c08c9d05da 0x3ae448383ef0d0e)))) (q (q (q (w 0x259c2f389650a5a 0x42fc4b240699ec6 0x260403489509303 0x117c56c835480d3) (w 0x260632f865d0462 0x1a456cceef12b5 0x3db469b406992ca 0x1a047a6895912b6)) (q (w 0x259c4b28039130a 0x1a603489571ec6 0x1a44ae8dfd15b1 0xfbc208880f1452) (w 0x3d8c4b3896505da 0xd8c7768951126e 0x522034cc53141a 0x28a41ca49858016))) (q (q (w 0x2b662cf8ce8872b 0x1a0431f82d30c41 0x338a7a6c90708de 0xbb48034ce387de) (w 0x3d8e49b895d00d2 0x10b2582c5911609 0x2402216c7631c16 0x10c2705c5150b22)) (q (w 0x349c4ab44319496 0x3dce3fb890a9edb 0x258c506836312c5 0x317471f84149f03) (w 0x18963129072882b 0x436a62ecb590c39 0x374c251853f1c86 0x147c61e86250b52)))))) (q (q (q (q (q (w 0x18961138d168947 0x391a50aca151405 0x2852313c9630c4e 0x256a50ac4e909ca) (w 0x147c2ac46278c4e 0x38fe7238962987b 0x258a7c2c9e11545 0x16944054f898d0e)) (q (w 0x41c41ce86b70d6a 0x21fc4a98b211d6e 0x2814629893710ba 0x1874431881910ae) (w 0x189c03484f90b02 0x19e44b18f8112a2 0x3e2e4b18c53126e 0x15c4338833d1e89))) (q (q (w 0xfc433a907308fe 0x12f462b8e250c7e 0x189c3078f810f06 0x38fc4b180690e4a) (w 0x38fe7c48f8b12ba 0x38fc7c4ceed1191 0x1be433a4e3f92c6 0x17227c5cafd08a2)) (q (w 0x12f425084e5187a 0x40c633840c9f1b 0x16c435e88e91312 0x18647b680690b02) (w 0x226440c87d314ea 0x254403485811136 0x24da633c9631f02 0x258c20882ed06ce)))) (q (q (q (w 0x24da7b6cf8112a2 0xacc5858f591a4a 0x257c4a987c71eda 0x3db67c0895112c6) (w 0x1a47b688631a4d 0x29d46934f6d92c6 0x25444cb8f6d102e 0x3db64b180691f02)) (q (w 0x1cca7c7c963141a 0x3de44f980411b9e 0x16c438386bd1312 0x11fc6338f8f12ae) (w 0x15c42ac8ecb0906 0x38fc4ac8f8d20e6 0x254439286270c1e 0x12f44b18f8100d2))) (q (q (w 0x15c627c85811866 0x1acc56e8a292041 0x1c9403489628c4f 0xbe01790e48d7b) (w 0x3a442288d590915 0x14bc01785309867 0x1f263b787c898cf 0x373e37e83490ac1)) (q (w 0x197271fcd590abd 0x144c375855908be 0x19f416786709ef3 0x1b247c7c46f0c7e) (w 0x22c246469d8d3a 0x33462fe8cd09f2f 0x12326fbc0971bed 0x2f4267445388a6))))) (q (q (q (q (w 0x11ec2ae4f9d889e 0xc5c0b683509f5b 0x148c0988f2a9f73 0x14542eb8c669f7f) (w 0x3f0628f8d6298cf 0x1e0a7e9c3ef12a1 0x1c947238f810946 0x3d8a251c74900d2)) (q (w 0x128c7c0895118a6 0x2b460a18ad08947 0x3a244b080f10881 0x128c4b14e89987a) (w 0x261600989849fab 0x3f6e29e8fdf0afd 0x15127efc71d1b45 0x3f967e0844b15a2))) (q (q (w 0x1af4474859912c9 0x256c58f85811fca 0x3f967ea89670bfa 0x104420983eb1fe5) (w 0x1c5c8554ff39aa2 0x390c7448d7a9ffb 0x241c2c08fff8a3e 0x2c6c5bf4fe59fca)) (q (w 0x29ac43187a10242 0xb443644b1b90b2 0x3409a8a16a003 0x12dc3f74a1783d2) (w 0x1cb439785ef203e 0x226c7b58dab0e9a 0x1c343fe87a11452 0x403637b834ca00f)))) (q (q (q (w 0x177c482501b8ed2 0xe2414f82c4920b 0x4076242855c858b 0x23c2810d061099d) (w 0x3ec2814c8d30226 0x12c469d4fb182aa 0x411a815c5330a62 0x2fbc4ed502d88e6)) (q (w 0x18fc11486510556 0x400433750318cfa 0xb9419a83411596 0xd143cc5033861e) (w 0xd523ccc30f066a 0x31561238c5505a2 0xd5427783892065 0x64187863f0ce2))) (q (q (w 0x149c29186f504fe 0xcd2819c0fd01ee 0xd0618783890682 0x27ac1e2832b1f65) (w 0x1bd413f863f05ca 0xe2607e85270a46 0xe241a090330cdd 0x43da1a0c63f01ee)) (w 0xc3c1a086ff172a 0x9fc14280190c7e 0x713 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,16979255381),(3,139649050722388),(4,9187239715325478625365),(7,163),(8,119860593524869),(10,968354193227153473),(11,119860593524871),(13,119860593524883),(14,14020088513048997437500),(22,10920940892388331790341),(23,3911115110478942609429),(25,16980385985),(28,1139537711398584407),(31,124807321944214),(37,841824919413230144708872814596),(41,1288081174635429895),(42,1044962121438535833),(43,6936846558568276579038940627583052),(45,84929621543246900267909127),(52,136901278269492),(60,2213847999418284015624),(63,3300654586388159879863221498903696558469988356),(64,19948751844240868136501252),(81,574467049676703749769207529604),(83,1153045214095073440),(84,47189744013587044282383003896950980625),(85,127557308047369),(96,13825794191),(97,130302598054029),(118,12544200348019135275027),(119,1950106470964240409),(127,117661972979867),(128,118207835963539),(134,1842030526073356337),(138,6198808653876867432469),(143,176478126571607),(146,20771337599837721755763337266649415684),(147,207993875794555023565875363844),(165,1148557009912299708),(166,954862087519273109),(168,139653010940118),(184,963853893275656326),(186,92368640942129),(198,6789122481387425939589),(208,76473081297118850762317849),(212,1153060607929073883),(213,8707908162161353228429),(214,9798992004),(224,1032467684872914422983616004102),(229,5111711971772587458231506138464396),(236,9187550532977523703905),(237,127557107761288),(241,122608030015634),(251,38387453529391985894891582),(255,4612122914324513988628),(256,127008022667411),(257,1139534415213011092),(258,8560118009301034107025),(259,139104932921569),(262,101167217795220),(263,1148541614467752086),(268,1315075283132653572),(269,1315079681447600132),(270,12655038448898946088998),(273,172881721430954386683916996233185972133908),(279,810742502202318980),(283,32038674249289998237229062),(284,1324114368627269638),(286,77077581330115491655917730),(292,127558852419759),(294,1035923583082487942),(305,16712007833),(314,14906410433264178700341),(315,2515281263158786803703400460992540),(316,307041168638452088749129302044),(318,9187519004481194148006),(320,122113314269300151913250857),(321,5192923324204900888526354222653589),(324,102266259734690),(329,14020966716625669070893),(339,10330361342607443001361),(345,1783483730917580844),(347,1720444884831576111),(352,124825649438156246720233486),(353,1139511872942579848),(354,105016045478050),(357,101167217893526),(358,1144052860663316666),(361,1044958823038181538),(362,8781690632659889864870),(365,5213094309532540199461927445995656),(367,175926222905361),(369,1441187617906696221),(370,75566202618122521378521275),(377,123709488251087),(378,124809469681862),(384,515041091128496350622567727240),(386,31434469571377318393446408),(390,8560289167529297346724),(408,76473118415821072867074201),(409,11363433067675876753413),(415,14942245541958624911366),(416,8560329697726182105235),(419,70125888860400003864141957),(428,139653480439977),(439,9187347846801680384148),(440,14906410433264178700348),(451,126035017979635242799349786),(452,8560329684531639795859),(456,124258908332187),(457,1711436586065240109),(458,1860056473280503873),(465,1711436584052023325),(475,1711436584051908637),(476,1000293939048493144324207673388),(477,3579091732646768853000),(478,869294245227544712),(479,77077322904561673680732317),(480,12987467210070808076375),(483,1139514621251829917),(491,1139514621721690274),(494,7084410015749225414812),(496,9298023808193663434908),(497,175926223011857),(504,140204444541135),(506,1589821251701121029),(507,1148524020670759074),(510,9408978994412817498272),(513,9371810781740125044884),(515,436899745752399889),(522,77378373727300121684844689),(523,129756667650212),(527,1044959373129588869),(528,9408884439714182652111),(529,4612176960270029594628),(533,572004987136548889),(534,5192928283521213328506563558080696),(536,633883637795466583818462560413),(538,968382232652865668),(539,117110136447109),(541,1540300898059345987),(543,887298196832829572),(544,896305396087570564),(545,950348591616016516),(546,124804368744580),(548,178125984538628),(553,959381083127873669),(562,262470492332633250670230126598),(563,64685206122768261820129413),(571,999917328669024391),(574,1035945575865442438),(576,75566055071188231870718099),(579,153933305790469),(587,15053020595190753755202),(589,124257968726189),(591,932334193106534532),(593,9187446939737310355508),(594,119860593524899),(604,187473242849367),(605,1076480171736342663),(619,1657384043480211504),(620,139103792021709),(621,123709689569413),(625,1126006022332702874),(654,1540282755445891091),(661,981902380739747986),(673,1148557008301646014),(683,69521167678161807784345734),(691,8523265057948509159574),(693,1531276106215890964),(696,121510062096436),(697,1144052860663341242),(698,465521675725580317569332691084),(701,12147957893),(702,32039670540121858879045636),(721,2150173130585465956269840052797468),(722,188022595969049),(723,2515281262251981731506388558430236),(742,1135030266232471708),(745,76473708738658527365038268),(748,122408425186410819356295234),(757,1148557009844699232),(770,119687567112829833253822501),(771,423386195406520339),(772,118207298977924),(773,9445881510650816430255),(778,1585320401457348625),(784,9371990951566763475142),(786,124259109511301),(787,15237582619218283118654),(788,1441256888481423377),(790,762659318182941565120581632004),(794,19647332235247981995261972),(798,26643054691),(803,9445872513349314060476),(806,117111747141780),(818,136349710696585),(819,1121527164670107774),(820,1441220604597764125),(821,9445881505704490549398),(826,1135044010463297732),(833,1540282755714834454),(834,257509664014224383754369138696),(838,1153061708313116865),(840,876630),(841,58488181990143066257563435993804423212),(842,1585320401323032655),(843,968380033495408788),(844,139654017376430),(845,7933059319581075726472),(846,139654017507534),(850,1639378441399271468),(855,138554371571884),(862,16980017204),(867,131407076245678),(868,139654017433774),(869,140200686035094),(871,120960977641668),(877,4058770142156972343376),(888,1878099459092267090),(898,118211795525765),(900,9408852909568585900185),(904,4612240021110173220910),(906,1720444882952626235),(911,2398346971949840908308),(913,105015844151461),(920,4612172453919945285661),(923,1148554256569278612),(924,6896712543703496560642099014475796),(927,1540298698364862486),(937,1117016417478754461),(939,1013427028241186973),(964,3209972179398599802899),(965,1751936540138848260),(966,1121513967375269952),(967,153941627314198),(968,193522570108945),(969,1823994134176776196),(970,3318039),(971,1842008532686258180),(972,63475542320783098574438547),(973,7637834838364650610821),(974,945894393560854487196821340198),(975,6789122479188067024919),(976,3547445),(977,14352044320389790793794),(978,562996686222671901),(979,864788446912544809),(980,1153045214430617760),(982,3318029),(983,3350797),(984,3481873),(985,3547409),(986,10920940888539705581585),(987,139102919499972),(988,1261054627659587589),(989,3514653),(992,9445881522747927412910),(994,3514649),(995,3547417),(996,1148557007093506210),(997,572010483352567861),(998,3416349),(999,1720444883556876353),(1000,4612068857384486019092),(1001,3547421),(1002,3383583),(1003,3547423),(1005,3252517),(1007,3252519),(1009,1261055727171215367),(1011,2892073),(1012,3481897),(1014,3547433),(1015,14942340130748496445506),(1016,1783483730447679532),(1017,218258158952452),(1018,1819512527466643500),(1019,1842030525603495980),(1020,3252551),(1021,3318085),(1023,15385147558008749203476),(1024,37782326446705681499455508),(1025,869282699281612948),(1027,2150190453584585897409895756611588),(1028,1720444880805060655),(1029,37782953658532082238308398),(1030,17614238573116594117520286645661917188),(1036,3547457),(1037,262474421489161483201370275844),(1039,756685010740740136),(1040,954843394345042004),(1041,224305472905220),(1042,123709756711122),(1043,1134987379439861884),(1044,33551491928950896100589612),(1045,1764733055693061634021262897496068),(1046,116011228922022),(1047,963850593599782998),(1048,137454121795765),(1049,1148557008301703387),(1050,1044959372659425413),(1052,1535763211222482992),(1053,4612100396326377136148),(1054,436899197473169428),(1055,1787965337157812228),(1057,1153061707440578720),(1059,65894242622850079749456006),(1061,14905446628856040898589),(1063,6247145584145743035067464222392326),(1064,945862663279975253389777682526),(1065,1008886589873487968),(1066,810728206269186100),(1069,7464233774709171003056370552799260),(1071,3579082725450198777904),(1072,1265563178176503830),(1074,75261240684760147736109080),(1075,15237506058024618049606),(1077,3449191),(1078,3481959),(1080,56494725384528361937416607972364173316),(1081,37480722203628425615786028),(1083,14020484852909775757372),(1086,1337628469936914480),(1087,3481969),(1088,9335065928322052685958),(1089,1878069769794920477),(1091,1860053722890649650),(1092,1134992872366907445),(1093,51177427936563469212387987540404125700),(1094,1139534415078768788),(1095,51177427936563469212387987541813526534),(1097,228704928907344),(1098,136354073264332),(1099,140754200363201),(1102,38387896264764402701156432),(1103,887298197302730884),(1110,11843372695856515293204),(1111,9445872513898264404125),(1114,4612068860133399461917),(1121,15973802199),(1122,1135034664614502596),(1126,548888),(1127,136349710737540),(1133,981897982155882520),(1137,176473294159880),(1138,828760199112368275),(1148,3579060210201847570461),(1152,436899747228958745),(1154,15238595941778422685775),(1156,16913375373),(1157,123323420585954960334299202),(1158,37480722275684918933962796),(1159,9408852908468268966041),(1160,1135034664614412484),(1161,1153061709319733421),(1162,136901949825159),(1163,1153045214430683343),(1164,186922681524277),(1166,140204713033921),(1168,3579082729295804809236),(1170,262472608100405034158728986628),(1171,886463599641382996314285588558),(1172,122106193731505510781788213),(1173,1153060607123661005),(1175,14021056788617746849869),(1177,1445725307562344510),(1178,2398346974699693834260),(1182,9408668237791386419350),(1188,15385147558008749203492),(1194,7859069664260307075112),(1200,122060220833942),(1205,614065412204582456365148192788),(1211,623991905836189448848448749733),(1216,886430054901574911579768283234),(1218,810733705035423879),(1220,810733703222796349),(1222,32644834489234025563234321),(1223,572010483352510493),(1225,136349240836228),(1227,68725651284013),(1229,846777897163571333),(1234,981901280825409620),(1241,981902380337037398),(1247,1008926177124515936),(1256,14647097636781151133702),(1258,1261054628464893974),(1260,1139535514053419196),(1264,12618036870511105556559),(1265,626473226892776360596723966005),(1266,235308306669616),(1267,2892057),(1268,37782510954692559136563222),(1269,104465954152598),(1270,1720444885033271358),(1271,1540282755446382614),(1272,136348636086288),(1273,6641530511650326749316),(1274,9408852908468268966048),(1275,3468379737509561810964),(1276,3468379737509561810952),(1277,436896997308571656),(1278,1540284404713701401),(1279,11363577188362316300313),(1280,869294245831483545),(1281,1148536116574019782),(1282,3383639),(1283,3416445),(1284,1715924790651093072),(1285,4612235516962065334364),(1286,2039992),(1287,1387141674538803220),(1288,1720444884832018494),(1289,139103322153108),(1290,9445881505704490705103),(1291,1013422626637553797),(1292,1148557009911914653),(1293,626465669888815059372287918226),(1294,1540282755446104086),(1295,193520556761168),(1296,65894242622850078675615876),(1297,9445872513349314060436),(1298,9445872504552885543125),(1299,12544348973408069525524),(1300,3383679),(1301,136904701411492),(1302,38388006882168002063015965),(1303,4686035995259021279292),(1304,6936791021115222950025),(1305,123709488226454),(1306,117112082432133),(1307,118211795656837),(1308,38388006945228844958449744),(1309,11363464594523139842073),(1310,11363487112521276694553),(1311,11363568183911840456729),(1312,101715093749800),(1313,1148557009912430812),(1314,38386863053418398359134228),(1315,1157562001754161216),(1316,1148557007965921468),(1317,869298643609600157),(1318,153937466564628),(1319,12416524340),(1320,1157565308677881920),(1321,1157562001888608320),(1322,1148554259522642124),(1323,4686022494356415168604),(1324,4685968444013859700798),(1325,136902486327429),(1326,117112082473093),(1327,101715093651496),(1328,140204713124072),(1329,3121461),(1330,999917325045055623),(1331,141295700901952),(1332,15237582619218283315238),(1333,3416405),(1334,29319919527918515348176916),(1335,15637610520),(1336,129757540286633),(1337,1044962122311327910),(1338,3514721),(1339,3579091739246523285552),(1340,3579091732649453518896),(1341,314465182133603519358027825172),(1342,1932097572764876880),(1343,127008023134358),(1344,1153061709319610556),(1345,193520556679197),(1346,115465033918161135642271766),(1347,1117016417277452433),(1348,139102516822221),(1349,1153061709319864508),(1350,122060220317831),(1351,1148541614467235975),(1352,175930383802428),(1353,4685896368825353805844),(1354,38388006922689403593130025),(1355,117111746961556),(1356,6198795141428650868776),(1357,9224371956933029240979),(1358,33249445004553216240173104),(1359,120960574595205),(1360,1116976830227316788),(1361,262470492037476332793191841836),(1362,940927525705171359821822599188),(1363,93095995991450509312958484),(1364,959370087072440467),(1365,968383332164452484),(1366,76473745614133375316426920),(1367,8707908162161353302184),(1368,104465953898643),(1369,9335047913926496157736),(1370,77380587498732848208527522),(1371,1139527817807241364),(1372,1391681012522254396),(1373,7121271970452378763414),(1374,3416373),(1375,127558852591779),(1376,1535760461839237140),(1377,25692699239112873404039188),(1378,7932969234394388807815),(1379,14906410421716555120693),(1380,140200686035079),(1381,140200551743650),(1382,3137857),(1383,210560839303216),(1384,7859123709654858776628),(1385,3579082728199984545812),(1386,3514709),(1387,1148557009912398008),(1388,4612172453920750510109),(1389,9150544413602230616196),(1390,3383655),(1391,7859159753297432559769),(1392,116010826121366),(1393,262466260059102798556430442500),(1394,4058752123909970722864),(1395,15384967400829850394653),(1396,1148557008301629628),(1397,4686036001304858837040),(1398,85838345315539249942134796),(1399,12349366422),(1400,13208440781555660283974),(1401,76473118397796776538341508),(1402,4523423037810976155588368028475417),(1403,37783433282875301464145940),(1404,14020097521897922011165),(1405,9445746396615687774361),(1406,14295908500),(1407,1445688469291941908),(1408,720660063086346385),(1409,53198639728292136364343429),(1410,4612122919274128515092),(1411,828750302635278481),(1412,981897982155833478),(1413,136901613223960),(1414,123709689569486),(1415,9482747966750613733440),(1416,3121473),(1417,1441221704109383721),(1418,15503892644),(1419,1441187618913329169),(1420,127558517170340),(1421,13023838211936069525533),(1422,1878069772278399068),(1423,9408843898519966613556),(1424,175926223011881),(1425,124825649627337670323806215),(1426,1044959372659204229),(1427,16712007861),(1428,14765695186),(1429,25692072022796618007199769),(1430,3449175),(1431,139102516387987),(1432,38387896242240905932324934),(1433,175930383802416),(1434,1153061709319880926),(1435,1121498022241894424),(1436,7084252354570109820981),(1437,9482770506747238678713),(1438,1135034664614461636),(1439,76171071437359852419358856),(1440,3449129),(1441,115465033918169381509677135),(1442,1878069772278267964),(1443,4612235510914550038588),(1444,4612235510914415722556),(1445,9298203972522273767557),(1446,101167217803412),(1447,11807303351597028188180),(1448,188572754493532),(1449,1153061709319626945),(1450,193522570109008),(1451,1148554809278431392),(1452,194065480204308),(1453,4686022487209388245054),(1454,3579091732646768853012),(1455,1148542164491976882),(1456,436896997979660308),(1457,123314344747336098826960923),(1458,137454121795771),(1459,1724931989905834064),(1460,3579091739247999860806),(1461,3514711),(1462,1044949475913769093),(1463,136354475008087),(1464,896320791397974151),(1465,309514329482519480019330605081),(1466,9408979015305954599074),(1467,4686035998007800537158),(1468,1315111018065862660),(1469,1261037034399662085),(1470,1139534965237235890),(1471,12544222866021097578525),(1472,12544348967910376710164),(1473,3449113),(1474,1711437685778513980),(1475,93095848417497919166758932),(1476,4612172460519632535612),(1477,3579091739246523301948),(1478,3579091735399373381661),(1479,37783433354950489835978772),(1480,2398355985748044693524),(1481,77682892871172651796045865),(1482,1148555905367113890),(1483,102770058275970783923052564),(1484,4612235516959917514800),(1485,1860039978257006617),(1486,193520556818449),(1487,810733700538114069),(1488,114860497212360430753120276),(1489,1335320),(1490,129757942939685),(1491,9445872497402972487837),(1492,136904768397465),(1493,15790975927630359339028),(1494,9445602263833815408807),(1495,1148557009174143191),(1496,228702781161532),(1497,77380661434361466324426914),(1498,7933032305682778603656),(1499,193522570109020),(1500,1261030437330010129),(1501,4612100396326712680473),(1502,14020088513049064480837),(1503,29319845709414273399365657),(1504,103366442524836),(1505,101167217877149),(1506,10939957300),(1507,869298644079460514),(1508,1139547059999383758),(1509,475423382946137693177195593753),(1510,1148555359906676799),(1511,14610298737421724516418),(1512,623979815286658158755778363540),(1513,851279847053607069),(1514,136901815607429),(1515,28412966764657727445843988),(1516,1711436584052219964),(1517,15385147558010427047996),(1518,124828379849043921597087831),(1519,3984965147614998298672),(1520,3394583760612538630164),(1521,8560226112736332939399),(1522,169876224376840),(1523,1265559329550417942),(1524,136904298733749),(1525,828761849185280148),(1526,11363577184513824161817),(1527,136901815607460),(1528,1139548159443697837),(1529,136901949825174),(1530,71632692171834957263872017),(1531,3579091736498750930966),(1532,70125815064415409186078873),(1533,102767254974397362526109716),(1534,1720444882952634419),(1535,3394583752915957235732),(1536,841875394796636959252603879444),(1537,12544348967910376710169),(1538,31433842382078812268707848),(1539,633902376256405123706014400657),(1540,13023761630398553096200),(1541,1121520012474957848),(1542,119861063303365),(1543,1720444883556819009),(1544,1116972981131706408),(1545,2398355979149095649300),(1546,2040001),(1547,120960574455941),(1548,9371909852130196578344),(1549,137454121820307),(1550,3579091739246523285545),(1551,828761849185075333),(1552,138001461330070),(1553,38388006945228844958466096),(1554,1044958822367002760),(1555,1720444884832018526),(1556,12544348966810663755796),(1557,262466865186185465618499870747),(1558,1040435979876712583),(1559,38388006954236043609112624),(1560,14130701413602044952646),(1561,76473118361778427094761634),(1562,118211795411091),(1563,117657945956485),(1564,5192928283519848197382565734383760),(1565,136904298733752),(1566,122060220833990),(1567,123709756727494),(1568,118210788761747),(1569,14430027923),(1570,136353871487108),(1571,1261090910469521416),(1572,1148555359034204353),(1573,139654620504151),(1574,1044948926157881479),(1575,7342632901535245418628),(1576,9150431838457100951686),(1577,2039977),(1578,1044962119089774742),(1579,16711999672),(1580,69521167673649961417113753),(1581,69521019982594984262156422),(1582,3579082725447514112020),(1583,13208422760010325221446),(1584,14020088513048594579485),(1585,1153045213960839328),(1586,1153060607928934560),(1587,6896281737849852866168106531799116),(1588,118210453332121),(1589,9445746396066401747101),(1590,828750302903738501),(1591,131406069620886),(1592,828750302635278469),(1593,9445863475360981967008),(1594,1040435979876712623),(1595,1135037412521058476),(1596,123615875086324775648419849),(1597,1148524020201046182),(1598,1261030437598470149),(1599,3984965147614998274096),(1600,1035944471051493460),(1601,1044962122310688903),(1602,17181909145),(1603,959382182505652377),(1604,1044959369370869893),(1605,1022420481855627428),(1606,1022418282630906004),(1607,1261037035473543173),(1608,1067447680156934276),(1609,4612172457769041362985),(1610,4686035995259021303868),(1611,1153061709118161007),(1612,131403989008559),(1613,8043717277023198052487),(1614,4685968442362645954608),(1615,38387195225417763726524464),(1616,1044962121102721159),(1617,1148541614467727510),(1618,990909029164490905),(1619,945894395663963468229256208478),(1620,13577375654783514107952),(1621,864770297587703849),(1622,1148555358832672879),(1623,4686035992510108016669),(1624,995412629462950021),(1625,11806479192865823432745),(1626,1013431975707672733),(1627,9408668239440653861014),(1628,981899629007347752),(1629,129756533653668),(1630,684626311486185496),(1631,15384967400829514850324),(1632,4612068869479248314397),(1633,6494006103054195196039),(1634,38388006850642804537008153),(1635,954848893111279751),(1636,77077212323189069018480783),(1637,314470019275912684102266372134),(1638,1148557006153965730),(1639,1139516821281816738),(1640,9408979014756534509774),(1641,1135011022027219100),(1642,869296994543485073),(1643,123314344747336099095494722),(1644,4686035992508765798448),(1645,123323420585954960468361245),(1646,1720444885033402430),(1647,1720444885033214017),(1648,15053020599039849799746),(1649,238052790771760),(1650,572025877991792688),(1651,138004548583588),(1652,4612172457769041207325),(1653,1720444883556851799),(1654,138003139313814),(1655,117111948386457),(1656,193520556802139),(1657,202317321011248),(1658,14942159953224739758086),(1659,3023129),(1660,136349240926345),(1661,1116998822943662096),(1662,15089733919008555704326),(1663,1585336894333083677),(1664,959381083128144008),(1665,193520556793941),(1666,153937332346899),(1667,106115490029732),(1668,38386973864503724162400276),(1669,9408956492909435797708),(1670,77380661434360918649176254),(1671,936862535100989575),(1672,1153060607123431581),(1673,140202162667727),(1674,990909030104211589),(1675,124259109511332),(1676,175926222913583),(1677,7674638256169058181253),(1678,1148557008100139198),(1679,53199119357155448965939336),(1680,106115624247446),(1681,193520556802125),(1682,14647975849154721423385),(1683,1585335794821406800),(1684,623996741465658408674394505376),(1685,208915598762076),(1686,1585326998728441905),(1687,1711436584052031547),(1688,1148557009039663292),(1689,103366241058964),(1690,106115490029716),(1691,127008023158934),(1692,1711436584052072507),(1693,342311506039324676),(1694,869298644079050780),(1695,139101174407316),(1696,139101174407332),(1697,1540314092198879314),(1698,9372080965826292457557),(1699,210015244607582),(1700,519972560299795235629690440237428496515116),(1701,1071984270166999255),(1702,1945623766688825404),(1703,108312969494662),(1704,175930249584699),(1705,257506036793989630105254789128),(1706,31433842382078812268691464),(1707,1720444884026400827),(1708,981902929958592674),(1709,136902419611813),(1710,194065480204296),(1711,14905446628855839596585),(1712,1117014767808692356),(1713,14430126215),(1714,1062977068563013765),(1715,2398355985746165415956),(1716,1589840494832894014),(1717,1139547059999326365),(1718,1950105370647273477),(1719,117110941851805),(1720,1585335794821365837),(1721,8302034753246813429905),(1722,886432171444096440866301599782),(1723,4686035998008136097852),(1724,572025878663102524),(1725,120960709206164),(1726,1445715960773869616),(1727,33249445000046865954644009),(1728,31433842382079911780335624),(1729,1896029188494884872),(1730,1585335794821480533),(1731,127557309071495),(1732,1585335794821480477),(1733,9187469457735447543973),(1734,1144051209650290752),(1735,3579091732646768836616),(1736,7859209291242790887558),(1737,1661881595122647120),(1738,32644834489263166379917360),(1739,127557107327109),(1740,127008492937366),(1741,127557309087877),(1742,117111143178387),(1743,1441187619047645213),(1744,3579091739247865643028),(1745,9445881521098660233422),(1746,1153060607929049303),(1747,14899929223),(1748,8523395679379461947524),(1749,1720444885033402462),(1750,572017632124346416),(1751,572017632325673008),(1752,423386197285609491),(1753,139654017458350),(1754,1468220762757849127),(1755,13208337187768711651407),(1756,193520556703823),(1757,12618036868861837647879),(1758,140202431144134),(1759,9408961004756541432034),(1760,14020088513050138124341),(1761,139104932864184),(1762,66800826099900788803485832),(1763,15503909011),(1764,1139534415078654100),(1765,1265571975410614320),(1766,1441221704109490224),(1767,999917328065257639),(1768,11363757328497979400217),(1769,123709756727446),(1770,1013431976714281105),(1771,9335047913923944972316),(1772,3579091739247999860758),(1773,108202919607636519172038694),(1774,122060220809369),(1775,1153060609606516909),(1776,8560248615889183867012),(1777,4612122919274464043068),(1778,4612122919273994035229),(1779,131404995559591),(1780,31433842382078812268691473),(1781,6789122479188067098757),(1782,9924825746548594450498),(1783,968382783885197465),(1784,7342560826347343609896),(1785,13577290084191100600337),(1786,15089778950056423038980),(1787,950348592085876873),(1788,3984965147614998175761),(1789,1720444883556876350),(1790,1720444883556900929),(1791,4058752123909836505136),(1792,828750302635262087),(1793,37782510954696409709248534),(1794,62569032400989367489888392),(1795,314470321581096005162735452204),(1796,572017632325673001),(1797,563003285574426649),(1798,1062973771169046661),(1799,6198813158030546354216),(1800,1153060606586691772),(1801,55616491367525793297211525),(1802,136905037242564),(1803,959367887847833733),(1804,118211795796118),(1805,14765695124),(1806,7859128219301800099880),(1807,136904701427847),(1808,139654687866904),(1809,1148557007496159389),(1810,136905171460193),(1811,1720444882952806479),(1812,633902378470036933849577357485),(1813,17181909176),(1814,10810269458237556883522),(1815,120960709206212),(1816,77380661294714143345311906),(1817,828761849185149061),(1818,869295895300423853),(1819,1657439569220272176),(1820,13023964316573926596644),(1821,118211795796103),(1822,563003285842878486),(1823,8191336271656999207062),(1824,137454457340082),(1825,120960574963845),(1826,1261055727976554521),(1827,2097401),(1828,139654620258367),(1829,7139670653093635900641845482405892),(1830,9445881521098324664513),(1831,436899747228958742),(1832,120960574529669),(1833,131407076188334),(1834,127008023134361),(1835,1032535088612289500164357791764),(1836,1013430876867518624),(1837,9445881514501254799550),(1838,114362497958021),(1839,11363577191111095369757),(1840,8560307171481238175876),(1841,1148541614467629249),(1842,1148557007965921437),(1843,7564011843719496237213),(1844,1044962121572974728),(1845,17181909173),(1846,285877394561786716480683792761437808426757749838413844),(1847,1153061709319626942),(1848,123622995624126563605446660),(1849,17114800321),(1850,118211594543254),(1851,1148557009912316094),(1852,117112082899092),(1853,9187347829757370876052),(1854,1441187619047546897),(1855,13208945174268498165830),(1856,17181909223),(1857,77379554490089513994952861),(1858,123709353992340),(1859,122060220809351),(1860,8191322759755786788996),(1861,118211594215559),(1862,1148557008368713906),(1863,139645426655299),(1864,139102651064525),(1865,1139528917520195737),(1866,9482495732737499103368),(1867,1044962120297414791),(1868,123709353599124),(1869,9371905340287721914396),(1870,120960574726297),(1871,120960574455955),(1872,1324083581899038729),(1873,14295400595),(1874,127006747730084),(1875,1878034033519509524),(1876,1153061706366836926),(1877,136903493550278),(1878,959367885968556165),(1879,1076486768604676274),(1880,936857587298803845),(1881,138554371571901),(1882,13577290070994679365679),(1883,13577299091389214629929),(1884,1139528367697461300),(1885,954862087519248519),(1886,66498779337645340180627590),(1887,62871706577752443885592712),(1888,108207346826211459544408102),(1889,136903493189780),(1890,7933032305682778628231),(1891,193520556802135),(1892,14765711573),(1893,122060489285782),(1894,8560239617486827618436),(1895,115460348701902382260281454),(1896,14295441555),(1897,828750302635278471),(1898,101165808427143),(1899,8302034749398522790045),(1900,140204713124024),(1901,1148524018992881814),(1902,7342610376390283010182),(1903,1139534415078768836),(1904,1148557009039925461),(1905,1144041311294529686),(1906,7859141737249454194841),(1907,887310291930628229),(1908,968375085223190663),(1909,1657454962382864432),(1910,2039961),(1911,16980582625),(1912,828755250907390102),(1913,1153060609606656157),(1914,12148088980),(1915,1441220604597878837),(1916,959381083127947397),(1917,58337681405931764137042065),(1918,8707908162161353261224),(1919,15503769769),(1920,4686036005155297280092),(1921,64381498707634834069553192),(1922,15385147560759206117436),(1923,123709689569415),(1924,9445881522748464136354),(1925,1135044003617308736),(1926,122060220711065),(1927,1017926228882333860),(1928,16040902799),(1929,4686036011753105006645),(1930,1535780805422014481),(1931,4612235510914549817373),(1932,2039989),(1933,572025879065796700),(1934,235846922043400),(1935,54407417829818643465642025),(1936,118211594469529),(1937,15385147574503235821645),(1938,1148541614467629209),(1939,138549807710341),(1940,16711950529),(1941,120960574963860),(1942,17114800353),(1943,1261030437329993745),(1944,14611262516537202180140),(1945,950360688592978068),(1946,139103322169557),(1947,1139538264241643693),(1948,14430150804),(1949,127557644738724),(1950,130857454854359),(1951,1135030266232430748),(1952,1720497661725851751),(1953,14093884498193163231319),(1954,9482775003198496850098),(1955,14093884498193632993367),(1956,1116978477884252253),(1957,1067480668794552456),(1958,76775977064532883361136692),(1959,140204444549313),(1960,5903665252851260653701),(1961,1148554809747972280),(1962,4686035992508765642769),(1963,1044956623343747208),(1964,16712007849),(1965,140204444549345),(1966,17114833145),(1967,193520556744781),(1968,9335178530961348853917),(1969,75264118584024872945983540),(1970,136901277679656),(1971,122060220211335),(1972,127008694296791),(1973,1720444884026613847),(1974,574460097688838390435057106996),(1975,2576128491667288936085707345477676),(1976,11363577188362718978073),(1977,7139670653093562199254287214034988),(1978,1022438075987951764),(1979,193520556818509),(1980,108207052178212438181470291),(1981,307041168638461097597651427356),(1982,1116979029519540358),(1983,16711999641),(1984,12953485364),(1985,20605184100368234344513846969725632540),(1986,3813571725788089097428966604677465285943738412),(1987,136904633532440),(1988,136901277679640),(1989,1135044009590882452),(1990,76170591776987287626850511),(1991,131407143428271),(1992,14093884489946423287870),(1993,1139547060267884750),(1994,14899929235),(1995,936857587298803847),(1996,995408230879887496),(1997,959382183109771397),(1998,8707854109071897763973),(1999,1153060608667254963),(2000,7822122094977765023765),(2001,954848886466486293),(2002,8744747577974843482260),(2003,99517547618454),(2004,968389931314954393),(2005,122060220833945),(2006,1040449725516660871),(2007,864795044384989340),(2008,1787965337627713540),(2009,1135034664614199460),(2010,119687567288493311217205314),(2011,9187334327205899813014),(2012,118209849376915),(2013,9408965508355497230498),(2014,1067476821644779680),(2015,120960574529683),(2016,14430150791),(2017,1540300897388216345),(2018,1071984270166999175),(2019,828750302635253896),(2020,1720444885033345086),(2021,38388006954236043810439216),(2022,28412966877232324765974536),(2023,1720444885033345121),(2024,1860056473481830497),(2025,864790093024976948),(2026,968391029953650740),(2027,8486358059002610696360),(2028,7859141725702904152197),(2029,41542878107970445532528149560772698246),(2030,968375085693083784),(2031,9445881510103007060174),(2032,492749102924242514252317917318),(2033,1139534415213011140),(2034,968391029953372212),(2035,999917327125627030),(2036,423386199433322521),(2037,15089914069593136472110),(2038,572013784034975792),(2039,2150190453584401461496005454520324),(2040,4612122914324849532953),(2041,6490680590218210865775342848057392),(2042,1319612968828518444),(2043,1711436585126027349),(2044,62870046285209169761992837),(2045,3300654586388159899674493626128887334977028100),(2046,9445881522747390787746),(2047,999920077985456290),(2048,139654017433791),(2049,572025878662881333),(2050,7859182271293958594710),(2051,51344007512730298545539453113579569196),(2052,129757540286501),(2053,5679337159514763458467752835358745),(2054,138001461477542),(2055,14430150749),(2056,123323420671528301392281666),(2057,15089828501747556081668),(2058,517249969098023311461261407400700556984364),(2059,1720444885033345118),(2060,140203303690415),(2061,9408911456361728376998),(2062,1049456924771401865),(2063,14905541226988472623148),(2064,584376010969011970168549965992),(2065,129755728085129),(2066,13208422760010325221414),(2067,15680304479186335432745),(2068,7895909108658213396501),(2069,102761830983042176242466820),(2070,127558852821127),(2071,102770058298488782395449373),(2072,1135034111838494844),(2074,10330568516986596392967),(2075,140204712902849),(2077,8296352310013454361379438493581316),(2078,26296940792479508129169412),(2081,1711473419906539573),(2082,1148524019798188182),(2083,1044962122311188615),(2084,869295895099048086),(2085,99516943638678),(2086,136900472274968),(2087,11363487112520941248532),(2088,1720444882952634415),(2089,1139534963693428900),(2092,1783483730447704105),(2094,119688268305299409180672066),(2095,98967322140813),(2098,487302628465918862920328353238210247467012),(2099,11363433064927097757716),(2100,1153061709118423233),(2101,9297848146915528573052),(2102,1153060608398819533),(2103,127558516908165),(2104,13577290084189959888937),(2105,981897982156111924),(2106,89464348038147043567673380),(2107,1135026966690889852),(2108,1135030815786934396),(2109,1035947774888738918),(2110,871541827770201222202708762628),(2111,1062184593820149784537173893124),(2112,9408979012004332454045),(2113,9445881522746383761570),(2114,1914090322020597808),(2115,981897982156013608),(2116,6510863957364279263296544298909702),(2120,59243416400319521383055493),(2121,14020088505352482988085),(2123,14905446628856040955950),(2124,6198808639032118452264),(2125,8264952076524132671509),(2126,810733705034899477),(2127,131407076245671),(2128,17614096554156082120668584884350394414),(2129,12617949353),(2130,463924093772226582),(2131,37782510914158511343714324),(2134,9408979012007554154658),(2136,1117016417277452494),(2137,9482747976646218530880),(2138,3579091711206292094993),(2139,4685909891720541315092),(2142,77380661420840224095264902),(2143,16980582593),(2144,1076464776895651990),(2145,8744801638765108428936),(2146,1013431426018943123),(2147,51177427936563469212387985891740778502),(2148,851279296895164548),(2149,106115691282594),(2150,9371648620262064889941),(2152,13577272069241694453807),(2153,136349106315345),(2155,8265145769249046364316),(2158,106115020120188),(2159,71334740861516989099909265),(2160,619027450555899340452879679642),(2161,15089819494548301324294),(2162,3911115110478942609412),(2163,1720444884831682607),(2167,13577375654783513796655),(2168,139101979517073),(2169,9408979012007553679517),(2171,9371990951566763212966),(2172,1116978479696093205),(2173,76170886807767536089759877),(2175,9408979015304142626978),(2179,15503532165),(2180,2535563670042060123995713760043033),(2181,1144015472569794708),(2182,140204444229801),(2183,4686035992509906690073),(2188,8560325195776425787526),(2189,2150158273491163044391430960373764),(2199,1040432680335081608),(2203,2535563671855448907461402672087084),(2204,136902083084312),(2206,4686035998007800537108),(2208,193520556802065),(2209,563003285574426644),(2210,4612122915425703338009)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2612989 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3c44f5832f1f65 0xe341c783890f32 0xd0437f83910e36 0xd06187863f04fe) (w 0x23ec4bc8ad91295 0x4bc0999031134e 0xaac19c8d0717de 0x8a479b86510d3e)) (q (w 0x18fc12182470512 0xe261a08019061e 0xd5437f875f2001 0x13bc18780f101ee) (w 0x18fc1c4866f0ce2 0x19441558338871b 0x1c6400d42ab8452 0x2ddc4da438f89b2))) (q (q (w 0x276c4d389c113ba 0x3af459e847f0c5e 0xb342b9849d0af2 0x3f437f838f0f02) (w 0x31541ab835d02da 0xaac14490191932 0x19bc22f84ef071a 0x641a083890ce2)) (q (w 0x66187863f0026 0x1ac23c8c550d91 0xc3c12586710cde 0xc41743418c7e) (w 0x41bc00c83411042 0x432c61643418c7e 0x6486e9031104e 0x18fc187835720de)))) (q (q (q (w 0xe3683784408713 0x19bc336820b0496 0x4382105c0190c7e 0x1b0456580ff07ae) (w 0x3cdc1a08e8d0e2e 0x3fe105830f0c7e 0x2cf4328902d1a9d 0x1bfc295849d0d5e)) (q (w 0x64187863f172a 0x40b421f434181fe 0x8a415586530086 0xe3e00c830f0c7e) (w 0x18fc12586990ce1 0x127c310420b8416 0x6431f820b0882 0x1aba105c38f0682))) (q (q (w 0x8b4329865108b6 0xe3c07f863f0416 0x19c4035838c81ff 0x18fc07f824718aa) (w 0x3fe0078019061e 0x82e3298835087d 0x19b41258441045a 0x3c00c863f0cde)) (q (w 0x8b40d6434181fe 0x14ec329420b8416 0x2b2c37f82290556 0x31541aa86990ebe) (w 0x82c125867100d6 0x3c00c830f0c7e 0x411a07fc34101fe 0xf1435742ab88f6))))) (q (q (q (q (w 0x353c22d83390ca2 0x10e31f843f0086 0x10c329822d0c11 0x2afc123838f0512) (w 0xaac00c830f0ce2 0x3fc237863f01fe 0x10e2928b7c8033 0x313a07fc8e31641)) (q (w 0xc3c2bd835b11ca 0xc0606283008683 0xb3616684a10d91 0x3c3a1c6c5c10e89) (w 0x8a4683438f8452 0x32721c8d0cb178e 0xe5c59043c58be6 0x2fac49e8402887f))) (q (q (w 0x5040d64403861e 0xc4694479825e 0xc4a0447b91a2 0x8a4829447f927e) (w 0x15ce1768caa8a77 0x1f4200cc67d0031 0x239a2bcc7a50242 0x182649f894d0f4a)) (q (w 0x26d2336c5e114ed 0x6b23afc9a70006 0x1304810479988e6 0x130626584cd098e) (w 0x150429e85b11309 0xc3c1be44c78a42 0x127a266c35506a6 0x1c8a3d2c12d027a)))) (q (q (q (w 0x12b45514723862a 0x104c2068733056a 0x20fa3e8c2931a72 0x199a410cc7d0fc6) (w 0xc4c0d646678cf6 0xcee19d822d066a 0x1c2c3728e7f0ed1 0x27b415e8daa905f)) (q (w 0x2396560853291c7 0x2afe2d485b51129 0x20ca560c76f16a5 0x82476e48338bf2) (w 0x2b460a28ad08413 0x191a511c7771445 0x1a2c02a46478eee 0x2dde38e8e4c80ab))) (q (q (w 0x285227ac4f51991 0xfe41c84a158c06 0x28962d78a248723 0x24325bec76b1765) (w 0x59c562490d8d1e 0x2ece2738f8c958b 0xcc22bcc3b50af1 0x18fc13e405580aa)) (q (w 0x836106840284fb 0x37a2198cc0b11b9 0x41c3c442eb85d6 0x1e262558f828807) (w 0x3423e8cd2b0fa1 0x2fae07380df058e 0x1fd2605d1070359 0x2592616c7ef21ce)))))) (q (q (q (q (q (w 0xd3262ac8df0236 0xd64816844101f6 0x18fc77f8ee30486 0x3e940e540fb801e) (w 0xc5c6054c999212 0x292c0d384e29817 0x34ac01741a78e42 0x3302017c52f0a62)) (q (w 0x3c56547218e62 0xbe791802e8e63 0xf82655c7751d05 0x110c79043e184f6) (w 0x15943974cc18882 0x17f48564cc98e1e 0x337c5668a909a0f 0xa143638fba99bf))) (q (q (w 0x432c1a64d2b84fe 0xed451d4de986ae 0x19f422a86529477 0x18fc33e8a729c9b) (w 0x39fe2fe8e8694e7 0x3a0e03d811902f9 0x25cc1cb81031525 0x22bc3a189cd111a)) (q (w 0x175438c88330aee 0x16fc3d4863320f6 0x27243bb8d1112ba 0x15de4d780031342) (w 0x288c0e1c1c30c8d 0x27243bb892b0aee 0x15de4d780031342 0x1ddc2bb81c30c71)))) (q (q (q (w 0xc4d089c90b7e 0x26844e48a23135e 0xa0a0e1c9af0006 0x35ec2fd907b1256) (w 0x16fc4918fe31ffe 0xa0e0e187771b4a 0x1a9c2bbc91720f5 0x2a4c4e646478e8e)) (q (w 0x235c2ea85fd0236 0x1ddc2df8afb0c5e 0xf4c4b983970386 0xa0c4d083d912ba) (w 0xa0c28485768507 0x70c3bb8da50b7e 0x16fc3bb8da50c8e 0x24cc54841c38386))) (q (q (w 0x70e0e189c88507 0x89c22e8f750ca5 0x81617f82048aef 0x25321e2c3ef0789) (w 0x189c407464798a6 0x22be21a855c911b 0x130c48bc4c91c29 0x24ae04b8f509247)) (q (w 0x2fea511ca471c8d 0x35543df821114d6 0x12cc4864a478302 0x2fee1ae820c95f7) (w 0x1a7c654c6791951 0x84458a86571396 0x205455e887f064e 0xbb44448b211022))))) (q (q (q (q (w 0x39447664d1188a2 0x114468885b90eae 0x3c2c18c8647049e 0x1a1c7ad89df0c1e) (w 0x3424e852a8eaf 0x1a1c37c8ecd0cea 0xdc515847c893b 0x126428484950916)) (q (w 0x1f0a688c00b0d0e 0x195c797869f210a 0x1acc0498037117e 0x18fc4e591190cf2) (w 0xbb40058d110cea 0x277c323860f1e16 0x3bb446f86871eb6 0x29ac5148e6c9a23))) (q (q (w 0x35fc43d887908c2 0xbb44ca89d30dba 0x39b635986790a2a 0x122c278808708f9) (w 0x143c0f680e3092a 0x8bc14e82eb117e 0x1a7c32b821120be 0x18fc4e586791cda)) (q (w 0xc64323824f0c76 0x3d6c4ef860f1e16 0x3bb446f89b70d0e 0x34440d887571352) (w 0x191c1278d111cc2 0x210214ec6870632 0xa74223853319c6 0x191c3078f0b05da)))) (q (q (q (w 0x14543438f5b13be 0xa763ab89a9136e 0x104c0ab815d2111 0x145414e88890e3e) (w 0x3c2c17687571352 0x237c323860f132a 0x1a214ec9b71dda 0x35fa14ec29d1e32)) (q (w 0xbae22f863b0d3e 0x117c1f7888d1665 0x277c323867905da 0x113424546479e5a) (w 0x191c61f907920ee 0xa74498868705a6 0x366c457848a8c8f 0xb4c31090790df2))) (q (q (w 0x24c4340846f1ed2 0x191c51146819e5a 0xa7434089cb0c1e 0x191e2dc8e50853b) (w 0x44c4d48e9911f9 0x237c78c896518aa 0xa7614e81031dda 0x2092340ccb51ab1)) (q (w 0x1d741a747578a42 0x223633b8f58904b 0x1ef43e388631209 0x241614e89da915f) (w 0x40f23cfc1030f3d 0x14cc4ea87e30f72 0x20444098a6b1706 0x29ac4494d118a2a))))))) (q (q (q (q (q (q (w 0x55c809902b19c2 0x14544ea87e30f72 0x1aac59e4893907a 0x29ac29984471c2a) (w 0xb9414488930f7e 0x163c6888b21072e 0x145429685471b42 0x113470a48938c7e)) (q (w 0x2e5438e90770d56 0x225a688c3f11262 0x276c3a4897b14ce 0x224c3e289e4912f) (w 0x644b28c5513aa 0x237c0ad889705da 0x3444498899513a6 0x17844ed8e250d82))) (q (q (w 0x253477689051386 0x272a449c9db0cee 0x224e4a688930cf2 0x210244bc6791299) (w 0x1c0a4f2d0131ada 0x224c20286770f06 0x88a688c90513b6 0x34441b488df18aa)) (q (w 0x389400c86b112ca 0x25344ed899513a6 0x224c4ef88971396 0xe22111c9051386) (w 0x42dc4ef43898cee 0x315444989051386 0x237c44b89cb0712 0x276c111897b1dda)))) (q (q (q (w 0x40c09b8c008447 0x164c78a8b7e8713 0x79c0f888fd117e 0x224e48289c30a2a) (w 0xa7c61c8c730605 0x225e1fd8433085e 0x25ec1b18a511c55 0x2e7445f4c0193b6)) (q (w 0x281447e885703d6 0x56c6ec89ef0b26 0x277c2ef897b0a2a 0x30e648289c31802) (w 0x11e448a808705b5 0x23f469e84151a6a 0x376430d859309f2 0x276c1b185151262))) (q (q (w 0x270c4f78a0510ae 0x215c5ce88bf120a 0x1a40ad89ef140a 0x24144e185df13b6) (w 0x177c4bd8c391fd2 0x24144e18c0113be 0x209c041819485b7 0xc5c5c688fd1c26)) (q (w 0x177c4ed83630a2a 0x20e48289c313be 0x7440d289230b91 0x209c12681290392) (w 0x384c05b83cf1986 0xfe417e8b8d11fa 0x20c1a7904906a2 0x276c1b185150a5a))))) (q (q (q (q (w 0x24144e189df0bbe 0x6960948e7a8107 0x17264ed836318e1 0x3b520d2c1a5104d) (w 0x692413c9db06c6 0x23f20d2c9db0b92 0x140441381a511f2 0x24144e18083117e)) (q (w 0x4d46f588be8107 0x2e3442b88fd0f22 0x58c83589ef140a 0xd8c28a808302a6) (w 0x270c4ef85df13b6 0x29ac1c44083920a 0x185c0a988592216 0x280447e85931c9e))) (q (q (w 0xd8c28a8069061e 0x270c4ef85df13b6 0x224c0414135920a 0x300416d88df026a) (w 0x1a1c4ed408392f6 0x6963e38d24826b 0x4d44ed8b2700d1 0xe2677689da85b7)) (q (w 0x5742e4c0771b01 0x278483e4827846a 0x29ac50288630a66 0x8543df87bd0f8e) (w 0x20f428a83050302 0x22fe7af911a9127 0x281442c89d513c2 0x210441b8a6b0f8e)))) (q (q (q (w 0x429487249238a2a 0x14c4815858f02ae 0x224c03d89230a66 0x237c62a883d104e) (w 0x26544e989cb0712 0x24144e182230a2a 0x20c16d831905da 0x13ec5b04389929a)) (q (w 0xb6c08d89051386 0x163c2598c7e904f 0x224e08d883d21ca 0x1f1c42c88bf13a9) (w 0x224c299884114d6 0x26544e9807b104e 0x253417682230a2a 0x270c041811b107a))) (q (q (w 0x291a413c2db120a 0x145408d88270c7e 0xb6c09a82ed0446 0x20e1c4894d0106) (w 0xe240418f7f11bd 0x22344ed408393b6 0x276c4e980090106 0x11444bb40098106)) (q (w 0x193a041c63f162a 0x336a09ac44d2186 0x20fc3cb82239f6a 0x4ac62742db824e) (w 0x189a1c4c30f0276 0x209e2ea855f08be 0xd42446c1691da5 0x149c6514893861e)))))) (q (q (q (q (q (w 0xdcc50648bf82ca 0x11b4249437393b6 0xf461e88e28920b 0x3f0456889891839) (w 0x25842ea8b1f1cf2 0x147c7ea8fe512ce 0x1f8a491c15312ae 0x438c809807700b6)) (q (w 0x2794853405b8232 0xae415d805b0a62 0x1fbc5518d5f0822 0x175c2ee8515092e) (w 0x357c75a841080b7 0x21fc3f1833f0fea 0xeb41ce88190f8e 0x349c5c4886310ba))) (q (q (w 0x14c429784b30952 0x14544a9895f0972 0x255c4ac8eb90012 0x1f8c87188228577) (w 0x14bc15d89530f8e 0x255c28a85310232 0x1774633433f92b2 0x257c19f88631b0a)) (q (w 0x256475c80090576 0x438c0bd433f92ae 0x17742eb8549092e 0x1f8c6c28d3900b6) (w 0x1f1c42c88990526 0x21045358ad51032 0x3ae400482bb067e 0x25644a9895f12ae)))) (q (q (q (w 0x5ec63c818080b7 0x125c6708d708527 0xaee80885dd0bae 0x128c1768ce512b1) (w 0x1af44b28f5b12ce 0x314c49b8f8112a2 0x7c4583433f92c6 0x14b42c8805a873b)) (q (w 0x128e6928f3080b7 0x197a259cd250565 0x255a2a4c6b70466 0x151235ec5911fca) (w 0x19ec19f445988b2 0x24dc1768aeb12ba 0x1a47c0895118a6 0x208e7968966867f))) (q (q (w 0x117c310433f867e 0x443c4b349318a96 0x1a47c089511e5a 0x232419f89570a2a) (w 0x3e047e9433f9dda 0x259a19fc823067e 0x254472387711ec6 0x25647a68c531f02)) (q (w 0xcfe7238771067e 0x208e2ac86f91221 0x2d6a4a9c4bf0cad 0x1af403449598bce) (w 0x256235ec33f12b6 0xcfc4ad895987de 0x1c3435e8f8112a2 0x2596034895f92ce))))) (q (q (q (q (w 0x3e044a88af500d1 0x39e24b3c33f12b6 0x255c491851f0f1e 0x314c49b88c912ce) (w 0x2c7c30b88630f8e 0x25942ea833f12b6 0x1a47c089510d7a 0x1bf44128c848f1f)) (q (w 0x1e3c0b583690aba 0x1c46c1478f92ca 0x1a1c33484951026 0x2b4429e88e90ae2) (w 0x40c7e0844b05da 0x259c4ab89231cf2 0x256c58f8eed1192 0x3e044a88069067e))) (q (q (w 0x1e3c2aa8c53126e 0x11c404e8fe08aab 0x1a42aa895e8f1f 0x1e3e3c7855e8aab) (w 0x20960b98b0b1419 0x2152491c4f91ed9 0x11c42aa8f9508aa 0x157c22a843492bf)) (q (w 0x10d62aa890712be 0xdc4ab89230929 0x9ec35786570e0a 0x3b2c1a187690d8e) (w 0x241c33a8d590de6 0x1c043c1895b0d7a 0x11c442a8469067e 0x11bc7c08a0d1f2a)))) (q (q (q (w 0x1c942aa84351046 0x1f9c3da467580d2 0x255c1088d270e0b 0x15c425f8ec90cae) (w 0xcfc4ad850100d2 0x408c34f8df88fcf 0x22c43f38495006e 0x257433c86751b2e)) (q (w 0x11c42378f9510aa 0x256c03487251046 0x155449b86bd067e 0x3e044a888251192) (w 0x10d6343843518a6 0x41ca2aac8211f69 0x15c4272850b0d9e 0x1f424a84911162))) (q (q (w 0x254402d895700e2 0x256c03484351f02 0x3cea33ac687067e 0x3b3235ec53d1b16) (w 0x19a2367c6f9164a 0x60447487c5102e 0x1b3c2a0810315a2 0x15c4755849500c6)) (q (w 0x255c12782ed0d7a 0x10d47c0895100b6 0x1a1c19f895b00d2 0x11444ab45718cea) (w 0x2544034805b0ae2 0x10d419f895b1f02 0x256202dcf891eca 0x166442f40698e1a)))))))) (q (q (q (q (q (q (q (w 0x1454297433f875e 0x1b9c5a244358b22 0x17847638b6910b2 0x175c28d8b688a5f) (w 0x16e02d89628ae3 0x11d623a85fb1e19 0x9ac89782a32045 0x3bfc33f823d0442)) (q (w 0x1dd45bb423d8486 0xa245ca8b6484d7 0x193c2648b3c8ceb 0xb6616c87f08d9f) (w 0x18723f3c2e11fe5 0x1f462cc83af0fa2 0x1544412c4871035 0x56c28e882490ab))) (q (q (w 0x3772412c5e113fa 0x105444b485f9f52 0x20a1dfc775077e 0xab464840838cfa) (w 0xbd617a8d4a912f 0x3562458c4a11fbd 0x3472252c4f1094a 0x2f1c02d48c9999a)) (q (w 0x241e1e6805a91d3 0x26ca258c4b11779 0x1242491c5f90bfe 0x1c743b2493780da) (w 0x255e2c989a892a3 0x83217ac46f05e9 0x137c616495986b6 0x342a26fc9ed0e9a)))) (q (q (q (w 0x8f41ac495b8c06 0x16a11ec243069a 0x3eb40d643598032 0x257e5788c2692bb) (w 0xed45bf86e71691 0x164430e885914d6 0xdbc0c189ea92c7 0x39ac187841d084a)) (q (w 0x244d4418386f2 0x1804458436f936e 0x10962c8853086f3 0x25960a181310359) (w 0x7fa4b3c1431469 0x179c68441ff8236 0x180454d8aaa9313 0x3e5c0d649b38e3a))) (q (q (w 0x6b24f2c20108de 0x28d6495818f0116 0x2ae2523c6011d95 0x1c2254dc3b50b3e) (w 0x358c0d64ad18b52 0x8042938c5895e3 0x3bc463881ad062e 0x16a446c16b111a)) (q (w 0x184246435786ae 0x1ac2464af580da 0x5bc0b681ac960f 0x2c960b181ac963f) (w 0x2d1602d8b9f1f41 0x2d26030805f06a5 0x28e1258de70145 0x5b46218dd31ab1))))) (q (q (q (q (w 0xf3c2ba81c896b7 0xf3e6b7805a8393 0x23ba2bac37311bd 0x15825b2c5910b32) (w 0xd424f4b779ab2 0x2e6e5cd87fc96ff 0x19425cfc70d1e25 0x19ec31f8a2b18ee)) (q (w 0x18347de4bbd845e 0x2d5653a8b548c1b 0x3dc25e3cd7d0825 0x425c1404c018732) (w 0x3bb446842819626 0x3e5460d899c983b 0x19ec31f902c985b 0x2d2c22e89169873))) (q (q (w 0x117633d863f083e 0x267423784551045 0x30b461c81ad08ba 0x18fc0ec87550eb2) (w 0x183c74087830cf6 0x6402d8ff1080a 0x385415486749047 0x117422a8e4d093a)) (q (w 0x4064629800f0c7e 0x10143078e810f06 0x208c2a380190cf6 0x3a408b8796922f) (w 0x1f8c15d81ad0526 0x205c5c18a75205a 0x268c49f8b211026 0xea433d863f12fe)))) (q (q (q (w 0x2d2e00c805b1fe2 0x2e6c1908107109d 0xc1c1d48b731276 0x387c035845f06aa) (w 0xa2c0d680490496 0x245c5a58bbd1836 0x6402d8c531046 0x18fc0ec87550eb6)) (q (w 0x183c74087830cf6 0x11740d6475b880a 0x244222ec63f1836 0x54411c46f08aa) (w 0x30e422e836f1f2a 0x7643aa87590eb6 0x3a043c1867b0c7e 0x208a00ac4050c1e))) (q (q (w 0x8ac33a475b8c7e 0x1154726875b093a 0x314c00780190c7e 0x236a3adc67b2032) (w 0x3d14294849d089a 0x1d6c0d683171f2a 0x1d543ac801908ba 0x1e0c1f8863f03b2)) (q (w 0x54202860f1d02 0x40b4629867b04c6 0x237a00ac67b0c7e 0x14a4720449d84c6) (w 0x3f47db45298e3a 0x1aac5658675045e 0x6c2268e151456 0x18fc1f890190a52)))))) (q (q (q (q (q (w 0x3f618b80190cf6 0x185a1f8c6af1df9 0x33dc36f45299c72 0x1d6e17685011e5e) (w 0x221440c87c70945 0x260c5e386df074a 0x260c0d2482385da 0x2fb403b8be4834b)) (q (w 0x210429986ef0afa 0x13ec8728bcf034a 0x442b1882309fe 0x46c4c1801f08d6) (w 0xb920d2c6b1133a 0x2f1c38d83ff072e 0x13e428282890d92 0x694338848f048e))) (q (q (w 0xbb408d875b1172 0x39a423f847b133a 0x84411580370d3e 0x1ac422a8e4d1c2a) (w 0x136401c800f03b2 0x16c31f80150cf6 0x38244dc41a58032 0x6401c86b108fe)) (q (w 0x6940d680fd1b8e 0x40b400a800f03b2 0x3ea07ec63f0cf6 0x3f41b3910715ae) (w 0xe434880150cf6 0x3ee77680150032 0x6407d8c531559 0x5600a867b0c7e)))) (q (q (q (w 0x353c18b85271c81 0x3ee33d863f0556 0x1e0a07ec11b144d 0x40b4740845d0eaa) (w 0x183c0d2c67b0c7e 0xe433d863f03b2 0x25b2172c01902e6 0xe44bd82e5228a)) (q (w 0x44e400c805b02e6 0x31bc3ac86c885cb 0x29cc23783450abe 0x7647408c571f1e) (w 0x19ec172896f0c7e 0xd8c62b4015802a 0x369200ac01503b3 0xdc73442e58eee))) (q (q (w 0x385451582a9045e 0x2c7a1a2c67b0032 0x421ffc34508aa 0x19ec79e457d88b6) (w 0x33b43aa86988e37 0x194477e80fb04f6 0x3a0400c867b0c7e 0x27142ea8dac81f7)) (q (w 0xbb44df8a471d96 0x1a623aac94312e2 0x3d6c1f8862104f6 0x3ec26287550eee) (w 0x1c6c3588e8118de 0x19ec31f834507fe 0x3ee00a81d90032 0x25044ce8ad911e1))))) (q (q (q (q (w 0x1ba4753434592de 0x2c841ffcb991022 0x1c6e1d4862185da 0x1d5649f872111cd) (w 0x1c6c4b6872111d5 0x1c6e02d8b450eaa 0x238443282ed19b1 0x1c6c390c8cb118e)) (q (w 0x28c07181ed068a 0x1bfc289852b001a 0xcf425084f708ba 0x1b246d982cd1c3e) (w 0x9fc151869904fa 0xa7448483f104f6 0x98c62b863f0eee 0x1a7c74080190cf6))) (q (q (w 0x26b401c8782867b 0xcf6262833c868b 0x374419383a911d5 0x2d140c087bf157a) (w 0x22d21f8c72100b6 0x25044ce88f105da 0x38c0f683f112de 0x117424980a300e2)) (q (w 0x36cc1668e1f09ee 0x9fc34c827d0d92 0x6ac108804504f6 0xcf455786511dfa) (w 0x18fc1a28777053a 0x76433d82631d02 0x3702022c01900b6 0xc8434f80a38dd2)))) (q (q (q (w 0x8443d088990ca2 0x14cc472884115aa 0x6ae1d4811b0a2a 0x26b40d581a5133d) (w 0x1dc44e1897111aa 0x98c31f804514c2 0x6402d81d90cf6 0x3d2c59e40459d02)) (q (w 0x8bc01b867b0c7e 0x28ac00c8e150552 0xe43bb89ac834b 0x194410886348357) (w 0x46c5cc869f07de 0xea41768451133a 0x18fc4b7894111a6 0x6402d867b04c6))) (q (q (w 0x9f614e870d034a 0x25b2166c3a919bd 0x114416688cb0856 0xd1414e827d00b6) (w 0x111c0228dbf0cce 0x98c74081ab034a 0x76400c867b0c7e 0x11614e89c28033)) (q (w 0x6b20d2c5f912a1 0x3c44f81ab9562 0x9f600189ac83b3 0x5600a80fb0031) (w 0x3c11e902d1815 0x18fc33d801506ce 0x665a88550802b 0x1ed207dc5d904e9))))))) (q (q (q (q (q (q (w 0x6b211ec2ef10fa 0x208214ece511f7e 0xda459b433d8a3a 0x28e0518320868b) (w 0x15d21dfc1ef077d 0xf361cb83cd1af2 0x27bc3738f17024d 0x1f1c6ec848702f6)) (q (w 0x215c502851d10c6 0x2c7c4ae41278c2e 0x10ae3cb82ba87e3 0xf4222ec2930575) (w 0x23c0d643d187f6 0x6440cb8e0102c6 0x13162cc8ce8811f 0x14ae2d985c71349))) (q (q (w 0x2a8a2bacacd13d9 0x289c00445d9925e 0x33243e846358006 0xc4c09983388ccf) (w 0x1a661c28aa28cf7 0x3032341c5d70d05 0x40c5b046c98bee 0x4465884588e37)) (q (w 0x1c861788a7888b3 0x6b23aac3932029 0x9f44cf475982d2 0x1d6e35f8e5a84fb) (w 0x36a23acc7591b51 0x32823acc75902ca 0x1dac7fe47d19906 0x213e2e288f09047)))) (q (q (q (w 0x211a26dc4db1b35 0x211e28485031e0e 0x21962398c830921 0x253243ec0111441) (w 0x2a7c799489fa132 0x24e246dcd15028e 0x5c584489f913e 0x16f486285ad11cb)) (q (w 0x239600d88e49223 0x245e35f86031669 0x202a00bc01710f9 0x35a430b487d8d72) (w 0x25762b788e492a3 0x16ce2d985c711c9 0x23922e3c3991721 0x26724d2c5af0b82))) (q (q (w 0x2d6469349bf9fe2 0x3cbc4f391409443 0x28ae2fc88e4944f 0x1dc45ab88431221) (w 0x1b8c25588289087 0x1c345cc4a798dba 0x18dc0f485d0955b 0x2abe25084990c5e)) (q (w 0x3f220d4c7770351 0x2ac61f78a91159a 0x2ae451d4acd8752 0x211a55cc59f076a) (w 0x1d5c59484950a46 0x3c1c4824ad788a2 0x3d6c4a7490591ca 0x2c6f04ad99286))))) (q (q (q (q (w 0x15046fb8ba92232 0x3b442288687002a 0xc5c080089613 0x2d162e28e50966f) (w 0x14fa5a5c2a31ac9 0x1c6638c85af1fb6 0x1fdc52c8b6312a1 0x1f5c54881df0706)) (q (w 0x22a417082e91032 0xfbc2f38dfd1b5e 0x251c49d8b518d66 0x250c3bc893902a6) (w 0x253c00a89450eee 0x16a5abc94d0ed6 0x17e445843cb8796 0x2d9c80b45f9802a))) (q (q (w 0x2d8e3b98c0696b3 0x2d9e4d28c0d1c5d 0x2cd25b9c6e714ad 0x280e3018a0309de) (w 0x184a5c0cc151295 0x2a5a5cdc4fb0bba 0x4e457e4bbd8272 0x281c535802e978f)) (q (w 0x266c02d402f8a2a 0x2f9637a85409337 0x3c0a603c4691d89 0x2c8c4a24c0b8286) (w 0x1cac00a86d30d9a 0x1cfc2a886111296 0x1efc3de8a07140a 0x145457e893e9647)))) (q (q (q (w 0x251c670903b0a26 0x3fca60dc1031276 0x206443686630da2 0x306c27f884d1092) (w 0x2c8c0bd804f000a 0x251c670901300a2 0x544a540059276 0x160028c1b928a)) (q (w 0x1241cb835d0675 0x1cb219dc05b0206 0x20445028a070e7e 0xcea39fc413101e) (w 0x2c8c0bd873f0752 0x1b4c36c894b02ba 0x140bf405180a2 0x13ec2318e3d1646))) (q (q (w 0x1660d815d0002 0x5fc59184631835 0x160ae800500a2 0x122c24a841f1be1) (w 0x114429e85230df2 0xcee2288bf880a3 0x39e47cd8c41103d 0x17c7cc441f8a3e)) (q (w 0x3864225841f0a7a 0x36f428f8d13210e 0x5160a2805a883f 0x24e4392889f0752) (w 0x291c73a90868da7 0x164478c8bca8e7f 0x2c8e4a6893f182a 0x1f1455188170fcd)))))) (q (q (q (q (q (w 0x16444cb87390ad6 0x305403489388ad7 0x23a3f3c94d0b22 0x29dc0ba81e506d2) (w 0x155a047cc151272 0x37747f3855f00da 0x383c047455782d6 0x1bf474583a90c12)) (q (w 0xd3c1a9805b060e 0x155c2ea875d13d6 0x24e400a836902d6 0x253449f8591182a) (w 0x1f9c4a78c85118e 0x23e59188c7127e 0x265c20982e11855 0x3a242ea861909f6))) (q (q (w 0x1fd43d680af003e 0xf8c209838505c2 0x6f43ff88111dee 0x239c3dd8a7515da) (w 0x16042e18bab132e 0x251c49d844b1c5e 0x1b4c08184a71206 0x305449c851f1cf2)) (q (w 0x10341f289148897 0x182660a89390aaf 0x405c4a78471083d 0x1754304880f1452) (w 0x16c0a38e1d1d12 0x147c73c86d30896 0x25144a68903011e 0x293220fcc15002a)))) (q (q (q (w 0x155c4a088131706 0x1b4c54c8e1d118e 0x14b460a89390206 0x2a5c473444b80b6) (w 0x18262258d890aaf 0x1d7660a815317f5 0x1f1c502851d10a9 0x251c304886310ae)) (q (w 0x129c225875d1c7a 0x250400a894500b6 0x107c4a0894d0bc2 0x2f441f08fd68c13) (w 0x2ea432585450b86 0x297c3268adf1dca 0x305400a8609118e 0x253420f844b00b6))) (q (q (w 0x3ed4010883e87c3 0x3624576815d02ae 0x21643dd817b0302 0x44c3ff8bab0f7e) (w 0xad47c246098b32 0x3bdc20986ef0612 0x205c1908b4f0b0a 0x1f1455e87ff140a)) (q (w 0x192e1d487bf0f7a 0x239c54b8103149a 0x25144a3893b0c12 0x24e41d484a7002a) (w 0xa4434c464d982a 0x6f415a85d70bba 0x10342098d8915da 0x2eac40888590f76))))) (q (q (q (q (w 0xad61d485990ffe 0x24ec15a8bbd11cd 0x305449c84a7128e 0x14ba326c64d118e) (w 0x1a6660a89390752 0x206c38785d71e2d 0x1664085811d0d32 0x24e400a8945128e)) (q (w 0x129c0818557182a 0x25341f089410c9a 0x54c10643e1883e 0x297c106cc151c9e) (w 0x25342c8851500b6 0x107c4a083e1127e 0x2d1c387881a8aaf 0x43c09185e10a5e))) (q (q (w 0x251c2ab83a91076 0x25142538c151272 0x24fc4a68591002a 0x14be20f894107c2) (w 0x281442b80051a4d 0x206c7da883f0a9e 0x38f46ec81190212 0x231c5e5875d17c2)) (q (w 0x24e44a3893b0a5e 0x544a284a7182a 0x24fc4a685910a2a 0x1620f894107c2) (w 0x16a297d1431281 0x40c2974557826e 0x1a661d4883a8c9b 0xf8449f864d0009)))) (q (q (q (w 0x3622002c94d083e 0x4dc473889f0cce 0x22644f0869900b6 0x2b5440c8a0510b2) (w 0x18d4420883714d6 0x253449d85150b22 0x305449c8015128a 0x12bc0df43e18206)) (q (w 0x2eac42c87bb0c3a 0x239c2cc82b50ffe 0x24fc54c86d30272 0x25344a3893b07c2) (w 0xad60818c151272 0x421c3009003129d 0x255474381691cea 0xf8649f8a990a3e))) (q (q (w 0x11da20fc5911af1 0x253c52390870c06 0x227c40f8169083e 0x16c09d81370256) (w 0x25041f085910d32 0x305449c894d056a 0x38fa09bc103000a 0x240c52390870c06)) (q (w 0x185c26a856a856b 0x29ac50388631a72 0x28843df87c70952 0xad40a98bff02f6) (w 0x305449c89471276 0x1a44a742b58b22 0x144a68591056a 0x24e409b88c70206))))))))) (q (q (q (q (q (q (q (q (w 0x179c2ba4069982a 0x1b4c49c8a9107de 0x75c34942b5982a 0x104c0de82e907d6) (w 0x21643dd8ef71aa2 0x158c3ff8bab1022 0x390c47385cf0b02 0x387440f805b0286)) (q (w 0x251c49d80f102de 0x147c49c81030c1e 0x24fc0028c150da6 0x253c39f894d00d2) (w 0x1a449f851f056a 0x16a002c005129a 0x2f5c1f2806997e6 0x24e40ad85e11ace))) (q (q (w 0x14bc49f86d31282 0x1ffa15acc150206 0xf863df864b0b2a 0x25144a3893b0896) (w 0x1b4c4a08939002a 0x3054081852f127e 0x5ec0a982b4883f 0x231c0028103083e)) (q (w 0x2e22002c94d026e 0x23a09bc4ff0d42 0x16a047c0051e72 0x356c79942b58626) (w 0x2d1a189c53f0a8a 0xaca20fc70f0b0a 0x2e2c53b8529051a 0x393c0af89d10752)))) (q (q (q (w 0xa362c886990a2a 0x16447058b0b0419 0x49a106c05b0a2a 0x49e2f0801908c6) (w 0x49c2c0835d0625 0x24fc77688c70eba 0x251449d805b041a 0x49e60a8939002a)) (q (w 0x21145038d8b10ed 0x16042ca881b0aa2 0xc6400a8945128e 0x2f5c08b8107083e) (w 0x83660a89390752 0x56c1068de31201 0x1784146893f0752 0x305449c893b128e))) (q (q (w 0x1cca093c127209a 0x1f1c50388631a5a 0x83638f817b0f7e 0x1404781271281) (w 0x2f5402d4005929a 0xa361b6805a824f 0xc4e136832f04e1 0xdb6420889b1741)) (q (w 0x3de07b80f11945 0x6b447288471f39 0x2a3c6518a471222 0x6fa20fc00f1466) (w 0x112e2cf836d0fa6 0x16a1eac3d500b5 0x27ac02d4337866e 0xcd619a805a88ef))))) (q (q (q (q (w 0x16a1aec35d00b5 0x4fc02d43c98792 0xce619c805a827f 0x16a0a4c3190291) (w 0xc640a741418282 0x4be097805a829f 0x16a095c12b00b5 0x4ec02d41338266)) (q (w 0xcb6196805a8277 0x16a0a3c14700b5 0xdac02d432f865e 0x12a6518805a86d7) (w 0x16a1adc35b00b5 0xca402d430f861e 0xc46188805a8653 0x16a1e1c3c300b5))) (q (q (w 0x8a402d4225844a 0x8b6116805a8453 0x8ba1bec31906f9 0xc641ef422f8632) (w 0xcae195805a87bf 0x16a1ecc3d900b5 0x2fbc02d44d59782 0x14be5e9805a8a53)) (q (w 0x16a2b5c6cb00b5 0xf5c02d4575990e 0x192e628805a87af 0x16a326ccb700b5) (w 0x307c02d42cb8596 0x1a4e645805a8ccf 0x334a365cc8d00b5 0x348402d46d38632)))) (q (q (q (w 0x1eb669f805a8e7f 0x16a3f3cd4100b5 0x34d402d483b9a66 0x21de70e805a90ab) (w 0x16a48ac91500b5 0x2f0c02d49559d3a 0x2886719805a93d7 0x16a518c3191d99)) (q (w 0x3bd402d4a37946e 0x2a665a6805a94bf 0x3aea56fcd9100b5 0xc640a64b0b8632) (w 0x10de21b805a829b 0x16a591cfa700b5 0xc647d7457b8af6 0x2d36825805a968f))) (q (q (w 0x16a5c4c3192135 0xef402d4a019402 0x2e2e18c909c877b 0x2bca5d0d0a300b5) (w 0x1cdc02d4af38632 0x2ea6837805a8e6f 0xf720d0c3190341 0xb0c02d43dd8632)) (q (w 0x2ef6706805a8587 0xe25becb7d00b5 0xc644f940398632 0x286e18c8a1a93e7) (w 0x25da0e5c3190395 0x20c402d49778632 0x2f0618c90c89063 0x16a5e1cd9d00b5)))))) (q (q (q (q (q (w 0x2b2402d4aa99552 0x2f2e18c8f1e9593 0x31521c8c39100b5 0x82c02d4bd18632) (w 0x130618c84c08417 0x40821c7c38f00b5 0xc642634bd38632 0x11e623c805a898f)) (q (w 0x16a4c2c3191309 0x385c02d43418682 0x14ee29d805a97ab 0x16a5ebc3191931) (w 0x37a402d4be997d2 0x224e449805a97df 0x20a1b9c37300b5 0xc6435e40838632))) (q (q (w 0xe261c4805a8d7b 0x16a0c1c18300b5 0x256402d4b27964e 0x19ee33d805a92b3) (w 0x16a5f9c3191bc1 0x236c02d43cd879a 0x2fe671a805a91b7 0x16a18cc3190675)) (q (w 0xc4c02d433b8eba 0x14cc3778bec80b7 0x9e01380250627 0x1d764d380151341) (w 0x19f4579863f1c99 0xc9a579cea50c7e 0x1b9c2584bfb8426 0x23925ffc5191a76)))) (q (q (q (w 0x1e3260fc5b10b86 0x45c199478d880a 0x30b640c80fa8667 0x26ba61ccf2d11b9) (w 0x341a620c75d0006 0x31465d786bf1f26 0x31560fc80931cb9 0x28cc8408b1f206e)) (q (w 0x334428180a709de 0x17f45d782d118a2 0x1db4007875f0a86 0xb4679689db1426) (w 0x284e0438ef91325 0x123450983fb03f1 0x18dc3b0876509de 0x3a8c42386f511ca))) (q (q (w 0x16e452a8757001e 0x3e2c2288afd1c36 0x1d9674282d10e4a 0x2ef403883011179) (w 0x252413087b50452 0x204c32a8b410422 0xbb4590869f1022 0x1dd44bc8ce9075e)) (q (w 0x1a2c4a587650c56 0x211c47d8b3d0cee 0x3e2c2c085b90df2 0x114470d8afd1d46) (w 0x1c9461c800f0eae 0x252a168ce8505a2 0x22b459043019642 0x1d962818b0c8c57))))) (q (q (q (q (w 0xea417883ff07c5 0xc441e1833887ff 0x1d947b488b08623 0x18e21e1c5fd0c6e) (w 0x29c3a98c6b2162 0x122c239820a814f 0x18e65e1863f0cfa 0x11c2a089091975)) (q (w 0x2f0c4c9822d028e 0x1b2e36586528a83 0x27923a9c5df14d1 0x1d1a456c46f1d62) (w 0x24b44ed8a6721fe 0x1da23a3c4050e92 0x157c35f82d50696 0xb5623785590dea))) (q (q (w 0x1afe3518ff516f1 0x25e2484c595026d 0x12f444a49e5920e 0x282457c4b0d8ade) (w 0x394456d4a098b32 0x11a45868ec895b7 0xebc3974b798922 0x314628f8d129873)) (q (w 0x195223bc35b08ed 0x151437c813d1782 0xf747544c578a7a 0x18bc48986a7112a) (w 0x1db45748ee11066 0x4f609e8c169227 0x204c5028b830679 0x3ddc6a4433d901e)))) (q (q (q (w 0x22bc514886319fe 0x2c4c17187bd0f8e 0x2ba60828606915f 0x1b7433c83591391) (w 0x1d143fb869f057a 0x10441cb83a70736 0x16041768b2119b6 0x276c38b82e30c2e)) (q (w 0x21fc43189dd1b12 0x20843e187c7115e 0x2ba44c889cf067a 0x2af450380a2857b) (w 0x261401a84408147 0x386c29188470916 0x1d5c594845115ae 0x264c32388fa867b))) (q (q (w 0xea455889dc8c8f 0x22be4ed89791392 0x28ca07cc0f90afd 0x16d42d4801b186a) (w 0x3d9c5bf401b9d92 0x147c2288afd091a 0x23943b28d590bf6 0x3b242da85a9001e)) (q (w 0x16ec6ac401b8036 0x3ddc5e74b138b56 0x225bfc117107e 0x5ac4ac40098006) (w 0x305e1da8c6092b3 0x200a557c503155d 0xf344ee4c35919e 0xf360b9873710aa))))))) (q (q (q (q (q (q (w 0x9fc45e8cfb1a3d 0x72613f81c898b3 0x2e5a1e8c76f07a1 0x1ea25cbcabd14d6) (w 0x174624c84a10ba2 0x26da630c1030c55 0x213e1d483a7109e 0x24d64a082111269)) (q (w 0x195c39d862b136d 0x213c2c084510d0e 0x25040818935133a 0x114435e884f0e02) (w 0x446239dc99d0d0e 0x2fcc761800b006e 0x114434380150e76 0x89432b473b933a))) (q (q (w 0x28344da484f8d16 0x2fce77689b4926b 0x1c3c633c8292049 0x176c4054c6b900e) (w 0x31be39e86ae8bb7 0x8ac32a82ad008d 0x31de10e855298e7 0x16044ed83a91929)) (q (w 0x27044c788fa98f3 0x277463c88810b8a 0x3eec70d89b512f2 0x1e9422086f918e6) (w 0x1a1c277846d09da 0x37dc228848d092a 0x3c37a851f1da2 0x27742f98c769103)))) (q (q (q (w 0xd340a982311392 0xd8486589351d5a 0x1bf437a8fbb1102 0x1a1c33b851f0a26) (w 0x13bc22f84950cfa 0x1e942208c7309da 0x3c6fb848d08da 0x220622886f91da2)) (q (w 0x8b45de8c6f0671 0x110470d8c731102 0x1bf424c846d0f4a 0x3c6fb848d0df2) (w 0xd02220c4511da2 0x147c220847d15ea 0x114424684950cfa 0xd06768800f1bee))) (q (q (w 0x14e40c9836112f1 0x1e9420281fc8f4b 0x1954117849b01c2 0x170c2da84c9031e) (w 0x1ac23386870a72 0x19f428f847d00ce 0x37dc228848d092a 0x5c1a084c1001e)) (q (w 0x1be476885210882 0x2a544ee446799de 0x2b2c4e4894b13b6 0x11f4035835507ca) (w 0x18844ed449b9112 0xd841a844c19296 0x1aac353849b12f2 0xd042338bd3194a))))) (q (q (q (q (w 0x5c23e8af500d6 0x1234343867d0882 0x1bf42288cef092a 0x37dc28f85210df2) (w 0x173a1a0ced1001e 0x29f45d54441897a 0x1664233c3b50bc2 0x16641da862a8937)) (q (w 0x270424d88fa8b9f 0x13e418c868713b6 0x386c081851f17e6 0x14841a088470882) (w 0x1aba24dc00f1da2 0x29c41108621897e 0xd0437c84511a2e 0x2c5c4a488108f4b))) (q (q (w 0x79c1b081969103 0x252c440893592f2 0x29f41d4893494fb 0x1e1c20e81c8926b) (w 0x28e44ee87610ed2 0x195434f86af055a 0x20c4e489350422 0x141427284e7117a)) (q (w 0x160400b89db09d2 0x4e46528a971612 0x1be437a84510936 0xd0442384f91bee) (w 0x147c7688521001e 0x139400841c98f4a 0x124451884bd0023 0x1e940e486770632)))) (q (q (q (w 0x3c6fb852108a2 0x222a0e4c3411da2 0x84c10a86ed0a92 0x4342156c3270642) (w 0x16643ff431985ba 0x139400b441d876a 0x1a2c5388491097e 0x37dc29086f908a2)) (q (w 0x126e1a08ed1001e 0x124451884d90021 0x315c1c640118df2 0x1bd400b89a5097e) (w 0x315c3a2438d8a42 0x24d64678e948f4b 0x96c118816700dd 0x278c58b88131682))) (q (q (w 0x110c177893512f2 0x364c370406f8dea 0x277249ac6b30bbe 0x31cc49a89e39f76) (w 0x272445e82ef00de 0x147c5f9894b1382 0x160437c86550422 0x1be37a87a50a72)) (q (w 0x272445e82ef1269 0x14e65f9894b1382 0x16040378b35000e 0x1bd429686550f4a) (w 0x25e2003c51f0df2 0xf941a683611bfa 0x1acc3a98f910462 0x299a037ca290dfa)))))) (q (q (q (q (q (w 0x277459a87690c52 0x221443c881900de 0x272445e82ef0dc6 0x1a7c5f9894b1382) (w 0x13ac28284e7000e 0x19f4241838d09d2 0x1c9400886770d0e 0x147c37a84510392)) (q (w 0xd0442384f91bee 0x126c7688521001e 0x14ec29c89e2800f 0x24d44ee40118b02) (w 0x110450087870ec2 0x2fcc2c084f90022 0x22f417789c91382 0x124433b867d1296))) (q (q (w 0x13a428284e509ce 0x4fc25e8b09002e 0x211c24d800712aa 0x148428f8df70682) (w 0x3c37a86fd0df2 0x326a003ced108a2 0x11443ab85b51e0e 0x3b440d6808b1652)) (q (w 0x343a008c00714ba 0x19c6e2406f8a0a 0x19f474b413f891a 0x26942b784408393) (w 0x11c4603855f091a 0x9c21a0c08b02d2 0x14441b2819501b6 0x3cfc25e806b00da)))) (q (q (q (w 0x1a2c02a8cef0922 0x6b400883410116 0x2f1c5948a5d1da2 0x276a02ac451000e) (w 0x36e4e088fb08ce 0x26945f981031dda 0x160457e857509ca 0x3b440d680110682)) (q (w 0x13e42288bc714ba 0x36a1c6c0071652 0x119e27c8581134a 0xe5c1d38d3112f1) (w 0x1f4c43f83190152 0x3654431885d0d3e 0xbbc4e785e10c32 0x3cfc45e853913ba))) (q (q (w 0x252c23384d10a0a 0x1a1c4e089c911f6 0x13e41c684910cee 0x40c2ba8173119a) (w 0x22c0e4858115fa 0x6b4008834117e6 0x2f1c5948a5d1da2 0x72602a8451000e)) (q (w 0x140445e81f1027d 0x276c2e7897901b6 0x270447d894b134a 0x1254246868708da) (w 0xd045f980550392 0x3b440d6808b0022 0x29745e384510aea 0x2ca42c08afd0206))))) (q (q (q (q (w 0x179c5044007800e 0x11c47b3849080ab 0x4fe565876281b7 0x5e2918521002d) (w 0x72624f808d17c5 0x123c030805f06a9 0xe360358b708683 0x2341de43418682)) (q (w 0x10dc099899288cf 0x17844da443794be 0x126e0a288fa8907 0x1ba24fc1311d45) (w 0x28a454244e5810e 0x127c0d644eb940a 0x3b1a290c093010e 0x3ce44da815b1aba))) (q (q (w 0x27042c0800711ba 0x289c60845398b72 0x127c29c81030286 0x23742c085b91382) (w 0x14ee45e8071000e 0x27222bac50116c1 0x277433e89db202e 0x27d46c385d50ef6)) (q (w 0x15d44e08ed70f52 0x264c0bb87bd1452 0x1c422881030286 0x26d40ad8fbf117a) (w 0x2374290853b1d92 0x114429d8545000e 0x14e42a2453b8a42 0x15d44da453988a2)))) (q (q (q (w 0x50c4c980db0c53 0x270424f85390206 0x14ec3b284e70912 0x1c400388dd08a2) (w 0x14e62508521117a 0x14ee29c8c1f1c35 0x114426c89771631 0x1b8c67b8f2e8ea7)) (q (w 0x27723b0c2ef0a02 0x3b5c4fa85d51846 0x1a9c4ed87611382 0x12244e48bd30d3e) (w 0x11443a986770cfa 0x234031810311ba 0x148445e82ef1326 0x307c7df81431822))) (q (q (w 0x1c29d81450a72 0x18c26388e480c7 0x264c0a2800708a2 0x307c7df853b0286) (w 0x1be459440638a72 0x18e29c8c1f00c6 0x234030837d06a1 0xea431544c780be)) (q (w 0x171429cc9db0a43 0x14f40818c110b02 0x1be424f8afd12ce 0x220229dc97908a2) (w 0x324c45e869f2012 0x1a2c242894b1426 0x276c59e83a90912 0x11442c085c30b8a)))))))) (q (q (q (q (q (q (w 0x14ee24f853b12f2 0x14f414e86fd098d 0xa7600384510a76 0x11444278eb30951) (w 0xf9464b89dc8953 0x140420389351bfe 0x272450982ed117a 0x19f424484851296)) (q (w 0x2cf43c384a90cee 0x171437e86f91382 0x2f9454b85810b72 0x26d424f854515fa) (w 0x25e414e81451e72 0x17841dd429d88a2 0x237479c89b502b6 0x22f42808071000e))) (q (q (w 0x18c0f789c103d6 0x3b2431443bb853a 0x22f41dd8103038a 0x18c0f781eb1382) (w 0x18e00388dd053a 0x28744f883331035 0x17844fd85750b4a 0x3a403889cf02b6)) (q (w 0x281455e80350292 0x1f1c4318a830f7a 0x10744ed81a11392 0x44c03881810f7e) (w 0x1c46e806311f6 0x6b42c08e9e838b 0x27c404680992282 0x23244ee429d9702)))) (q (q (q (w 0x160430b85d50bbe 0xeee00785231e56 0x1774203c8730dc5 0x45045ce82ef0b0e) (w 0x33e445e44898a02 0x419c33c83bb0912 0x2af44c881c5053a 0x218c54187c310fe)) (q (w 0x276c0d089c90f8e 0x1c40c087bf083a 0x237403188fb0226 0xf8c4f841c5800e) (w 0x7144bc83a71642 0x44c0c087c5102e 0x237403188fb00e2 0x23421b41c5800e))) (q (q (w 0x6dc8a0429d9296 0x29d479781b781b2 0x205440b8b830f62 0xeee28082ed1026) (w 0x6e40da8c092281 0x1ec406c41b58a02 0x60451387c30376 0x14041dd83e3036a)) (q (w 0x2a0c16d40d985da 0x1fac0ae8a75036b 0xc141308c050222 0x8441ac89c90cf2) (w 0x273c4c8852d0cf6 0x3a44bc82ed11ba 0x6043f181b48373 0x205c5c18a7518fa))))) (q (q (q (q (w 0x6e41cb8b211026 0x24c043899301d2 0x25e414e80d9117a 0x1c44e789910a5a) (w 0x1c46e806311f6 0x148c1e040d9838a 0x140417781b6836b 0x6d40d68093117a)) (q (w 0x1243f187c30f62 0x26442968a8305b6 0x40c0e28071139e 0x18c47d8111020a) (w 0x2772088c00711ba 0x276c4e481b59e86 0x54c3d683590ad6 0x215c3e38a2902fe))) (q (q (w 0x1c4081811110c6 0x3640e2800711ba 0x1ccc36b82608223 0x166433c82110c3a) (w 0xd5c4ed89c91532 0x2aa41cb87ad06b2 0x2f545a489930266 0x218c1c8830f06ae)) (q (w 0x1f0c3e38a070fd2 0x3c08881810f7e 0x237403188fb00e2 0x44606c81c5000e) (w 0xdac4c981330d95 0x1a2c2338099044a 0x71406c81111702 0x257206cc451001e)))) (q (q (q (w 0x105c26489611cea 0x3ee2088c51f1d92 0x3c4088826504ce 0x3ce401a894b1822) (w 0xd52088c0d9136a 0x9744ee823107f6 0x1f944508211202e 0x173c20e865712f2)) (q (w 0x2f2444a89db0992 0x407473a85d50ade 0x29fc4e486791ac2 0x11445e180f101ea) (w 0x3b2403188fb00e2 0x3ce401a81030a3e 0x2bc408880d9136a 0x26d479c851f006a))) (q (q (w 0xd5c1a940d981b2 0x56c0bb40f18722 0xf9473e88131706 0xc3c078897906aa) (w 0x21c02f8061117a 0xd40a48c11035a 0x1c46e800f0206 0x6c4da806300e2)) (q (w 0xab207ac0d91382 0x1e844358113076a 0x25e445488a30722 0xd541f28aeb1f92) (w 0x2644024805f00c2 0xed43ff405f939e 0x32a419c887b0226 0x18632a869f1d66)))))) (q (q (q (q (q (w 0x18401b805f0359 0x252c50988bd05de 0x19f434584851392 0x1bf437c8b3d0cee) (w 0x2bf44ed89dd0b02 0x3a146e482d11c36 0x2374228800f01ea 0x1d9403188fb000e)) (q (w 0x17e06c89c10eae 0x18652a87750c6d 0x44c0388f1d1755 0x14f42c0800711ba) (w 0x148c76f89db076a 0x17c5e1806311f6 0x17e06c89c108a2 0xe5c4ed85991c05))) (q (q (w 0x56c18783350f5a 0x2c7c39f40638bc2 0x36ec63e8e4a81b3 0x87457487bd10ae) (w 0x273c4c885df17ba 0xcc2a040f58cf2 0x27043ab876515ea 0x24f411889dd01ea)) (q (w 0x23ec4a5845101e2 0xd645fc89c9079e 0xc3c5ea80d9136a 0x237402f83bd0722) (w 0x150207ac00f000e 0x1d5c3b28033160e 0x2772088c05f08a2 0x5ec56487bd17ba)))) (q (q (q (w 0x1784031810302e2 0x3d40a981111382 0x2f5433c80d9136a 0xc3c1c888fb1392) (w 0x1c46e83cf06b2 0x17c00783bd1296 0x36608282da80c7 0x3ce451b81330359)) (q (w 0x18fc33e86ce81eb 0x11b42a041119392 0x1d9424685b7157e 0x52602f84510eae) (w 0x2ca446d86fd189d 0x1d940a48bc3091a 0x17c228800f0eae 0x2c1878c4e836f))) (q (q (w 0x1512009c00f0026 0x1144007801315be 0x29dc350880c8027 0xebc262833f041a) (w 0x174c03d89db0b32 0x26441088649060a 0xbb433b89c1139e 0x88a0ddc4d512f2)) (q (w 0x54c16541c59506 0xe5c4ed83d70e3e 0x252c17681bb067e 0x51434584f911f6) (w 0x1514248848d0206 0x3c76489b50026 0x17c00388dd08a2 0x18c4bc81b71382))))) (q (w 0x147c48089b48027 0x270400388dd0a26 0x6ee0098581036e 0xcd4106c3970cd9) (w 0xbb40098581061e 0x6dc4e0806312f2 0x43b 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,16979255381),(2,1135044006570106920),(3,1745049),(4,8322211925),(7,163),(8,15101239449),(9,1117013668162633780),(10,2040039),(11,117112150016204),(12,3579091739247999762454),(13,15101255893),(14,14020088513048997437500),(19,841892317138354110433968857093),(22,10920940892388331790341),(23,1032479776197290041062290268238),(25,16980385985),(28,1139537709519003701),(31,124807321944214),(33,1139534965237276850),(34,138555176222816),(37,841824919413230144708872814596),(40,8560280159231201837096),(41,1288081174635429895),(42,4686035998007330512925),(43,6936846558568276579038940627583052),(45,70124191552762044386181172),(47,16644743305),(48,77078171598917448884560032),(49,1117009818529759284),(52,136901949571124),(55,932352884737114247),(60,2213847999418284015624),(63,3300654586388159879863221498903696558469988356),(64,19948751844240868136501252),(65,9298199461774813888565),(71,9298280527665604337704),(81,126035128867268016761905172),(83,9445849982156366151837),(84,47189744013587044282383003896950980625),(85,127557308047369),(96,13825794191),(97,130302598054029),(108,32154218092819401747196446038640162437432397053956),(109,1044957173770649735),(118,12544200348019135275027),(119,1950106470964240409),(120,869285998420475956),(122,118211795271732),(123,1148541614467227795),(124,75566055071195379098902675),(125,6490685541978626338274668043575349),(126,102763306790158905553362969),(127,2398346968101550211080),(128,118207835963539),(134,1842030526073356337),(136,1135043460371873894),(138,6198808653876867432469),(143,176478126571607),(146,20771337599837721755763337266649415684),(147,136901815214132),(149,84122639949876),(151,86321663205428),(153,117107988783156),(154,1044959372122833032),(155,563003285909905468),(157,84122639835188),(158,120960574496901),(159,9445881521099196694690),(160,86321663090740),(162,117108525670452),(163,117107988668468),(164,1117016417478811700),(165,1148557009912299708),(166,954848893111279669),(167,7822122130718134927413),(168,139653010940118),(184,963853893275656326),(186,92368640942129),(193,1121502420893114420),(198,6789122481387425939589),(208,9335092916379678318617),(210,1153061707440677054),(211,8080543201828881580189),(212,1139547610023706843),(213,855785094337577092),(214,9798992004),(218,115461787836147964614287447),(219,1117016416941703220),(220,2765582357099699277342970870391633472020258824),(221,1117009819737718836),(224,1032467684872914422983616004102),(225,1139537164662710374),(226,1010278768699997415390159847453),(228,574467050008871253232602726532),(229,5111711971772292256281481385705525),(236,7268872950136102240388),(237,127557107761288),(241,122608030015634),(251,38387453529391985894891582),(255,4612122914324513988633),(256,127008022667411),(257,1139534415213011092),(258,8560158546095726952593),(259,139104932921569),(260,896314743211597958),(261,70126036425325599721046068),(262,6973306159609439330352),(263,1148541614467752086),(268,1315075283132653572),(269,1315079681447600132),(270,74961259957826110236295209),(273,8276203673190378826876190141726749),(274,11342749748),(276,11611185204),(278,11074052148),(279,774711505958502453),(283,32038674249289998237229062),(284,1324114368627269638),(286,32644834412672831897935889),(292,127558852419759),(294,1035923583082487942),(305,16712007833),(309,140202833830081),(314,14906410433264178700341),(315,2515281263158786803703400460992540),(316,307041168638452088749129302044),(318,1139533865390080096),(320,122113314269300151913193513),(321,4686022485558174400572),(324,102266259734690),(326,106115288473652),(329,123622995624126564679229460),(339,10330361342607443001361),(341,1044962122311327879),(342,487335526858814539588182753989248887717894),(345,1783483730917580844),(346,12013690932),(347,1720444884831576111),(349,123323420671528301392224322),(350,8052730660229118212312928069328921),(352,124825649438156246720233486),(353,1139511872137003060),(354,105016045478050),(357,101166815035444),(358,572025877991792693),(361,1044958823038181538),(362,1148544913472413903),(364,119687567144357779625836585),(365,3925075450783618377343316166826187305271738372),(367,175926222905361),(369,1441187617906696221),(370,1139547610023682263),(373,71637230530253048636776489),(377,123709488251087),(378,1071984270166966487),(384,1441288231475224636),(386,31434469571377318393446408),(390,8560289167529297346724),(391,1466420),(392,842263300809064500),(393,841892317138421679822616076308),(396,13577272069241694445609),(404,101716839407668),(405,103916265316404),(406,103916265185332),(407,101715899752500),(408,123705259704344),(409,11363433067675876794373),(411,828760198978109492),(412,846774597487591476),(413,136899130195991),(414,574472188423296518668015566901),(415,4612122911576070422557),(416,8560226106688616677511),(418,136901613322264),(419,70125888860400003864141957),(427,12953526324),(428,1892404),(429,12416393268),(430,16711622708),(438,15938549880221713530900),(439,138552828133500),(440,14906410433264178700348),(441,138548733771828),(444,1153061707776221399),(446,9150449853404493840437),(451,126035017979635242799349786),(452,7342632892738548441140),(454,109414159106183),(455,1017926228882333748),(456,106115691200564),(457,1711436586065240109),(458,1860056473280503873),(462,869295893421146257),(465,1711436584052023325),(475,1711436584051908637),(476,1000293939048493144324207673388),(479,9408852893623251124381),(481,1153061707440644256),(482,572017631654584368),(483,1139514621251829917),(484,106115557072948),(485,106115556941876),(486,74960521948451574077161524),(488,1148557006153908397),(490,103915459944500),(491,1139514621251829812),(492,139100905775156),(494,7084410015748688412725),(495,9298023808194401632309),(496,382498151756759435198178190410558715895828),(497,175926223011857),(504,1040449725516628100),(506,1589821251701121029),(507,1148524020670759074),(510,9408978994412817498272),(511,4612172442924828753937),(513,391842307055493139),(515,61147003082415714914838494917838635052),(522,77378373727300121684844689),(526,15385147560757058314260),(527,77077728877063524991549586),(528,9408884439714182652111),(529,4612176960270029594628),(530,12544348973407935283220),(533,7139717697535322614285582689419268),(534,5192928283521213328506563558080696),(536,633883637795466583818462560413),(538,12544348973408069525572),(541,1540300898059345987),(543,175934544551977),(544,9298167940976811319452),(545,950348591616016516),(546,124804368744580),(548,178125984538628),(549,4612068857383009550348),(553,959381083127873669),(556,8043739796118229385349),(558,58491711198742370810111272034475646996),(562,262470492332633250670230126598),(570,1040455223410811033),(571,104463873523764),(572,86321663098932),(573,1139528367697231896),(574,1035945575865442438),(575,1139528367697362984),(576,75566055071188231870718099),(577,136353803935839),(579,153933305790469),(587,15053020595190753755202),(589,1117009815575887900),(590,1135044010865295384),(593,53174799168554637821301394886822797337),(594,981902929958592655),(600,1711436586065436741),(601,5679337158002905149120721946222617),(604,187473242849367),(605,1076480171736342663),(608,623996739399240198822310617108),(610,4612172460517820276765),(614,74960485221607612618047638),(618,103366442385460),(619,1657384043480211504),(620,139103792021709),(621,1044958823239434373),(623,519972560685230347577418159904106148741164),(625,1126006022332702874),(626,113812608000135),(629,15237582622516214161430),(634,9408807865323961368719),(654,1540282755445891091),(656,4612100385330790998036),(660,136901815468084),(661,9335047913376740253780),(663,851275997957562420),(668,76171476635149101347184660),(673,1148557008301646014),(676,13208337187768711372841),(682,381133865190024195672912568119749062631442),(683,86321931657268),(691,8523265057948509159574),(696,436899747497435206),(697,105562780344361),(699,8560280159228584427653),(700,68725181423645),(701,10268745780),(702,119860593467525),(721,2150173130585465956269840052797468),(722,188022595969049),(723,2515281262251981731506388558430236),(729,139103053660317),(739,2398355985198288879636),(740,31433842382079911780335623),(742,1135030266232471708),(743,37782510824070576951500820),(744,77380550627775895078961308),(745,76473708738658527365038268),(748,4237604392511168465614293986215336967884095532),(749,309517956629025802519428153390),(757,1148557009844699232),(764,1153061709051338971),(770,119687567112829833253822501),(771,423386195406520339),(772,20771337609743962153329685008660799513),(773,9445881510650816430255),(774,628945177113802081976991719584),(778,1585320401457348625),(784,138554371612844),(786,124259109511301),(787,15237582619218283118654),(789,37782326356633688952086548),(790,762659318182941565120581632004),(794,1531277205459083284),(796,8523355143136806715444),(798,26643054691),(803,9150598487583883313180),(805,9150431838455087546420),(806,9408668234492180348980),(818,136349710696585),(819,828760197904244788),(820,1441220604597764125),(821,9445881505704490549398),(826,9408857406568056324258),(829,959370085729984564),(832,557140121105158535093331165341),(833,1540284404982276118),(834,257509664014224383754369138696),(838,1153061708313116865),(840,876630),(841,1022420481855488052),(842,1585320401323032655),(843,968380033495408788),(844,4612100396326712680468),(845,7933059319581075726472),(846,139654017507534),(850,1639378441399271468),(855,138554371571884),(862,75264192551169896521990197),(863,309517956960900548364993863684),(867,131407076245678),(868,8302039254097997709509),(873,1135011021691519029),(877,4058770142156972343376),(888,1878099459092267090),(898,13023869712942594465809),(900,9408852909568585900185),(904,4612240021110173220910),(906,1720444882952626235),(908,626464763342024317485643481222),(909,671089676631277593),(911,2398346971949840908308),(912,3579091732649453518865),(913,105015374389413),(920,17114325164),(923,1148554254690189364),(924,6896712543703496560642099014475796),(925,75263528234126235849465909),(927,106115623993396),(931,77078171648469690243096700),(938,517249969381982002508687944186045084901422),(939,15101288661),(940,8523395679379461972100),(941,9445881510652964102334),(942,14227914836),(943,139104865665236),(946,15101280465),(964,2515281262251981731508037960089628),(965,1751936540138848260),(966,1121513967912951894),(967,67103315818233075869073553),(968,193522570108945),(969,1823994134176776196),(970,3318039),(971,1842008532686258180),(972,127006948868228),(973,7637834838364650610821),(974,945894393560854487196821340198),(975,6789122479187260792853),(976,3547445),(977,14352044320389790793794),(979,864788446912544809),(983,3350797),(984,3481873),(985,3547409),(986,10920940888539705581585),(987,139102919499972),(988,1261054627659587589),(989,3514653),(992,9445881522747927412910),(994,3514649),(995,3547417),(996,1148557007093506210),(997,572010483352567861),(998,3416349),(999,1720444883556876353),(1000,1044962122311270535),(1001,3547421),(1002,3383583),(1003,3547423),(1005,3252517),(1007,3252519),(1009,1261055727171215367),(1011,139101174267956),(1012,3481897),(1014,3547433),(1015,14942340130748496445506),(1016,1783483730447679532),(1017,218258158952452),(1018,1819512527466643500),(1019,1842030525603495980),(1020,3252551),(1021,3318085),(1023,15385147558008749203476),(1024,37782326446705681499455508),(1025,869282699281612948),(1027,2150190453584585897409895756611588),(1028,1720444880805060655),(1029,37782953658532082238308398),(1036,3547457),(1037,262474421489161483201370275844),(1039,756685010740740136),(1040,983009019209995691254937231378),(1041,9408979025201693687970),(1042,6937277362911205783909408464011289),(1043,1022603457747123629831876239422),(1044,33551491928950896100589612),(1045,1764733055693061634021262897496068),(1046,116011228922022),(1047,886442145340542829720847048774),(1048,137454121795636),(1049,140204712927451),(1050,1044959372659425413),(1052,1535763211222482992),(1053,103365100077108),(1054,436899197473169428),(1055,1787965337157812228),(1057,1148554809277939869),(1061,14905446628856040898589),(1063,129755526799412),(1064,945862663279975253389777682526),(1065,1008886589873487968),(1066,106115489759284),(1069,7464233774709171003056370552799260),(1071,999917327729803417),(1072,1265563178176503830),(1074,1044962122311172231),(1075,15237506058024618049606),(1077,3449191),(1078,3481959),(1080,56494725384528361937416607972364173316),(1081,37480722203628425615786028),(1083,7859069662060276514856),(1086,314474553006017673191443873838),(1087,3481969),(1089,1878069769794920477),(1091,1860053722890649650),(1092,1134992872366907445),(1093,51177427936563469212387987540404125700),(1094,118209849327769),(1095,51177427936563469212387987541813526534),(1097,101166211055668),(1098,136354073264332),(1099,130302598029444),(1102,38387896264764402701156432),(1103,9298023796647515365416),(1110,1040449725382819993),(1111,9372081032905428041781),(1112,1153061707776245979),(1114,4612068860133399461917),(1119,1148541614467260563),(1121,15973802199),(1122,1135034664614502596),(1124,1148557008100139170),(1126,548888),(1127,136349710737540),(1137,1720444885033271343),(1138,14631420108),(1140,869298643609600052),(1148,3579060210201847570461),(1152,436899747228958745),(1154,8560302679977849061511),(1155,139101174472756),(1156,68725986926652),(1157,123323420585954960334299202),(1158,4575283464424686731308),(1159,9408852908468268966041),(1160,123709890871453),(1161,42374274429360187075673325697991147573),(1162,136901949448244),(1163,9445881522747994726607),(1164,186922681524277),(1166,140204713033921),(1168,3579082729295804809236),(1169,9408852910117939150934),(1170,262472608100405034158728986628),(1171,886463599641382996314285588558),(1172,122106193731505510781788213),(1173,720662262310944901),(1175,14021056788617746849869),(1176,6937213028115049209506926433067090),(1177,1445725307562344510),(1179,1044942876897771655),(1182,9408668237791386419350),(1188,15385147558008749203492),(1192,4685968444013859799102),(1193,1044950026273980580),(1195,9298113844446847803421),(1196,968379483269791796),(1197,1148554259388358860),(1199,115465624213968196417077318),(1200,122060220833942),(1201,4612122914325856165917),(1202,117108525670534),(1205,614065412204582456365148192788),(1216,886430054901574911579768283234),(1218,702645114753835061),(1220,4685909894469320687636),(1222,32644834489234025563234321),(1223,572010483352510493),(1225,136349240836228),(1227,68725651284013),(1229,846777896961876020),(1234,139103053717710),(1241,631415919036265032420110344324),(1247,529902414494705247877689942041),(1256,14647097636781151133702),(1258,1261054628464893974),(1260,1139535514053419196),(1264,12618036870511105556559),(1266,1139547057850679348),(1267,2892057),(1268,37782510954692559136563222),(1269,101166680875060),(1270,1720444885033271358),(1271,1540282755446382614),(1272,136348636086288),(1273,5756068781163868618805),(1274,9408852908468268966048),(1275,3468379737509561810964),(1276,3468379737509561810952),(1277,436896997308571656),(1278,1540284404713701401),(1279,11363577188362316300313),(1281,9445881522746920943823),(1282,3383639),(1283,3416445),(1285,4612235516962065334364),(1286,2039992),(1287,1387141674538803220),(1288,1720444884832018494),(1290,1153061706769506511),(1291,1013422626637553797),(1292,1148557009911914653),(1293,626465669888815046177879900213),(1295,193520556761168),(1296,828760198508224564),(1297,136897519943744),(1298,1153060608465920213),(1299,3579082704007037354001),(1300,3383679),(1301,1148541615004565708),(1302,38388006882168002063015965),(1303,4686035995259021279292),(1304,8560239617486022017077),(1305,123709488226454),(1306,5903665252851260752018),(1309,11363757328498918924313),(1310,11363487112521276694553),(1311,11363568183911840456729),(1312,101715093749800),(1313,1148557009912430812),(1314,38386863053418398359134228),(1315,140202431144086),(1316,1148557007965921468),(1317,869298643609600157),(1318,153937466564628),(1319,12416524340),(1320,1157565308677881920),(1321,1157562001888608320),(1322,1148554259522642124),(1323,4686022494356415168604),(1324,4685968444013859700798),(1325,136902486327429),(1326,117112082473093),(1328,140204713124072),(1329,3121461),(1330,999917325045055623),(1331,141295700901952),(1332,15237582619218283315238),(1333,3416405),(1334,29319919527918515348176916),(1335,15637610520),(1337,15503909030),(1338,3514721),(1339,3579091739246523285552),(1340,61146678563865985976694842920517632044),(1341,314465182133603519358027825172),(1344,1153061709319610556),(1345,193520556679197),(1347,1117016417277452433),(1348,139102516822221),(1349,1153061709319864508),(1350,122060220317831),(1351,1148541614467235975),(1352,175930383802428),(1353,4685896368825353805844),(1354,38388006922689403593130025),(1356,101166076821556),(1357,11400650854581838192669),(1358,33249445004553216240173104),(1359,120960574595205),(1360,1116976830227316788),(1361,262470492037476332793191841836),(1362,940927525705171359821822599188),(1363,93095995991450509312958484),(1365,968383332164452484),(1366,4686036004053637832752),(1367,77380550627781392973029529),(1368,572025879065534524),(1369,9335047913926496157736),(1370,77380587498732848208527522),(1371,1139527817807241364),(1372,37783433251346255580471321),(1373,7121271970452378763414),(1374,3416373),(1375,1117016417478811854),(1376,140204712779969),(1377,25692699239112873404039188),(1378,968380033495408775),(1379,14906410421716555120693),(1380,140200685658164),(1381,140200551743650),(1382,572025879065534517),(1383,210560839303216),(1384,77077323035185307281006745),(1385,3579082728199984545812),(1386,3514709),(1387,8560302681077964882056),(1388,9187523476188339896360),(1389,9150575969586484781190),(1390,3383655),(1391,7859209280796557885492),(1392,116010826121366),(1393,262466260059102798556430442500),(1394,4058752123909970722864),(1395,15384967400829850394653),(1397,4686036001304858837040),(1398,85838345315539249942134796),(1399,12349366422),(1401,1139537712472424501),(1403,37783433282875301464145940),(1404,14020097521897922011165),(1405,4575283460576396034092),(1406,14295908500),(1407,1445688469291941908),(1408,720660063086346385),(1409,53198639728292136364343429),(1410,4612122919274128515092),(1413,954848892909838389),(1414,1117015317967151310),(1415,9482747966750613733440),(1416,3121473),(1417,9335065932723656384674),(1418,15503892644),(1419,1441187618913329169),(1420,127558517170340),(1421,13023838211936069525533),(1422,1878069772278399068),(1423,14429642884),(1424,175926223011881),(1425,96217536315444),(1426,84122774061188),(1427,16712007732),(1428,14765695186),(1429,25692072022796618007199769),(1430,3449175),(1431,139102516387987),(1432,38387896242240905932324934),(1433,175930383802416),(1435,1531271707766267924),(1436,7084252354570109820981),(1437,9482770506747238678713),(1438,1135034664614461636),(1439,76171071437359852419358856),(1440,3449129),(1441,115465033918169381509677135),(1442,139102516387973),(1443,864795044049289269),(1444,104465953792135),(1445,1044942877569163397),(1446,91269733990452),(1447,11807303351597028188180),(1448,38387305946432195084689430),(1449,1153061709319626945),(1450,235853767778384),(1451,9482747942563035971624),(1452,38388006922706997926920272),(1453,1013428127349883027),(1454,3579091732646768853012),(1455,1148542164491976882),(1456,436896997979660308),(1457,631424682789104941212454092945),(1458,954848891298914397),(1459,1139530566922313934),(1460,3579091739247999860806),(1461,3514711),(1462,1044949475913769093),(1463,136354475008087),(1465,4685968444013859799123),(1466,9408979015305954599074),(1467,67103426737417438857805974),(1468,614088385411302512748458967176),(1469,1261037034399662085),(1470,9408979025199143075892),(1471,3925075450783760369066426662858031348259635206),(1472,12953387048),(1473,3449113),(1474,1711437685778513980),(1475,93095848417497919166758932),(1476,8264825944947502260245),(1477,702645110458195989),(1478,3579091735399373381661),(1479,37783433354950489835978772),(1480,2398355985748044693524),(1481,77682892871172651796045865),(1482,1148555905367113890),(1483,15384998935372755279892),(1484,4612235516959917514800),(1485,1585320401323089999),(1486,193520556818449),(1487,572025879401078837),(1488,12617850932),(1489,1335320),(1490,129757942939685),(1491,9445872497402972487837),(1492,127558516514868),(1493,15790975927630359339028),(1494,9445602263833815408807),(1495,1148557009174143191),(1496,228702781161532),(1497,9298167940976609992911),(1498,7933032305682778603656),(1499,193522570109020),(1500,1261030437330010129),(1501,4612100396326712680473),(1503,29319845709414273399365657),(1504,851272699623800885),(1506,10939957300),(1508,1139547059999383758),(1509,47152719137428306854846505),(1510,1148555359906676799),(1511,14610298737421724516418),(1512,9297843628468399939605),(1513,584376010969011970168549867573),(1515,623993416772075996859885322293),(1516,1711436584052219964),(1517,15385147558010427047996),(1518,124828379849043921597087831),(1519,3984965147614998298672),(1520,3394583760612538630164),(1522,138003005079700),(1523,1265559329550417942),(1524,136904298733620),(1525,62871743399174749788635270),(1526,11363577184513824161817),(1527,7121244947754700259380),(1528,1139548159443697837),(1529,14362550358),(1530,71632692171834957263872017),(1531,3579091736498750930966),(1532,869295895099056180),(1533,11363464594522804396052),(1534,1720444882952634419),(1535,114852564932259801674596356),(1536,11363577191111498047513),(1537,12544348967910376710169),(1541,7859069666459330330664),(1542,119861063303365),(1543,1720444883556819009),(1544,1116972981131706408),(1545,2398355979149095649300),(1546,2040001),(1547,14020088513048594522141),(1548,9371909852130196578344),(1549,11275124776),(1550,136903425425432),(1551,121510330744989),(1552,138001461330070),(1554,1044958822367002760),(1555,1720444884832018526),(1556,12544348966810663755796),(1557,262466865186185465618499870747),(1558,8782597827191265096180707438895157),(1559,38388006954236043609112624),(1560,14130701413602044952646),(1561,76473118361778427094761634),(1562,9150454343259219198084),(1563,117657945956485),(1564,14020088513049064382493),(1565,136904298733752),(1566,122060220833990),(1567,123709756727494),(1568,1139537163924963430),(1569,14430027923),(1570,136353871487108),(1571,1261090910469521416),(1572,1148555359034204353),(1573,139654620504151),(1574,1044948926157881479),(1576,140202162692303),(1577,2039977),(1578,62871448395393555678560389),(1580,614076596539639133972722679824),(1581,69521019982594984262156422),(1582,3579082725447514112020),(1583,13208422760010325221446),(1584,45037098881030268018663465),(1585,1153045213960839328),(1586,1153060607928934560),(1587,59485447805278895799877928466895962150),(1588,118210453332121),(1589,32702493099290399864425305673607471943172017504260),(1590,828750302903738501),(1592,828750302635278469),(1593,8338811121961370976389),(1594,1040435979876712623),(1597,1148524020201046182),(1598,1261030437598470149),(1600,1035944471051493460),(1602,17181909145),(1604,1044959369370869893),(1607,1261037035473543173),(1609,4612172457769041362985),(1614,4685968442362645954608),(1615,38387195225417763726524464),(1617,1148541614467727510),(1619,945894395663963468229256208478),(1620,13577375654783446548521),(1621,77077323035185856701276317),(1622,1148555358832672879),(1623,4686035992510108016669),(1624,995412629462950021),(1625,11806479192865823432745),(1626,1013431975707672733),(1628,981899629007347752),(1630,684626311486185496),(1631,15384967400829514850324),(1632,7932829618957179732100),(1634,38388006850642804537008153),(1635,954848893111279751),(1637,314470019275912684102266372134),(1639,1139516821281816738),(1642,869296994543485073),(1643,123314344747336099095494722),(1645,123323420585954960468361245),(1646,1720444885033402430),(1647,572025877991792700),(1648,15053020599039849799746),(1649,238052790771760),(1650,572025877991792688),(1651,138004548583588),(1652,4612172457769041207325),(1653,1720444883556851799),(1656,193520556802139),(1657,202317321011248),(1658,14942159953224739758086),(1659,3023129),(1661,1116998822943662096),(1662,15089733919008555704326),(1664,959381083128144008),(1665,193520556793941),(1666,153937332346899),(1668,38386973864503724162400276),(1670,77380661434360918649176254),(1675,124259109511332),(1676,175926222913583),(1677,7674638256169058181253),(1681,193520556802125),(1682,14647975849154721423385),(1684,623996741465658408674394505376),(1685,77078245408419438575181986),(1687,1711436584052031547),(1691,127008023158934),(1692,1711436584052072507),(1693,342311506039324676),(1697,1540314092198879314),(1698,9372080965826292457557),(1699,210015244607582),(1701,1071984270166999255),(1702,1945623766688825404),(1704,175930249584699),(1705,257506036793989630105254789128),(1706,31433842382078812268691464),(1707,1720444884026400827),(1708,981902929958592674),(1712,1117014767808692356),(1713,14430126215),(1714,1062977068563013765),(1717,1139547059999326365),(1721,8302034753246813429905),(1722,886432171444096440866301599782),(1723,4686035998008136097852),(1724,572025878663102524),(1725,120960709206164),(1728,31433842382079911780335624),(1729,1896029188494884872),(1730,1585335794821480533),(1731,127557309071495),(1734,1144051209650290752),(1735,3579091732646768836616),(1738,32644834489263166379917360),(1740,127008492937366),(1741,127557309087877),(1743,1441187619047645213),(1744,3579091739247865643028),(1745,9445881521098660233422),(1747,14899929223),(1749,1720444885033402462),(1750,572017632124346416),(1751,572017632325673008),(1752,423386197285609491),(1754,1468220762757849127),(1755,13208337187768711651407),(1756,193520556703823),(1757,12618036868861837647879),(1758,140202431144134),(1761,139104932864184),(1762,66800826099900788803485832),(1765,1265571975410614320),(1766,1441221704109490224),(1767,999917328065257639),(1768,11363757328497979400217),(1769,123709756727446),(1770,1013431976714281105),(1771,9335047913923944972316),(1772,3579091739247999860758),(1773,108202919607636519172038694),(1774,122060220809369),(1775,1153060609606516909),(1778,4612122919273994035229),(1782,9924825746548594450498),(1783,968382783885197465),(1785,13577290084191100600337),(1786,15089778950056423038980),(1787,950348592085876873),(1788,3984965147614998175761),(1789,1720444883556876350),(1791,4058752123909836505136),(1793,37782510954696409709248534),(1794,62569032400989367489888392),(1795,314470321581096005162735452204),(1797,563003285574426649),(1800,1153060606586691772),(1805,14765695124),(1808,139654687866904),(1809,1148557007496159389),(1811,1720444882952806479),(1813,17181909176),(1814,10810269458237556883522),(1815,120960709206212),(1816,77380661294714143345311906),(1819,1657439569220272176),(1821,118211795796103),(1822,563003285842878486),(1823,8191336271656999207062),(1825,120960574963845),(1826,1261055727976554521),(1827,2097401),(1828,139654620258367),(1832,120960574529669),(1833,131407076188334),(1834,127008023134361),(1835,1032535088612289500164357791764),(1836,1013430876867518624),(1838,114362497958021),(1839,11363577191111095369757),(1841,1148541614467629249),(1842,1148557007965921437),(1843,7564011843719496237213),(1847,1153061709319626942),(1848,123622995624126563605446660),(1849,17114800321),(1850,118211594543254),(1851,1148557009912316094),(1854,1441187619047546897),(1855,1148541614467727495),(1857,10330559509787341668357),(1859,122060220809351),(1861,118211594215559),(1863,139645426655299),(1864,139102651064525),(1865,1139528917520195737),(1869,9371905340287721914396),(1872,1324083581899038729),(1878,959367885968556165),(1879,1076486768604676274),(1881,138554371571901),(1883,13577299091389214629929),(1887,62871706577752443885592712),(1888,108207346826211459544408102),(1891,193520556802135),(1892,14765711573),(1895,115460348701902382260281454),(1898,101165808427143),(1900,140204713124024),(1901,1148524018992881814),(1907,887310291930628229),(1908,968375085223190663),(1909,1657454962382864432),(1910,2039961),(1911,16980582625),(1913,1153060609606656157),(1917,58337681405931764137042065),(1920,4686036005155297280092),(1922,15385147560759206117436),(1924,9445881522748464136354),(1928,16040902799),(1933,572025879065796700),(1937,15385147574503235821645),(1938,1148541614467629209),(1939,138549807710341),(1940,16711950529),(1941,120960574963860),(1942,17114800353),(1943,1261030437329993745),(1946,139103322169557),(1948,14430150804),(1951,1135030266232430748),(1952,1720497661725851751),(1955,14093884498193632993367),(1956,1116978477884252253),(1957,1067480668794552456),(1959,140204444549313),(1961,1148554809747972280),(1962,4686035992508765642769),(1963,1044956623343747208),(1965,140204444549345),(1966,17114833145),(1967,193520556744781),(1968,9335178530961348853917),(1971,122060220211335),(1972,127008694296791),(1973,1720444884026613847),(1975,2576128491667288936085707345477676),(1977,7139670653093562199254287214034988),(1978,1022438075987951764),(1979,193520556818509),(1980,108207052178212438181470291),(1981,307041168638461097597651427356),(1982,1116979029519540358),(1987,136904633532440),(1989,1135044009590882452),(1993,1139547060267884750),(1994,14899929235),(1999,1153060608667254963),(2001,954848886466486293),(2004,968389931314954393),(2005,122060220833945),(2008,1787965337627713540),(2010,119687567288493311217205314),(2012,118209849376915),(2013,9408965508355497230498),(2014,1067476821644779680),(2015,120960574529683),(2017,1540300897388216345),(2018,1071984270166999175),(2019,828750302635253896),(2020,1720444885033345086),(2021,38388006954236043810439216),(2022,28412966877232324765974536),(2023,1720444885033345121),(2024,1860056473481830497),(2028,7859141725702904152197),(2030,968375085693083784),(2035,999917327125627030),(2037,15089914069593136472110),(2038,572013784034975792),(2039,2150190453584401461496005454520324),(2040,4612122914324849532953),(2041,6490680590218210865775342848057392),(2043,1711436585126027349),(2044,62870046285209169761992837),(2045,3300654586388159899674493626128887334977028100),(2046,9445881522747390787746),(2047,999920077985456290),(2049,572025878662881333),(2050,7859182271293958594710),(2051,51344007512730298545539453113579569196),(2053,5679337159514763458467752835358745),(2054,138001461477542),(2055,14430150749),(2057,15089828501747556081668),(2059,1720444885033345118),(2060,140203303690415),(2061,9408911456361728376998),(2063,14905541226988472623148),(2066,13208422760010325221414),(2067,15680304479186335432745),(2068,7895909108658213396501),(2070,127558852821127),(2071,102770058298488782395449373),(2074,10330568516986596392967),(2075,140204712902849),(2081,1711473419906539573),(2082,1148524019798188182),(2084,869295895099048086),(2086,136900472274968),(2087,11363487112520941248532),(2088,1720444882952634415),(2092,1783483730447704105),(2094,119688268305299409180672066),(2098,487302628465918862920328353238210247467012),(2099,11363433064927097757716),(2100,1153061709118423233),(2102,1153060608398819533),(2104,13577290084189959888937),(2106,89464348038147043567673380),(2111,1062184593820149784537173893124),(2113,9445881522746383761570),(2114,1914090322020597808),(2115,981897982156013608),(2120,59243416400319521383055493),(2121,14020088505352482988085),(2123,14905446628856040955950),(2127,131407076245671),(2128,17614096554156082120668584884350394414),(2130,463924093772226582),(2137,9482747976646218530880),(2138,3579091711206292094993),(2142,77380661420840224095264902),(2143,16980582593),(2144,1076464776895651990),(2147,51177427936563469212387985891740778502),(2149,106115691282594),(2150,9371648620262064889941),(2153,136349106315345),(2155,8265145769249046364316),(2159,71334740861516989099909265),(2162,3911115110478942609412),(2163,1720444884831682607),(2167,13577375654783513796655),(2168,139101979517073),(2169,9408979012007553679517),(2171,9371990951566763212966),(2172,1116978479696093205),(2173,76170886807767536089759877),(2175,9408979015304142626978),(2180,2535563670042060123995713760043033),(2182,140204444229801),(2188,8560325195776425787526),(2203,2535563671855448907461402672087084),(2204,136902083084312),(2206,4686035998007800537108),(2208,193520556802065),(2210,4612122915425703338009)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2612989 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a840ab8b830aa9 0x131453b871f1026 0x26944ed83af0cd2 0x23ec4c988bd00de) (w 0x5140a38133144e 0x2644228821d0206 0x6dc4e0805f139e 0x1c46e80130b02)) (q (w 0x18e031897905da 0x26d407acd6301e9 0x2cfa031c1bb00c6 0x1a2c42782c30992) (w 0x114400980631296 0x24dc4c9401380be 0xce433d805b028e 0x13243578eb30546))) (q (q (w 0x51c626899280b7 0x1cf45e483390cf6 0x345c37d805b00c7 0x11443458225109e) (w 0x3c44bc405b80be 0x1244674806b00da 0x5140a3899311f6 0x276c75983390cf6)) (q (w 0x17c228800f00c6 0x1a7c02d894b0b02 0x1f8411c40638992 0x33d412c86df057e) (w 0x1ecc43f80d70cf2 0xbbc11e8a270fda 0x22f4431885d00fa 0x123c27c85050c3a)))) (q (q (q (w 0x1ae4c8804908da 0x22f403e83570371 0x16c4a580130a0a 0x5244e0800711ba) (w 0x1dc03d892480db 0xd5c16b81b917be 0x19e44c688bd01c2 0x11ac27885711392)) (q (w 0x3a4036848f08be 0x23ec44b806b0416 0x3ce45e485c5136a 0xcbc19586450d5e) (w 0x18c108822d0452 0x23744c88451001e 0x4c02f89cf000e 0x252c0a489c10b02))) (q (q (w 0x18e264869f00b6 0x1ae37d83291631 0x13bc1ab8fbb0f09 0x1c1445e406d89da) (w 0x123c27c85050c3a 0x16045e4874100da 0x372036c9c10cf2 0x10a421387691e22)) (q (w 0x35e3bf878707ee 0x31406b8da30369 0x22f42828c1f161a 0x215c3f68a290f6a) (w 0x13e425e861d10c6 0x27044e486790b02 0x189c4ee40c593b6 0x35e1f28acb101e))))) (q (q (q (q (w 0x11f447d83410cd2 0x37622f89c9183e 0x11b485e8fed13b9 0x25e43c382ed01ba) (w 0x276c062848f06ae 0x3ce433c89b500da 0x8a4197832b1392 0x1bcc31f8211045a)) (q (w 0x1ac031864f0cae 0x1c46e8451001e 0x5244e0801300be 0x3c02031c05b1296) (w 0x264a035c5df0d66 0x20c4291806d80de 0x218c3f687b5117a 0x27042f085810c2e))) (q (q (w 0xa4a062c67717ca 0x125c5c18821020a 0x13ec40985d71f6a 0xcfc33486a114ee) (w 0x25e417684c5075e 0x31460f88fb06ae 0x273c4c8845113b6 0x16c4a5858100be)) (q (w 0x2374320822d0422 0x26d40a489c1000e 0x18c009832f1e72 0x1fb483a87f0818b) (w 0x29dc431839b0756 0xbb45b78617057a 0x171447d835712f2 0xcbc79c89b5018a)))) (q (q (q (w 0x273c00388dd0422 0x5244e085810026 0x272433b805b1296 0x1b2062c0630cfa) (w 0x2f2419c867b028e 0x126c19c406d8e7a 0x1b44ed8eb3098a 0x1a7c2648df9117a)) (q (w 0x175453b406d8b02 0x23ec79f83af1b46 0x3764ed89c10b02 0x14bc1ea86c5027d) (w 0x3740a28c1f1076 0x276c3c3806b13ba 0xbb44e089c90b02 0x20ea06ec94b12f2))) (q (q (w 0x25e41768581041a 0x3141ab89c11296 0x3c6009814900b6 0x289c4c9806f1179) (w 0x3c408181470266 0x1b467380dd1792 0x3c187835712f2 0x1604009805f08a2)) (q (w 0x19f433b805b1296 0x1c46e80c500c6 0x3d202dc1491382 0x16e02d89b50a3e) (w 0x1a7c36e85a51051 0x2a0c4ed839b0ba6 0x218c33482e31642 0x1f1c502887f102e)))))) (q (q (q (q (q (w 0x26443de87c30f8a 0x25e417686790c1e 0x86c1cd8ffa80c7 0x205c3f582e31642) (w 0x712036c2ed0cf2 0x1e4c3ee806d14ea 0x5ec14981571042 0x252c4bc806318fa)) (q (w 0x1244e48a4f06ae 0xcb447d8993162a 0x5140a38133065e 0x4c4e789910206) (w 0x3b244da800711ba 0x2084111406d80b6 0x2a0c63e81572026 0x1bc06c817a80df))) (q (q (w 0x1be63e87e31506 0x41c44c984f90681 0xce434f822d0c92 0x276c1f283970ba6) (w 0x21fc33484111642 0x1144431885d1032 0x3cac29186fd0c1e 0x25e4176805b00da)) (q (w 0x10fa062c01306ae 0x1bc3e28063102e 0x14b41ab8979018a 0x273c00388dd1322) (w 0x16c76489b50026 0x18e4a589c90cf2 0x96c1188d430999 0xf941cb83390422)))) (q (q (q (w 0x25e417684111642 0x28144a589c90cf2 0x205c3e187e90f7a 0x3fca037c3570f8a) (w 0x19243a289db1c7a 0x3ddc1f284f90682 0x206442b84110c36 0x17842a6884d140a)) (q (w 0x273c4c88451214a 0xd5c4bc82ed0dea 0x3b244da89c90a26 0x8b44c9894b0026) (w 0x3cac29186fd0672 0x26d40ad805b00da 0x1c46e805b1d92 0xb428e82da818b))) (q (q (w 0x324c253845d0c22 0x2d0443f8a7520e2 0x205c34f8eb3140a 0x276c4078813102a) (w 0xcac1ec8b210caa 0x25e417680c5072e 0x23ec03787e306ae 0x14b44e4867900c6)) (q (w 0x237400989cf1322 0x3dd476489b5000e 0x3cac28986fd08a2 0xb64a5805b00da) (w 0x123c09a84e9002d 0x19f410584731f8a 0x18e2918451001e 0x18c01682251a2d))))) (q (q (q (q (w 0x11440368f2b1eea 0xe32016c05b00be 0x25e4176866901ae 0xe3c35389db06ae) (w 0x23ec32a894b002e 0x117c56f846d1392 0x51419786770d16 0x123431c86fd0df2)) (q (w 0x1d945948e1b15ae 0x16c01689c10eae 0x17c228800f0026 0x276c1d484c08027) (w 0x7bc4fa860c805b 0x1a7c4c2802d12f2 0x12645e986a708fa 0x30dc62d405b8206))) (q (q (w 0x409c4ee40638852 0xb41808913102a 0x18c4bc83a705da 0x18bc54f86550d3e) (w 0x2b6c0d686470c62 0x16c00b846d09da 0x386c37c85230206 0x4c003800f1652)) (q (w 0x19f44e4848d0036 0x1d9424a868b1296 0x114402f89c10eae 0x8d411990c6802f) (w 0x21a444d86630f42 0x1acc38687ff0e5e 0x1dd4346402d876a 0x18ac4bc802d13ba)))) (q (q (q (w 0x13b42778113076a 0x16dc55f88fb13b6 0x252c00b85810b72 0x19f4345845f1392) (w 0x1d9424a848d0cee 0x264422889c10eae 0x17c4e7800711ba 0x20bc6a640178026)) (q (w 0x1dc15683fb0f42 0x26444b0815302ee 0x317a02dc679139e 0x18e399872f0d9a) (w 0x37448338215015d 0x1ebc031889b0f42 0x1864253819f19c2 0x16c2ea895b0c2a))) (q (q (w 0x1eec0df81bd10d2 0x26d42e789791756 0x107442c87bf08ba 0x19e44c889cf0226) (w 0x36f4220405b9296 0x16c4e44063891a 0x26d4031845f08de 0x273c4c8894b08ba)) (q (w 0x1efc0d885810c1e 0x276c089841d10b2 0x89c1af820480b7 0x144445889f30f0e) (w 0x2de425e844112c2 0x114479c846f092a 0x3cfc009805f000e 0x1b634580170c1e))))))) (q (q (q (q (q (q (w 0x18a037c1370c11 0x16c03789b500da 0x1c46e899108a2 0x183c009805f139e) (w 0x6c42c089db002e 0x56c2f08e0280b7 0x5c00388dd13b6 0x23ec60f8c51136a)) (q (w 0x33f202dc58100b6 0x2402031c2930fc6 0x264403184970a36 0x2092036c4d1139e) (w 0x18fc4e4806f8b4a 0x1b44a5868b167a 0x1f1c00989cf08a2 0x3b1c42b8a0510c6))) (q (q (w 0x237400b8c51136a 0x381445e406d800e 0x2402062c2d705de 0x35e350872b0dce) (w 0x3b1c42c8a0700da 0x307c2e18c51136a 0x237402d83b511f6 0x4c4ed8017000e)) (q (w 0x11ac041405b8b02 0x31427c8fca80db 0x3ce423481c7091a 0x19e4359806b136a) (w 0x11444a5806d1392 0x276c00b801300be 0x307c02d89dd0b02 0x26d4234849080db)))) (q (q (q (w 0x2cf431f89c900d6 0x276c00b805f08a2 0x307c02d89dd0b02 0x1b4457406b8b86) (w 0x4c035867d0d16 0x3f3c088406b80b6 0x23ec57c88911452 0x114402d89dd00d6)) (q (w 0x16e4ed80170026 0x178450586e716d1 0x2492035c45f13b6 0x17844fd8bf700ee) (w 0x18c15d406d82b6 0x252c201806c8107 0x6b400f81430aee 0x16642c288fb1f7e))) (q (q (w 0x1a7c22f847300d6 0x2cf43278211026a 0x114431f867d162a 0x276c02f89cf1322) (w 0x16c76489b50026 0x1ae00388dd002e 0x1f1453a84870855 0x50c793894a818b)) (q (w 0x4231899300da 0x27244e789910092 0x5c4ed815b1c7a 0x26d4035800711ba) (w 0x602d8fbf1d92 0x27dc5fb80231249 0x8e2f0815b13f6 0xc8a036c59501ad))))) (q (q (q (q (w 0x206c08b848710c2 0x31444c802300da 0x26446e888fb0002 0x38f42f089c9139e) (w 0x5c201806b02b6 0x26d44ed800711ba 0x35e009805b1d92 0x2814062cdbb0189)) (q (w 0x100c06b87fd100a 0x4c4ed89cf1322 0x23740ad806b1392 0x26d400b85e1000e) (w 0x31206bc05b1d92 0x3d2400c40c596d6 0x27244ed84630002 0x1c46e815b00d6))) (q (q (w 0x3b244da80170bc2 0x13e4680400180b6 0x45c10a8b611296 0x4011883f08be) (w 0x31444c806d179e 0x4c02f89cf1322 0x56c8528e3d0bc2 0x16c76489b513b6)) (q (w 0x272400388dd002e 0x4c6d880d700d6 0x5c2f0800711ba 0x602d8ec9136a) (w 0x2d7200cc11713ed 0x6422f8d0109f2 0x4c00b811700be 0x23740ad800711ba)))) (q (q (q (w 0x56c46e4019800e 0x1c544ee4023800e 0x25e451482791cca 0xc143de82dd05ce) (w 0x85403c8b7b1aaa 0x644a5867900f6 0x1c944e781b10b8a 0x4c0d089c9022e)) (q (w 0x6600388dd0002 0x218c02dc7f719b5 0x1f1c1d8839f05ba 0x85463e80791aaa) (w 0x26444a5867900f6 0x1ae46e8117139e 0x25e41cb8a4913b9 0x1b9c51f8321184e))) (q (q (w 0x340422f854b0dde 0x185c30d858109f2 0x2af45028a2910c6 0x17c3df87bd0f8e) (w 0x4c0d089c9002e 0x391400388dd0002 0x6447d806b022e 0x237400081a11392)) (q (w 0x17840038013002e 0x27cc5da4019802e 0x3b245e485c508d2 0x7c00c89b51e72) (w 0x4c02f800708a2 0x33dc0bb40198002 0x1f417781530dc2 0x252c45e855f0d66)))))) (q (q (q (q (q (w 0x13e428284e71392 0x123433b867d0d16 0x314423489dd0922 0x3ce476481031792) (w 0x17c00388dd08a2 0x44c490406b8002 0x26d42c085c511f6 0x4c00b800100d6)) (q (w 0x169a036c00711ba 0x2dac7bb88a71ed6 0x13ac2a68dd910ae 0x35e85285df0d66) (w 0x3c34586250391 0xe9435240d988a2 0x2c8417688750dba 0x3644a5867900c6))) (q (q (w 0x22f427c90f111ca 0x26447bb8b9d0c36 0x6844e480170e4a 0x4009806b136a) (w 0x1ef4407800711ba 0x77a06cc87910ae 0x3643eb86b1179a 0x158c2b48717109a)) (q (w 0x1e244ee806f1eea 0x2d448528f770206 0x17845268ec7143e 0x6c42e28fbf02b6) (w 0x273c4c884510a5a 0x6844e480170e4a 0x1ef403589b50002 0x2374009897910ae)))) (q (q (q (w 0x57441540d9800e 0x5ec0c08b2107c6 0x36447d8113074e 0x64009899112f2) (w 0x1ac4da800711ba 0x336a06cc7bd101e 0x27742ef80dd9ce2 0x273c4c88113206e)) (q (w 0x237400c80010026 0x5c03589b5000e 0x3c606c88570f7a 0x1e2428d815b01ad) (w 0x177c30b861b09f6 0x3c447d8e2313ba 0x2644296885701b2 0x272400b8725139e))) (q (q (w 0x237400080130342 0x35e03589b5000e 0x3662ef86b309d5 0xc9c5418e2d0431) (w 0xbb41748abd10c6 0x5ec38f87bf0f8e 0x3caa078c113074e 0x206c28984ff0e36)) (q (w 0x17844fe851d0a9a 0x644e7806d0d06 0x40d089c9002e 0x35c502806b136a) (w 0x56c00388dd0026 0x1c46e806b136a 0x1ac01189b480db 0x40c55b88fa8047))))) (q (q (q (q (w 0x15340bd80f10a26 0x218c3e38023214a 0x1e5c4e78ce10c36 0x36ec4c880190a3a) (w 0x175400081a11392 0x5c03589b500da 0x1c46e801312f2 0x1ac4da8a050b4a)) (q (w 0x542011c00711ba 0x3bc43140d78c1e 0x35c71188fb19b6 0x36ec28e87970046) (w 0x644e78991140a 0x4c0d089c9002e 0x26d400388dd0002 0x8e03685d500d6))) (q (q (w 0x35e47d811301b9 0x4c4e789911c46 0x215c3de80190002 0x237403589b50046) (w 0x5c03685d5000e 0xacc083883e81bb 0x2c8420883a5149a 0x273c4c887e305da)) (q (w 0x158c47240ef92f2 0x14b40d890f10b4e 0x340427680d70e4a 0x264406e80ef1296) (w 0x4c00c805f139e 0x185c3de880f0002 0x13e45ce88bd1eee 0x8c42b861b09f6)))) (q (q (q (w 0x1ac4da800711ba 0x54400b806d0baa 0x5c307806b00da 0x94c7f783228027) (w 0x54c51e8068802f 0xf9437487a101b2 0x254452b886310ae 0x2df200cc6b30c2e)) (q (w 0x39dc1f28d9f06ba 0x29d41cd805a8047 0x229c206828f05c2 0x1acc60783ef078a) (w 0x240c4a38023129e 0x24e400a89451276 0x8e2f0894b182a 0x16e2f685f50b45))) (q (q (w 0x303202fc2290671 0x263c473406b8c06 0x305449c8c0b10ee 0x3d744a5406d9296) (w 0x253c0368afc81af 0x147c00d894301ae 0x11442728ab280db 0x1acc6d781751d92)) (q (w 0x6c06b8943129e 0x305449c8015128a 0x250a036c94b00da 0x252c036808f0036) (w 0x401c44d839280db 0x252a047c70d0f42 0x1d9431740d78d0e 0x252c3bb81a901bb)))))))) (q (q (q (q (q (q (q (w 0x2ac43b8894e81df 0x3754287889f0c5e 0x305449c8015128a 0x22c406e40f1929a) (w 0x5d4672894f0ee2 0x54077894d01e2 0x1b44a08c151272 0x35c56c40ef9296)) (q (w 0x250444f8cdf0c1e 0x305449c85b900da 0x3bc2db894d1296 0x250408f802281af) (w 0x240c7fe858100da 0x35c4a180050ed6 0xb841dc40ef9296 0xdc41d5839b1096))) (q (q (w 0x215c30d84fb0fde 0x2bfc13a40f1901e 0x1a43f78113074e 0x1ba437383e513c2) (w 0x13ac613875102a6 0x161c0788a051452 0x251c35980190b2e 0x250400a89451276)) (q (w 0x252c60a893900da 0x2f7440780228033 0x231c131867706d2 0x25140028c190032) (w 0x1b44a0894b002a 0x3bc4a780d71286 0x2c9c518853c8047 0x17145a2868708a2)))) (q (q (q (w 0x250c002802311ce 0x375a011c94b01ae 0x2c9c4a186bd0032 0x114401185d5040e) (w 0x29844a78007118e 0x252a00cc94b0d0e 0x1a1c028406d9c8e 0x250c036861f0c46)) (q (w 0x8c4a58019000a 0x8e3438b268033 0x24e44a58ab10752 0x7b40ba8b3280a3) (w 0x1465c0805080db 0x1b7206bca290f9d 0xe94174831f0532 0x3084745824c81df))) (q (q (w 0x102c1cb87450dea 0xfb487782e10d3e 0xc429940f18562 0x1f6c08d8bed0c5a) (w 0x3d637586ed0fe2 0x25044a38981209a 0x1a400c893f0012 0xe641f4840c820b)) (q (w 0x196403480f1020a 0x20644a0894b0d66 0x228453588a90f42 0x229443f88a310d6) (w 0x25345c089390f9e 0x14400c893f0012 0x332c750817681e3 0x1fc407a811b0fbe))))) (q (q (q (q (w 0x77c1cb8383024e 0xfbc5998a9105c2 0x54c58f816b118e 0x25044a586b3128e) (w 0x206400c893f0012 0x22a43d087d70f8e 0x4163e788a114d6 0x332c32e8059046d)) (q (w 0x252c07a802280b3 0x228453588a90f42 0x1f3c451886b00b2 0x6449f89470d66) (w 0x252a02cc94b209a 0x8a429440f59dda 0xd7416583d70512 0xdfc07a88c71802))) (q (q (w 0x252c00c893f1206 0x164170841081eb 0x41407883e501ea 0x1f3c45487a11032) (w 0x1444a68b811272 0x1b7414d8dcc80b3 0x2064359805905d2 0x1f3c452887f1152)) (q (w 0x7da02ccb811272 0x81c4a186b307de 0x25345c089391296 0x14602c867700a2) (w 0x1ba41cb89ff07b1 0x421a02cc74b10a2 0x290c30186010d4e 0x252c002882308fe)))) (q (q (q (w 0x1444a780191206 0x3d62cf8c3881e3 0x3c44a18f2d1295 0x4142028c051129e) (w 0x11345ad40f187da 0x136c3e8848b103e 0x18fc4818f690eca 0x1442082c46f0cfa)) (q (w 0x32e4274803712a6 0x44622a8d9b0922 0x207c43284bb0fa1 0x19f431f8c430222) (w 0x446082846f1186 0x253a028c0511835 0x15841a485e716be 0x29cc31f85d50a4a))) (q (q (w 0x444082894308de 0x844189411180a2 0x46c3278651088e 0x4ce2f38942823f) (w 0x4ca09acb570ab5 0xcaa09bce470eee 0x193c32884551782 0xcac01b8bc0828f)) (q (w 0x11343298509092a 0x4520a3c1471d66 0x1f1c463817700da 0x226c0c380711032) (w 0x1cb42848fbd092a 0xe5c34f8eb30c86 0x25343868019127e 0x15fc3b2406d82a6)))))) (q (q (q (q (q (w 0xf7c01b838b092a 0x195c1958bc1054a 0x421c07c8444822b 0x1b408a844d08aa) (w 0x1be4179855b1d0e 0x4dc3c181470de6 0x1a1c3a480510baa 0x391c60a8939141a)) (q (w 0x2c7c2ad406d9296 0x2b3449c40f98df2 0x3e40938115982a 0x1442ea86f9026a) (w 0x252c7238111128a 0x454593406d80da 0x251402885d5026a 0x252c72386870222))) (q (q (w 0x1134482813281f3 0x36e2ea80db1ece 0x1154343834714b5 0x356401b8f4a8223) (w 0x115432781110ca6 0x149c29280db0886 0x252c343806d01f2 0x1b602885d51206)) (q (w 0x208c343800515b1 0x253c02885d51206 0x250a036c06d1296 0x11fc4a580051e5a) (w 0x253a06dc01900da 0x1b44a080db0be6 0x32bc004405180a2 0x149c0b6856080db)))) (q (q (q (w 0x16042f3895081b7 0x544a286b300a2 0x1207cc3ef1296 0x3e44a7894b1eba) (w 0x1b9c7a08f78800b 0x2e0449c40f98d66 0x40c19d4005800a 0x2e141d489ef0a62)) (q (w 0x228c5358a07165a 0x1442c08c271142 0x251460a89390a2a 0x1a1c56c870d002a) (w 0x24fc00480051296 0xbc00441118032 0x231c08d8b26805f 0xfb44058eed171e))) (q (q (w 0xbc4508a111aae 0x145402885811276 0x243868c151272 0x17a400a89450d66) (w 0x1a1c56c81110bde 0x1400c893f1296 0xbe1ae894a8033 0xbe0178a0d1295)) (q (w 0x3bbc56c81151299 0x2514017894b0d0e 0x250c00c8941020a 0x2a6c72f4005800a) (w 0x2b5429a86ef0dce 0x20cc06e40199756 0x1462fe802f8eda 0x12082c50d1ae5))))) (q (q (q (q (w 0x17dc44a411186ea 0x3e8c5c588d0822b 0x1f045a38742824f 0x5a454641338e2e) (w 0x323c3c98280826b 0x237c1d48b20826f 0x28a43ce41479196 0x157a0a4c6b315ba)) (q (w 0x2e8400241518d02 0x76387801c82eb 0x544ed85910eb9 0x255c47e41878cb2) (w 0xc4dc41a196ca 0xc45c41a99356 0x1ec03c41b5916e 0x112456141b7822e))) (q (q (w 0x3b428c87fb0b1e 0x6dc09b82810616 0x204456a807900ee 0x20143e2817b157a) (w 0x8940024079864e 0x126425085ca81db 0x14046e58f2e8373 0x1de43c68e2a8377)) (q (w 0x2b946168884838b 0x1e20e3c2ed1d6e 0x327480f89290426 0x71c27d86110fde) (w 0xbb433c858f0b06 0x368203cc11b0d66 0x2e0c39c41c796e6 0x3ec408881314d6)))) (q (q (q (w 0x3fb44dc40fb838e 0xbb400a89af1db2 0x7260e2896f000a 0x13ec39d811b01f5) (w 0x260c4d88dff09fe 0x234c00282ed0cf2 0x1acc0e2896f17e6 0x1cea07dc015135e)) (q (w 0x2fcc469800500f2 0x26c44c18015135e 0x3ee0e2896f01f6 0xd740e2873b12dd) (w 0x39bc2d941f78392 0xe5c1f288f10296 0x29ac5908411205e 0x221443d88190f42))) (q (q (w 0x7144b7800505da 0x2e5c40842058ed6 0x290c1cb85811642 0x4fa103c76b1516) (w 0x1a7c36e86b10d52 0x7dc08d8205040e 0x3ec4dc87170ed6 0x19e448d81c906ba)) (q (w 0x25bc1768015135e 0x145f988d3038a 0x3ec77789ac81f7 0x48400c40fb98a6) (w 0x4fe13980048033 0x71609582b5066d 0x5ac0e4c3910e7d 0x2c8a0fbcbf318d2))))))) (q (q (q (q (q (q (w 0x5a44c9420582d6 0x10d4004416582ca 0x81e2f0899e82d3 0x1532105c013134d) (w 0x15ec429420d8be2 0x2704034891502c6 0x21541e4891f2196 0x8645b283cc8433)) (q (w 0x21541e5890706e6 0x1a448a8b248433 0x2f14865857b0432 0x269a034c8550792) (w 0x1c0344219983a 0x15ec467819080d3 0x1a45f481f5051a 0x7d41468ed480d3))) (q (q (w 0x4ac56481ac843b 0x6b2112c0690276 0x1a409d812b043a 0xa340c18ed4843b) (w 0x1a409d812b035a 0x2489e89c08257 0x4ac11289dd1542 0x8740fb80690206)) (q (w 0x226044800480d3 0x305a095d10d0009 0x1dcc4e2413b8e1a 0x1a2400241838efa) (w 0xed42cc873283ef 0x2e8c6b18cc0843b 0x12112c69b02e6 0xd6c326423784de)))) (q (q (q (w 0x1c646ac423982d6 0x8f6238851f1d22 0x976300860311c9 0x1e6a130cce70e89) (w 0x1714295426388aa 0x9be00a90b284cf 0x17e2139c5fd1245 0x300c00442758ee2)) (q (w 0xa062738b0c84f3 0x220d3c287034d 0x50c22c40fd81fa 0xa3e30182d4851b) (w 0x22149ccc50011 0x3c8c00442999b0a 0xa760f584148537 0x2fba152cb050011))) (q (q (w 0x19e42a442ad861e 0xaf61ad8388856b 0x1d6215fcaef1575 0x1a44ac42c3801e) (w 0xb5633c831885a3 0x34aa16dc00f1865 0x1aec43e4287850e 0x28e1d480a285d3)) (q (w 0x294a179c68f0d7d 0x46c5f043019642 0xc6628087208627 0x62013c119004d) (w 0xdec0024019876a 0xbe617c80048653 0x1217dc2fb0009 0xbfc002421f843e))))) (q (q (q (q (w 0xcae33f800485ff 0x12196c68b0009 0xddc002432f86ce 0xcde1af8004866b) (w 0x1204dc09b0009 0x284002409f813e 0x25604a80048143 0x12048c0910009)) (q (w 0x2340024085810a 0xcee1b28004811b 0x1219fca4f0009 0x8fc002423b8476) (w 0x90e1218004847f 0x12110c2210009 0x2640024227844e 0x99613280048133))) (q (q (w 0x12120c2410009 0x9c4002426984d2 0x16136800484e3 0x8ba126c24f0499) (w 0x93c181422f849e 0x93e127837c84db 0x137a181c3a907c1 0x19e401643418d1e)) (q (w 0xd1e2c28cf0805b 0x8ba1a4c7650915 0xd7e329864f0552 0x1c1a1b2c2430ce1) (w 0x1c4b643298652 0x6240c5813e86cf 0x62e19787068313 0x12a1b5c23b1495)))) (q (q (q (w 0x9040d6404b8dde 0x945a7888a86e3 0x27541938181009a 0xf644bc82b10236) (w 0x273c1cb83d3078e 0x1e843e38819125a 0x12bc25a8bbe804b 0xdce1cb858f037e)) (q (w 0x34c667840912f1 0xe5c3fa80af0562 0x34e010892d139e 0xa5c204832713c9) (w 0x6741b980d30522 0x1e2c3c987ab03a6 0x6fc0de802101d6 0x6040bd804d0b26))) (q (q (w 0x1f4c01288fb21f2 0x5cc40c87c70f42 0x36c0d64021872e 0x13a4279902d1a36) (w 0x18fc461867d0d3a 0x547c3402588de 0x229c437895e81a7 0x12644968e3e81b7)) (q (w 0x164484940eb8942 0x43c44ad878e8523 0x11c41208dee86e7 0x2840b581931efa) (w 0x13ec34a43758676 0xdee350844886ef 0xdf6113845521f5 0x2b6a08ac5fb0229)))))) (q (q (q (q (q (w 0x147c2e28ab71ac6 0xe0e87888bc86ff 0x1a9c2e94389973a 0xe244318021080a) (w 0x270424c8d6b1322 0x90c19b8c7a8043 0x413c3f987f08713 0xe3e22f83648717)) (q (w 0xd321c9ca050b49 0x174071439b8482 0x4b4401405d81ce 0x6540b381ac81c7) (w 0x58c07143ab9f8e 0xeac5a481ac81c7 0xa240d181ac8773 0x6b2123c2470496))) (q (q (w 0x31c4562824b8252 0x5ac1b081e70d2e 0xef610f82688777 0xd4a1e0c0890449) (w 0x6521e6c24102de 0x3ba412543cf8136 0x6460b581950322 0x7543a7424b98e2)) (q (w 0xc840de86e903a6 0x1f446cd81ac83a7 0x19f431f869d09d2 0x1d240eac46f1186) (w 0x32c472843d98402 0x36f42d889b287bf 0x9321efcc5107be 0xc5c7dc834f0802)))) (q (q (q (w 0x28404581ad0402 0x25e0b58193012e 0x267a194c1f70651 0xf86081811b1e72) (w 0x139445d881107c5 0x14f42c08c1f0ffe 0x25c41d488c50df2 0x1a1c22887731b0e)) (q (w 0x50c09881ad1c8e 0x1c944e08103028a 0x50e61581bc8263 0x5160b382411db5) (w 0xcac31f82271069 0xfde72189f282cf 0x2c844088abd1cad 0x11443438f4f12e2))) (q (q (w 0x62a201c3b50226 0x100e201818b83ee 0x10262018f5d1385 0x75220ac45f0059) (w 0x8c46ba42018402 0x28a46538ecf0baa 0x89220bc6b315ba 0x147c1b0800b1dd2)) (q (w 0x147c08883c0844b 0x90c570400b8016 0xf0619d816b1caa 0x10a651488271bf5) (w 0x391a215cfd90755 0x2b3c3a644358f06 0x10fe37c835e886f 0x194c32b82eb0619))))) (q (q (q (q (w 0x1c8c13842eb8d0e 0xa22186c35306a2 0x2b2c18a83530476 0xebc41c4441927a) (w 0x1acc0474445966e 0x11260768a98811f 0xef222cc3172089 0x19d40d682f9012a)) (q (w 0x90c37d86fd062e 0x2560888389028a 0x19ba088c3a1141d 0x90c36086fb0656) (w 0x116204ac0950712 0x3bb44e0416382c6 0x11661d49108877b 0x5742318be72069))) (q (q (w 0x1ec10a868488bb 0x5246ab880688cf 0x407c205880f1452 0x102e359867905da) (w 0x2af43e28811026d 0x1e4c205904f100a 0x4de176867908ce 0x1a1c228843f0a79)) (q (w 0x23a411d82ac8817 0xcdc1e642ad8792 0x39740d643c987f6 0x11ae2938a651bee) (w 0x11b62dd85ab11c9 0x25b215ec2bd05a1 0x285423542d18066 0x2ebc23684f71406)))) (q (q (q (w 0x3c0288b130bfa 0x8ac22d8ce688d7 0x694472422b8d56 0x7bc21841a58eb6) (w 0x18cc2d487648863 0x17fc515445b8c6e 0x3aba22dcc6308b6 0x31243b3846f0dee)) (q (w 0x17f41fd8e63066e 0x2dc17d82ae88db 0xaa409f44718442 0x87c1b842a38546) (w 0x5bc449421f861a 0x2b1a154c33f0482 0x43424b430d87ca 0x43cc7798272821b))) (q (q (w 0x3f721b8c7170eda 0x1a8441444738676 0x143428388e488fb 0xabe05f82ae88ff) (w 0x1c5c56083d30859 0xefa216c3fb0ede 0x13ec6dc43bf866e 0x20416f87f0890b)) (q (w 0x9c68281591f62 0x46c5a78c011232 0x11ae3b6846a8103 0xcec1d5cc6d0755) (w 0x11c2243c1e90142 0x115484844718d52 0xdf6196837c8913 0x1a0215ec2bd1e49))))))))) (q (q (q (q (q (q (q (q (w 0x37540f684930b5a 0x123e007850f013e 0x29e215ec00f0579 0x1b8a248c5890e52) (w 0x124e7fb84d70bb2 0x745e786a10e65 0x2f64212449ba0ba 0x10962c88a6b140e)) (q (w 0xd2e1a582c504d1 0x1c745ca80cf11c9 0x2a0447240cf801e 0x3c3b787c906f2) (w 0x87c17c8188893f 0x5ac44680970882 0xcdc00780a102c6 0x87e17f8efa8313))) (q (q (w 0x27c10f836b04e1 0x11b204fc33705fe 0x87e3ba8e6308d2 0x6240d684552231) (w 0xcb40508163028a 0x81c7bb806e828b 0x23520c4c99f1346 0xcec7f3436b877a)) (q (w 0x76c47243bd82d6 0xcac0508dbd051e 0x16cc2e541db88de 0x23245ba8a810c02) (w 0x1dbc48b800f21fe 0xe2437d836488d3 0x1bec1e8867486cb 0x90c1c4860b105a)))) (q (q (q (w 0x11b63b783fb066e 0x1404536879f1bb1 0x252254c5e10a2a 0x43047dd4095801e) (w 0x373a25dc27b0802 0xd4c1a787691ca6 0x413c25144c18976 0x131e1fd885e898b)) (q (w 0x291c58f80931605 0xa1c3b48cd51e22 0x13260f583fb0e3a 0x3c4406084272035) (w 0x3061fd80df01ce 0x24c0438f950359 0x3040b7866a810f 0x239405c850b17d6))) (q (q (w 0x3060f583fb0992 0x1bf405b84272091 0x13d45bb80df01ca 0x12640f583fb0cd6) (w 0x3eea05bc5050942 0x37c17e8f11019e 0x2dc58f80b31a36 0x21c06084990a0a)) (q (w 0x1bdc26040b783d6 0xd54167824c8183 0x33e37e838d0ed2 0x2232072c16b1b31) (w 0xbb4262424d86c2 0x18046e78042871b 0x9445f6404391ca 0x18fc33e84d884a3))))) (q (q (q (q (w 0x1214681900a884f 0x128653a84999ebe 0xb1c3d344c58f8e 0x17e1ea805e858f) (w 0x5462fe8a4702a1 0x1222163c2c701bd 0x18da1eac22d0126 0x20cc632876504e6)) (q (w 0x1dc41f42738eda 0x3774067855e8913 0x165469140cf82d6 0x16fc5898c548993) (w 0x20cc13980510eca 0x3e546d381ad0a8e 0x11a424f42738bfa 0x127e22388ac88d3))) (q (q (w 0x24ac33e902d0359 0x5ac23b44cd8c7e 0x135e118835488ef 0x6b226dc3a11a5d) (w 0x1562042c0850122 0x147c748825d047a 0x1a6c5554091801e 0x5ac0508ead0aba)) (q (w 0xd3a11ec51f0676 0x4fa060c00f0182 0x137e04c832d044e 0xbb426484851fe5) (w 0x2c7c0d54347868e 0x41c0ac8b7e8357 0x2ce2264c18102fe 0x43344d544e98752)))) (q (q (q (w 0x13be113865689d7 0xc8e1908f7b0645 0x13c6197833b11b9 0x972184c3090b8d) (w 0x208c3b587171de6 0x29ac04089d489eb 0x216440c87c70f42 0x46c30d8d8f10c6)) (q (w 0x2e0c01381808a0b 0x204c7d88abd14d6 0x4345638c131022 0x46c18487ef179e) (w 0x179427d85048a0f 0x70410b83248a23 0x20440ac8fb1157a 0x2a8c7f584130e3e))) (q (q (w 0x13ec6708bcf021a 0x3fac38f41c18236 0x17940ee8cd7021a 0x2372086c1c10a0a) (w 0x16210bc18b06ea 0x215c34f87a11452 0x13ec30d86db10c6 0x439202cc6b30bc6)) (q (w 0x2af465f83270062 0x20643d08b4e8063 0x3fac0188bb0864b 0x14442c7858319ae) (w 0x26444e782170236 0x160c1f3810c8063 0xc410b811b0b1e 0x1e2a018c991139e)))))) (q (q (q (q (q (w 0x12c31687d902aa 0x9c026811b1322 0x2af45358b830302 0x104460988111026) (w 0xb841f582170236 0x3c27a40278062 0x82c0c580268063 0x208c353825c804f)) (q (w 0x62c013404d9486 0x4364c789dc804f 0x23ec4c7809113b9 0x9c47d8593134e) (w 0x4cc35683dc804f 0x208c0a5876b04ba 0x24600780151486 0x269a013c18b004d))) (q (q (w 0x276c2c881338002 0x9e0c58027042f 0x2f3a099c7250265 0x41c24284c90912) (w 0x9742268aa5022e 0x1a1c4bf89a30baa 0x2e0c4088a07157a 0x2c8440b8a751026)) (q (w 0x3b242c890031356 0xea42c085950b0a 0x20fc03b80fe87bb 0x41c2428bcf1f62) (w 0x6b400f8455154a 0x29d41ee8da71f2a 0x204440b8abd140e 0x268c1d486871642)))) (q (q (q (w 0x16542c28ec912fe 0x164409985910b02 0x3a6c47040ff804e 0x35ec22b825d2006) (w 0x8640078fff1c5e 0x16042c8859901fe 0x29cc210804281ff 0x11bc31f867d084e)) (q (w 0x77484b871e8087 0x17943f7850707d6 0x1f1c4ea41338236 0x1e120eec88502a6) (w 0x29cc1678ba70086 0x23ec30784051186 0x4c4d389c90b26 0x3c2c080ff13b6))) (q (q (w 0x1c7c0a984ba8087 0x3c38b8397078e 0x13040ee86dc8433 0x3eec565869f0d62) (w 0x101410c8bf10ba6 0x3c38b811b0c1e 0x774010895a83bb 0x10140b9824f0c1e)) (q (w 0x160433c82ed0cb2 0x3fc4ed859311f6 0x10c4d3807913ba 0x273c4c880270026) (w 0x26444e782ed0266 0x269c2c78583004e 0x413c20340218026 0x204440a8abd10fe))))) (q (q (q (q (w 0x79458041dd85da 0xe644148ae483cb 0x8662808319074a 0x2394565844f18e5) (w 0x3e5437c8df7035a 0x377409a80eb019e 0x79445e82190baa 0x27740b58717148e)) (q (w 0xbb432c89911fda 0x9c081800f0cf2 0x163c2c180ff13b6 0x10c105859311f6) (w 0xdca127c02111ba 0x774186425d801e 0x17542f280cf0fde 0x97445e85010432))) (q (q (w 0x19e432c8991139e 0x3fb44ee871702d6 0x3ada10cc9db05da 0x20540ee887f0d6a) (w 0x3fc10c41dd8cf2 0x164c47d858f0b06 0x237401380430416 0x92a010c24f0042)) (q (w 0xe64703404386d2 0x271c3e58daf074a 0x23d401889cd1316 0x1d742c185930b1e) (w 0x9c2c082ed1d92 0x8400a80ff1396 0x92e01889aa8433 0x92a127cec91351)))) (q (q (q (w 0xbb47f6424b9d92 0x1604127824b061b 0x93e2c0824e8497 0xc342c08ec909d5) (w 0x93c2c084050122 0x8407f80270496 0x3bb45e8424b8432 0x10e0b58042849f)) (q (w 0x46c2c080311c41 0x2e2a127c30d049e 0x702127c24f1dda 0x13ec28383eb07ce) (w 0x1ad41f390a08383 0x2b942088b210d6e 0xbb409981c103ba 0x274c4ca81338cf2))) (q (q (w 0x163c2c18eed11be 0x1a4409941dd849e 0xc447041338a8e 0xda601889988633) (w 0x3bb41b481330631 0x163c2c1858103ba 0x2302099c30d049e 0x23fc03c81dd9dda)) (q (w 0x68447688f70122 0x92c29685930266 0x3fc01384050b02 0x26ea010c2190042) (w 0x13b471d40278386 0x1e63808a2516ce 0x175417686b31b59 0x1e43bb89c501ff))))))) (q (q (q (q (q (q (w 0x3ffc6bd89650062 0x1e60078015004e 0x62c03c8eef133d 0x1b2203cc0210b02) (w 0x17f406e41338bf6 0x26ac0e1c77104ea 0x8663ae899f159a 0x160403c80451d92)) (q (w 0x338c44240798042 0x5407f80268497 0x13e41258eb681ff 0x11541758037092a) (w 0x3fc7ca8da7035a 0x1acc33c82ed0d0e 0x2712013c015004e 0x62c2c080270062))) (q (q (w 0x92e1ed8470804f 0x9e7778021004d 0x5640aa8d3b197d 0x119c590871f1022) (w 0x26ec1d4867905da 0x11446a8b89002a 0x9c022859b0316 0x93e776802100f2)) (q (w 0xea413ac3ef1529 0x1a8c514834085d7 0x2ccc5cf8309101e 0x235c08d82ed07de) (w 0x1c3400a82eb1316 0xc8441490648633 0x2b7455e8c01209e 0x104c233880f1022)))) (q (q (q (w 0x26644eb867905da 0x70c1b4c8e10236 0x70c4e643738752 0x542c0831906e6) (w 0x9c022859b0b12 0x9e12780790042 0x93c01381e90085 0x175406b40278316)) (q (w 0x26ac59080dd101e 0xb943bb84050122 0xcbc76488ef074e 0x3b243ae899f1b86) (w 0x10e7648219008a 0x355c1c583ed0851 0x54c5148abd15ce 0x119c38f880f1022))) (q (q (w 0x19e41768b210d66 0x26ec4e283a7137a 0x114048818b002a 0x23cc46a859d0b3e) (w 0x1e65c584050b02 0x1e406bceef0089 0x5456688f481bb 0x3742cf88ff0b3e)) (q (w 0x10c2c080790386 0x9e01380210b02 0x3ffc021c1331c5d 0x9e776802680f3) (w 0x2e7c14184b700b5 0xea44c889cf07de 0x259429f405b8e1a 0x269a06ec9dd1cfe))))) (q (q (q (q (w 0x9c01089c11e6a 0x840d8805a8267 0x374013813313b6 0x27042c089a70a3e) (w 0x1f3a02dc0270042 0x376176867910b6 0x27242378c4303a9 0x2054514887f01ba)) (q (w 0x6c44c88b33101e 0x8417687250e92 0x32240024133804e 0x43dc0d68249044e) (w 0x90c195863f0556 0x22f40f68ebe800b 0x1d9416b82f113e2 0x17542fb8115193a))) (q (q (w 0x12ac25b86de8433 0x15942fa887f04ee 0xbc45998c9d102a 0x160410c8dd5117a) (w 0x6c44c889cf1382 0xf1c4ec424987de 0xd246a58115047e 0x3da419582f50ce6)) (q (w 0x1ac435989c908de 0x844e087250492 0x4ce0078133004e 0x203c1748a2919b9) (w 0xfbc5cf8a910612 0x4cc4ed83a90b12 0x237402d811b1322 0x151c1b84133804e)))) (q (q (q (w 0x311a124c00f047f 0x3e5445e841f00fa 0x28c5c1869f1baa 0xea459088111026) (w 0x17f408d824913b6 0x4cc11f89dc8147 0x3c01380211382 0xcb422a84ee847f)) (q (w 0x22f40d683ff0d3e 0x276c6ea8da71f2a 0x27742fe80a3047e 0x237402d811b0266) (w 0x9c01089c10b02 0x28e2928ddc80b7 0x175453d810303c9 0x285c0b289dd07de))) (q (q (w 0x844e085fd022a 0x4ce01382ed00b6 0x9fc14287a700b9 0x74407981e31efa) (w 0x10140998397039a 0x2a1c2c0805b03d2 0x270408a80b90bee 0x11ca02ec0270042)) (q (w 0x27040f4805d0136 0x176013805b0042 0xc7c1c389d10c09 0x3d8204dcabd14f6) (w 0x3a435383f10dea 0xe5c494879502c2 0x15a40ef80530136 0x3a4c13b89a70e26)))))) (q (q (q (q (q (w 0x26444e785470e4a 0x285c25381730362 0x1ae435d8811022a 0x327435989c90faa) (w 0x203c5148bfd05e2 0xfbc02e88bd1cfa 0x17f44ee85d500b6 0x17601380211382)) (q (w 0x101402e8781014d 0x270402d85fd03d2 0x64202ec0270042 0x17404dc17309e2) (w 0x16c0f48115142e 0x17601380211382 0x2722051c0a3150d 0x28a443f80dd01ca))) (q (q (w 0x22f473e880f102a 0xfbc3c087250146 0x6c44c884050e92 0x7a402e86330c62) (w 0x8401389c100b6 0x5ac0a8405d8b02 0x1744ee800f03d2 0x8401389c100b6)) (q (w 0x5ac638809a80bb 0x17404dc17309e2 0x9c4e0805b03d2 0x2a4c4ee405b8042) (w 0x44c1d385d50bfa 0x360a02ec8fb11ba 0x2a442ad881302a6 0x17446e8113074e)))) (q (q (q (w 0x269c28f80211382 0x9c02d88fb0b3e 0x30044048aa28147 0x286c4d3859d1cbe) (w 0x2a4c2b285f51f2a 0x1744c889cf07de 0x203c51480211382 0x2c844088abd20ce)) (q (w 0x23ec46e8113074e 0x38da06ec02700b6 0x44431782e904ae 0x1e042c68aad0146) (w 0x21fc19380dd13b6 0x2c844088815157a 0xe9c4c884050e92 0x17447d88dd0226))) (q (q (w 0x160401089c100b6 0x14fa051c02705da 0x269c28f820f07ee 0xbc4ed80dd8b3e) (w 0x23ec051802f93ba 0x844e0805b00ba 0x2722051c0270b02 0x2cac3748a11000a)) (q (w 0x28a47ca8a1b134e 0xe9c1f78a91101e 0x16c02e88fb11ba 0x1d2405180211382) (w 0x143c0fc40a3804e 0x28c3c086330c5e 0x270402d805d080a 0x9c3a485810042))))) (q (q (q (q (w 0x27042c0805d005e 0x9c02d88fb0042 0x28e0f983ce805f 0xfbc2ea83a71489) (w 0x48410189a681cb 0x3eac4d340e98206 0x3ce47d80e901ca 0x272410982430779)) (q (w 0x439c50883270fea 0x17d45148abd0fde 0xc2440788110dd2 0xfbc6cf8b91148a) (w 0x4ce1d38991139e 0x394079858b0b3a 0xbc02d88fb01d2 0x3a601080271382))) (q (q (w 0x14c3a884e10249 0x203c3ea8a2903c2 0x367c085811d0366 0x273c2ea83ef148a) (w 0x16840178173074e 0x16c47d80e913b6 0x269c0178fab004e 0x23ec07489db0b3e)) (q (w 0x592029c02700b6 0x167c4d3820f027a 0x14c4ee805113b6 0x270402d88fb005e) (w 0x862c08021004e 0x25b44b8859112f5 0x36c32d8926804f 0x1ef43e28add14d2)))) (q (q (q (w 0x1645e787f91a4a 0x25a44ba85470cf2 0x25cc0c585d50d66 0x15cc0dd402f802a) (w 0x2d5406d40539166 0x12542f3845f09f2 0x1154029808714b6 0x19e47ca8da7035a)) (q (w 0x25cc35988cb0236 0xbc0c58687002a 0x163c2c185811196 0x25b44b8859311d6) (w 0x1d0c5d6900c805f 0xf4c5d3836307f2 0x403c85f802e80a7 0x1de4029402f8042))) (q (q (w 0x3b240134053801e 0x229a02cc0210b02 0xc8a02dc8a9098a 0xecc5fd40e98f42) (w 0x4962fa8aa281e7 0xbe0178c1500b1 0xc64be80310121 0x13aa026c00f0099)) (q (w 0x3b242c0804d00a6 0xc601085810062 0x3ffc717860100d5 0x3c2c0897d004e) (w 0x1366a289aa804f 0xd4c37b909f0ec5 0x39cc0264053869e 0x840188027201e)))))))) (q (q (q (q (q (w 0x39cc4e24027805e 0x84017802712e2 0x3ee2017c013004f 0x3baa002c0050486) (w 0xb5c130803190fe 0x137c22a822710ba 0x22f40d585010f22 0x1acc1e9809f079a)) (q (w 0x1d2419b80051392 0x434a026c00f065a 0xf948658a590496 0x27242f386b3009a) (w 0x25e42c08337000a 0x269c2c988fb0042 0x1d2401389c1005e 0x179c4e0404d801e))) (q (q (w 0x1ae44394059804e 0x95412b8ae50dc6 0x21fc0258bed0426 0x1ec03b87a114d6) (w 0x363c431885910ba 0x29a2025c11b0c36 0x1ae33c80db1b6a 0x138c12380871ff1)) (q (w 0x2ad427984f70e6a 0x1b0c08f8cd505fa 0x29cc33e80250d3a 0x1ac4e488c30c7e) (w 0x1ef43e28abd14d6 0x2f3c3fc8d250f7e 0x151c02584f909f6 0xf4c3928991139e)))) (q (q (q (w 0x42d445e81eb0e92 0x23744d3800f0236 0x160402680591382 0x163c2c1802112f2) (w 0xbc4d3859311f6 0x2772012c0271382 0x164c47d80251cca 0x27042c0802f134e)) (q (w 0x85c013802112f2 0x6aa012c0271382 0x9e19b83c907f6 0x147c2c08e431ac1) (w 0x276c47d859f134e 0x9401089790066 0x269c2c08042805f 0x25e401989db0b3e))) (q (q (w 0x9447d802f0042 0x195c17c8620805f 0x6b4113845509be 0xcb46d386311f2a) (w 0xcc0f78581066e 0x94017802112f2 0x106c1328e668097 0x6ac7dc90cb0832)) (q (w 0x361c24a80991822 0x29c1968765089a 0xcdc08a85f703de 0x12c007802112f2) (w 0x23ea025c025005e 0xcc4ed858101ba 0x136012802112f2 0x49202cc00f077d))))) (q (q (q (w 0x97c07981110466 0x1b8444287ed0f42 0x13e403e82ef185e 0x22f408d85890b36) (w 0x46ea89a70c62 0x16044e486b30cf2 0x12c46e8991139e 0xbc0f7803313b6)) (q (w 0x1ae012802112f2 0x2a8c3aa8a630221 0x1c3416e82e70dae 0x19f434e82f48123) (w 0x7bc2c0806b1cb2 0x844bc89dd005e 0x437c45e406b804a 0x30bc44e82ef0d3e))) (q (q (w 0x27e33c86b30e1a 0x134c37682510cc5 0x1acc08d80911b6e 0x119c83240918cf2) (w 0x27c04884910642 0x21ac43f80f30222 0x22a445188a50f42 0x27243598679184e)) (q (w 0x1424226869d1186 0x129c4d3811b0b12 0x17542fd81150086 0x26444e7858100d6) (w 0x276c386804b11ba 0x9401089790066 0x17c9dd005e 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,16913465557),(1,16979255381),(2,1144041313375027240),(3,1745049),(4,8322211925),(5,7933059324528877953064),(7,163),(8,15101239449),(9,2031829),(10,2040039),(11,419245490406791950403391823703690264518660),(12,37782326446710080351412253),(13,15101255893),(14,1711436583985127484),(16,118203741642805),(17,2039860),(18,1008924524232286261),(19,1148536115432554536),(22,172884213733461340192954968409198559469588),(23,9372063000359741399093),(24,1914160141142982704),(25,16980385985),(28,1139537709519003701),(31,124807321944214),(34,138555176222816),(38,77078171553852861818052661),(40,1148557008301686999),(41,77380661330755035797586070),(42,4686035998007330512925),(43,6936846558568276579038940627583052),(44,1148541612990898216),(45,115758558374740267431698457),(46,614086269791118155807495561269),(47,801735851965055028),(48,77078171598917448884560032),(49,123622995624126565484666905),(52,12953264180),(54,572004987136647197),(55,846835615589746799793427546137),(60,1013430876867567778),(63,3300654586388159879863221498903696558469988356),(64,3791562296360821910171569200845882673460338697),(65,58491711198742370810111272035281084441),(66,80274080735272),(67,122060220276873),(68,84121834545192),(70,9195020328),(71,51344007512729089509039374042147553333),(74,1148544911525748776),(75,1148536114828746900),(76,9195003944),(77,968361891352223784),(79,2765591887664773965094788547723772798939299881),(80,10268778536),(81,8301863579623441440808),(83,9445849982156366151837),(84,47189744013587044282383003896950980625),(85,127557308047369),(91,631418941461494530136769536145),(96,77077507502623843809689750),(97,130302598054029),(98,583945312973955005568754307003337012330514),(103,631424986385772045755894407209),(105,16710942744),(107,136904298168416),(108,15237582618668124790806),(113,959372834240667795),(114,8227819849764820983828),(116,71946980553112057894194050500774821908),(117,1117014767808667798),(118,11073388584),(119,911216960260902315087240773677),(120,1720444882952658991),(121,11363757328498583478292),(122,14020088513048594620445),(123,1148541614467227795),(124,115465624610297608076582995),(125,139104932773974),(126,12544222867120810532889),(127,626472923738628421606470852649),(128,118207835963539),(130,8302034753246612103313),(134,9372062935482716561437),(136,1387177408666705940),(138,1117016417613045964),(147,954848893110493205),(149,140204444229672),(151,86321663205428),(152,77077286101130674059583584),(153,337596998423550899994986687738068385112084),(154,122060220342407),(155,1416241616945418293111000404964406762724802566),(157,14020097521897116704797),(159,8560118009300698333224),(160,86321663090740),(161,386578382959305069783817540949022127398932),(162,1148544361769934888),(163,96723363592958178486460440),(164,15237582619218283053094),(165,1148557009912299708),(166,954848893111279669),(167,7822122130718134927413),(168,77077323003628770250956950),(177,140200685805715),(178,1117010915356762244),(179,127007888285736),(180,1531277205459083332),(184,963853893275656326),(186,12616892456),(193,1157562006384918624),(195,1135034113918247005),(196,7140255016105331658526279252738073),(197,2039848),(198,6789122481387425939589),(208,1135023664799686749),(210,9445881510652964077758),(211,986394433817002141),(212,1144053407936053374),(213,968378385838424196),(214,9798992004),(218,1139528367697166352),(219,2213848002167801323525),(220,1008927826794635420),(224,17614238560736589261756676584767922201),(225,1148554809278431447),(226,828752501658509364),(227,38387453493361539474432020),(228,106113744945204),(229,5111711971772292256281481385705525),(233,63476884484075986748987278179986235412),(234,139653480636562),(236,7268872950136102240388),(237,1148544913002143784),(238,136899666870296),(242,707149264204234897),(251,16712015912),(255,4612122914324513988633),(256,139653480636569),(258,118209245290548),(259,1008922871139590228),(260,896314743211597958),(261,2031700),(262,1540278906820091926),(268,41210631963679456762796952698357268520),(269,1315079681447600132),(270,14020088505352818434077),(271,1148541614467588136),(272,11611185192),(273,8276203673190378826876190141726749),(274,968391030826279047),(275,11074052136),(276,11611185204),(277,138002468020357),(278,11074052148),(279,774709854475821097),(283,8560118003803140194344),(284,9408807846080628858932),(285,11745419304),(286,968391028745904168),(288,11208286248),(289,15503515688),(292,1148557008301645981),(294,118210453307545),(302,631425893744187986295607443601),(305,932331444797317253),(306,91820295004200),(307,1139532215585316948),(308,6789194543930004275240),(309,140202833830081),(310,797232803100098601),(311,1157562001888428096),(312,8560118009300832550952),(313,77078356066362033465213080),(314,4686036001304858820649),(316,1531271707766267929),(318,1139533865390080096),(320,136354408931537),(323,9408965503957450997947),(324,102266259734690),(326,981901830580838533),(327,140203236450511),(328,114852565035850290759737397),(329,4685864854623078293529),(332,1585320401457307733),(333,1878068120661958733),(334,9445602261633315610769),(337,8744801627218558124072),(338,436900846740611092),(339,10330361342607443001361),(340,118206560108584),(342,869298642803392552),(343,71334187369106840803901597),(345,1783483730917580844),(346,1612345298024521769),(347,1720444884831576111),(349,123323420671528301392224322),(350,1148541614467260468),(351,869295894830612630),(352,124825649438156246720233486),(353,1040453574142926980),(354,105016045478050),(355,4219216620035946952770950966345769),(357,101166815035444),(358,572025877991792693),(360,1139534415010627648),(361,1044958823038181538),(362,1657381293090267177),(364,119687567144357779625836585),(365,9335097456271780651216),(367,175926222905361),(369,1441187617906696221),(373,4686036001304858763305),(377,37782953514402599168942084),(381,97318390079528),(383,106114751537192),(384,96723548317089805455818793),(385,46691668915620048241965111134101348372),(386,31434469571377318393446408),(388,292768064599400468),(390,572013784034975785),(391,1466420),(392,842263300809064500),(393,3394583760614417702934),(402,1950094376336465940),(404,16711360552),(405,15638257704),(406,1908776),(408,123705259704344),(409,11363433067675876794373),(410,136902151184424),(411,12953526312),(412,846774597487591476),(413,12416393256),(414,574472188423296518668015566901),(415,12415565864),(416,519972560685230348484112524615078029770796),(418,136901613322264),(419,871606506334640337181592789033),(420,1044958823239434436),(421,472950223541132554774550478888),(427,12953526324),(428,1892404),(429,12416393268),(430,16711622708),(431,8560307171478016008233),(434,9408884439712303423528),(435,105563384610880),(436,345752142679432045192544265369801600704553),(437,15033171992),(438,15938549880221713530900),(439,138552828133500),(442,1117010915625213992),(443,193520556802127),(444,1153061707776221399),(445,1459235006060208132),(446,1134988479085715496),(447,1139547059596730525),(449,1139547058925182992),(452,1148544911525953576),(453,419245489859174322372326456263760494624772),(454,435612610615976110497131443199708290555924),(455,1044962122310148136),(456,106115691200564),(457,227055258755097),(458,1860056473280503873),(461,855785096216633384),(462,869295893421146257),(465,1711436584052023325),(469,828750302903738504),(475,1711436584051908637),(476,7010591498312264859780),(477,118210453282969),(480,127008022667304),(481,1153061707440644256),(482,572017631654584368),(485,106115556941876),(486,968378385838432296),(488,1148557006153908397),(490,707146515089498164),(491,1139514621251829812),(492,127008022667391),(495,9408825884122060963997),(496,8265109671721878888469),(497,175926223011857),(506,1589821251701121029),(510,9408978994412817498272),(513,5172631010778444851880816430784537),(516,631424683932915615387302993945),(517,9187469457732225376297),(522,270885868099063777334350192317433494347796),(523,124829523803906960727539815),(526,15385147560757058314260),(529,4612176960270029594628),(530,15385147560759206051860),(531,16980435149),(532,124829523650771927469711422),(533,959367886438342792),(534,9408979014754386772125),(536,633893309312767016789217656989),(538,1144052860529148096),(539,4686022494354267422768),(541,1540300898059345987),(543,8560239617483605450793),(544,9408668234492180348968),(545,950348591616016516),(546,309511307094160947503815696404),(548,101165002293288),(549,4612068857383009550348),(553,959381083127873669),(556,309517049565681167479945469977),(557,1153061707440627872),(558,31133049957863237821300743),(562,262470492332633250670230126598),(563,257509664014224383753630941189),(564,77078356061858435180273852),(565,1148557008301645977),(566,9408979015304142405672),(570,1040455223410811033),(571,118210251923508),(572,86321663098932),(573,1139528367697231896),(574,309518561534693502997133475884),(575,123709689569425),(576,75566055071188231870718099),(577,136353803935839),(579,123705595469864),(583,70125999572398986744700968),(584,500916415404681200067129606355796380483628),(585,34714767686530264332668718887793937254802530877484),(587,15053020595190753755202),(588,871594416375427377095166468121),(589,980563363679048014214071861308),(590,1135044010865295384),(591,1040449725382467653),(592,1062237182425375939429631598617),(593,53174799168554637821301394886822797337),(594,981902929958592655),(596,3732359554130909231241624115912721),(600,1711436586065436741),(601,5679337158002905149120721946222617),(604,187473242849367),(611,1148539965200146585),(614,8523116424316123791506),(618,103366442385460),(619,104465551245351),(620,139103792021709),(621,1711436584052023349),(623,101166882005032),(625,1126006022332702874),(626,113812608000135),(628,864776898751209525),(631,1062977068562685992),(656,4612100385330790998036),(668,76171476635149101347184660),(673,1148557008301646014),(683,86321931657268),(691,8523265057948509159574),(697,105562780344361),(700,68725181423645),(701,10268745780),(702,119860593467525),(722,188022595969049),(740,31433842382079911780335623),(742,1135030266232471708),(744,77380550627775895078961308),(749,309517956629025802519428153390),(757,1148557009844699232),(771,423386195406520339),(787,15237582619218283118654),(789,37782326356633688952086548),(794,1531277205459083284),(798,26643054691),(805,9150431838455087546420),(818,136349710696585),(819,828760197904244788),(820,1441220604597764125),(840,876630),(841,1022420481855488052),(844,4612100396326712680468),(845,7933059319581075726472),(846,139654017507534),(855,138554371571884),(867,131407076245678),(873,1135011021691519029),(888,1878099459092267090),(900,9408852909568585900185),(904,4612240021110173220910),(911,2398346971949840908308),(920,17114325164),(923,1148554254690189364),(927,106115623993396),(931,77078171648469690243096700),(938,517249969381982002508687944186045084901422),(939,15101288661),(941,9445881510652964102334),(943,139104865665236),(946,15101280465),(965,1751936540138848260),(966,1121513967912951894),(969,1823994134176776196),(971,1842008532686258180),(972,127006948868228),(976,3547445),(977,14352044320389790793794),(984,3481873),(986,10920940888539705581585),(987,139102919499972),(988,1261054627659587589),(989,3514653),(992,9445881522747927412910),(994,3514649),(995,3547417),(998,3416349),(1001,3547421),(1005,3252517),(1011,139101174267956),(1012,3481897),(1014,3547433),(1016,1783483730447679532),(1023,15385147558008749203476),(1024,37782326446705681499455508),(1027,2150190453584585897409895756611588),(1029,37782953658532082238308398),(1036,3547457),(1037,262474421489161483201370275844),(1044,33551491928950896100589612),(1052,1535763211222482992),(1054,436899197473169428),(1055,1787965337157812228),(1057,1148554809277939869),(1075,15237506058024618049606),(1077,3449191),(1078,3481959),(1080,56494725384528361937416607972364173316),(1087,3481969),(1089,1878069769794920477),(1091,1860053722890649650),(1092,1134992872366907445),(1093,51177427936563469212387987540404125700),(1094,118209849327769),(1095,51177427936563469212387987541813526534),(1098,136354073264332),(1110,1040449725382819993),(1114,4612068860133399461917),(1119,1148541614467260563),(1121,15973802199),(1122,1135034664614502596),(1126,548888),(1127,136349710737540),(1137,1720444885033271343),(1138,14631420108),(1148,3579060210201847570461),(1155,139101174472756),(1156,68725986926652),(1157,123323420585954960334299202),(1158,4575283464424686731308),(1159,9408852908468268966041),(1160,123709890871453),(1166,140204713033921),(1172,122106193731505510781788213),(1175,14021056788617746849869),(1176,6937213028115049209506926433067090),(1177,1445725307562344510),(1188,15385147558008749203492),(1197,1148554259388358860),(1199,115465624213968196417077318),(1201,4612122914325856165917),(1202,117108525670534),(1205,614065412204582456365148192788),(1220,4685909894469320687636),(1223,572010483352510493),(1225,136349240836228),(1227,68725651284013),(1229,846777896961876020),(1234,139103053717710),(1247,529902414494705247877689942041),(1256,14647097636781151133702),(1258,1261054628464893974),(1267,2892057),(1268,37782510954692559136563222),(1269,101166680875060),(1270,1720444885033271358),(1271,1540282755446382614),(1272,136348636086288),(1276,3468379737509561810952),(1282,3383639),(1283,3416445),(1285,4612235516962065334364),(1286,2039992),(1291,1013422626637553797),(1292,1148557009911914653),(1296,828760198508224564),(1297,136897519943744),(1299,3579082704007037354001),(1300,3383679),(1302,38388006882168002063015965),(1303,4686035995259021279292),(1305,123709488226454),(1306,5903665252851260752018),(1309,11363757328498918924313),(1311,11363568183911840456729),(1312,101715093749800),(1313,1148557009912430812),(1315,140202431144086),(1317,869298643609600157),(1318,153937466564628),(1320,1157565308677881920),(1322,1148554259522642124),(1326,117112082473093),(1328,140204713124072),(1329,3121461),(1331,141295700901952),(1332,15237582619218283315238),(1333,3416405),(1334,29319919527918515348176916),(1335,15637610520),(1338,3514721),(1339,3579091739246523285552),(1345,193520556679197),(1348,139102516822221),(1351,1148541614467235975),(1354,38388006922689403593130025),(1358,33249445004553216240173104),(1361,262470492037476332793191841836),(1363,93095995991450509312958484),(1365,968383332164452484),(1367,77380550627781392973029529),(1368,572025879065534524),(1372,37783433251346255580471321),(1374,3416373),(1376,140204712779969),(1380,140200685658164),(1384,77077323035185307281006745),(1385,3579082728199984545812),(1386,3514709),(1390,3383655),(1393,262466260059102798556430442500),(1394,4058752123909970722864),(1397,4686036001304858837040),(1398,85838345315539249942134796),(1401,1139537712472424501),(1403,37783433282875301464145940),(1404,14020097521897922011165),(1405,4575283460576396034092),(1406,14295908500),(1413,954848892909838389),(1415,9482747966750613733440),(1416,3121473),(1419,1441187618913329169),(1421,13023838211936069525533),(1422,1878069772278399068),(1423,14429642884),(1424,175926223011881),(1430,3449175),(1431,139102516387987),(1432,38387896242240905932324934),(1433,175930383802416),(1437,9482770506747238678713),(1440,3449129),(1441,115465033918169381509677135),(1442,139102516387973),(1445,1044942877569163397),(1446,91269733990452),(1449,1153061709319626945),(1452,38388006922706997926920272),(1457,631424682789104941212454092945),(1461,3514711),(1462,1044949475913769093),(1473,3449113),(1474,1711437685778513980),(1475,93095848417497919166758932),(1476,8264825944947502260245),(1478,3579091735399373381661),(1479,37783433354950489835978772),(1481,77682892871172651796045865),(1482,1148555905367113890),(1483,15384998935372755279892),(1484,4612235516959917514800),(1485,1585320401323089999),(1486,193520556818449),(1490,129757942939685),(1492,127558516514868),(1493,15790975927630359339028),(1497,9298167940976609992911),(1499,193522570109020),(1500,1261030437330010129),(1501,4612100396326712680473),(1509,47152719137428306854846505),(1511,14610298737421724516418),(1515,623993416772075996859885322293),(1517,15385147558010427047996),(1518,124828379849043921597087831),(1520,3394583760612538630164),(1525,62871743399174749788635270),(1526,11363577184513824161817),(1529,14362550358),(1530,71632692171834957263872017),(1532,869295895099056180),(1535,114852564932259801674596356),(1536,11363577191111498047513),(1544,1116972981131706408),(1545,2398355979149095649300),(1546,2040001),(1550,136903425425432),(1551,121510330744989),(1554,1044958822367002760),(1555,1720444884832018526),(1556,12544348966810663755796),(1560,14130701413602044952646),(1562,9150454343259219198084),(1565,136904298733752),(1566,122060220833990),(1567,123709756727494),(1568,1139537163924963430),(1570,136353871487108),(1573,139654620504151),(1576,140202162692303),(1580,614076596539639133972722679824),(1582,3579082725447514112020),(1584,45037098881030268018663465),(1587,59485447805278895799877928466895962150),(1589,32702493099290399864425305673607471943172017504260),(1590,828750302903738501),(1594,1040435979876712623),(1597,1148524020201046182),(1600,1035944471051493460),(1602,17181909145),(1604,1044959369370869893),(1609,4612172457769041362985),(1614,4685968442362645954608),(1615,38387195225417763726524464),(1617,1148541614467727510),(1620,13577375654783446548521),(1621,77077323035185856701276317),(1622,1148555358832672879),(1625,11806479192865823432745),(1626,1013431975707672733),(1630,684626311486185496),(1635,954848893111279751),(1642,869296994543485073),(1648,15053020599039849799746),(1650,572025877991792688),(1653,1720444883556851799),(1657,202317321011248),(1661,1116998822943662096),(1662,15089733919008555704326),(1665,193520556793941),(1666,153937332346899),(1668,38386973864503724162400276),(1670,77380661434360918649176254),(1676,175926222913583),(1677,7674638256169058181253),(1682,14647975849154721423385),(1684,623996741465658408674394505376),(1691,127008023158934),(1692,1711436584052072507),(1693,342311506039324676),(1699,210015244607582),(1704,175930249584699),(1705,257506036793989630105254789128),(1707,1720444884026400827),(1708,981902929958592674),(1712,1117014767808692356),(1714,1062977068563013765),(1717,1139547059999326365),(1723,4686035998008136097852),(1724,572025878663102524),(1728,31433842382079911780335624),(1730,1585335794821480533),(1731,127557309071495),(1734,1144051209650290752),(1738,32644834489263166379917360),(1740,127008492937366),(1741,127557309087877),(1744,3579091739247865643028),(1747,14899929223),(1749,1720444885033402462),(1758,140202431144134),(1762,66800826099900788803485832),(1769,123709756727446),(1770,1013431976714281105),(1773,108202919607636519172038694),(1774,122060220809369),(1775,1153060609606516909),(1778,4612122919273994035229),(1782,9924825746548594450498),(1785,13577290084191100600337),(1786,15089778950056423038980),(1787,950348592085876873),(1789,1720444883556876350),(1793,37782510954696409709248534),(1797,563003285574426649),(1800,1153060606586691772),(1808,139654687866904),(1811,1720444882952806479),(1816,77380661294714143345311906),(1825,120960574963845),(1826,1261055727976554521),(1827,2097401),(1828,139654620258367),(1832,120960574529669),(1834,127008023134361),(1839,11363577191111095369757),(1842,1148557007965921437),(1849,17114800321),(1850,118211594543254),(1854,1441187619047546897),(1857,10330559509787341668357),(1863,139645426655299),(1883,13577299091389214629929),(1888,108207346826211459544408102),(1892,14765711573),(1898,101165808427143),(1901,1148524018992881814),(1907,887310291930628229),(1910,2039961),(1911,16980582625),(1922,15385147560759206117436),(1924,9445881522748464136354),(1928,16040902799),(1933,572025879065796700),(1938,1148541614467629209),(1940,16711950529),(1942,17114800353),(1948,14430150804),(1955,14093884498193632993367),(1961,1148554809747972280),(1962,4686035992508765642769),(1963,1044956623343747208),(1965,140204444549345),(1966,17114833145),(1967,193520556744781),(1975,2576128491667288936085707345477676),(1977,7139670653093562199254287214034988),(1980,108207052178212438181470291),(1982,1116979029519540358),(1989,1135044009590882452),(1993,1139547060267884750),(1994,14899929235),(1999,1153060608667254963),(2004,968389931314954393),(2008,1787965337627713540),(2012,118209849376915),(2017,1540300897388216345),(2020,1720444885033345086),(2022,28412966877232324765974536),(2024,1860056473481830497),(2038,572013784034975792),(2039,2150190453584401461496005454520324),(2040,4612122914324849532953),(2050,7859182271293958594710),(2057,15089828501747556081668),(2059,1720444885033345118),(2060,140203303690415),(2066,13208422760010325221414),(2068,7895909108658213396501),(2070,127558852821127),(2074,10330568516986596392967),(2075,140204712902849),(2081,1711473419906539573),(2084,869295895099048086),(2087,11363487112520941248532),(2092,1783483730447704105),(2094,119688268305299409180672066),(2100,1153061709118423233),(2102,1153060608398819533),(2111,1062184593820149784537173893124),(2113,9445881522746383761570),(2114,1914090322020597808),(2143,16980582593),(2149,106115691282594),(2155,8265145769249046364316),(2162,3911115110478942609412),(2171,9371990951566763212966),(2172,1116978479696093205),(2173,76170886807767536089759877),(2175,9408979015304142626978),(2203,2535563671855448907461402672087084),(2204,136902083084312),(2206,4686035998007800537108),(2208,193520556802065),(2210,4612122915425703338009)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2612989 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1dd402681ef0785 0x940108979005e 0xba021c18b005f 0x35a025c0251e52) (w 0x167c4b6404d8c1e 0x1ae2c08ec911d6 0x2a7203cc00f00f1 0x195c329869f0c76)) (q (w 0x366c24a845f006e 0x117c433403788aa 0x1b8461f863b10f2 0xdc27c8765118a) (w 0x6b4048c68708aa 0x37542b98f951b4e 0x544b986b30cf2 0x1340e1897d0e4a))) (q (q (w 0x1bb431d8b8681af 0x1a1c1a4845f0cba 0x228c22687a110d6 0x17dc80b88e51152) (w 0x46c06b85d50bf6 0x134035807912da 0x232c4b986790d66 0x84021804b12fa)) (q (w 0x9401781c3002a 0x8940d640258b02 0x147c29f8e43025a 0x25e40128581134e) (w 0xeec47d402f8042 0x270401785930087 0xbe012802112f2 0x276c2cf801b134d)))) (q (q (q (w 0xbc01089790066 0x844bc80250086 0x12010c0251dda 0x3c012c33708da) (w 0xcdc3a48004805f 0x27c467d82688087 0x258c40085010422 0x9c18a8167134e)) (q (w 0xed402189dd18f6 0xcdc121802f13b6 0x23ec08989c10042 0x179c0e3402f91ba) (w 0x84025c6b30087 0x269c46e89c10226 0x21425f80e080d7 0xd340fd80b51f3e))) (q (q (w 0x3478882cf0592 0xfec1fe8d0d0f82 0x27745338027123a 0x1c9419b8ec900d6) (w 0xbc4e488fb080a 0x3b244d3402f801e 0x2bc2b68dec80f3 0x140414b8029037a)) (q (w 0x379440087d309fe 0x1e41b689630896 0x8401789db076a 0x44c4e08991139e) (w 0x114a017c8dd11f6 0x156462282810132 0x26942e08d591cea 0x1e6007851f0b5e))))) (q (q (q (q (w 0x7ec265808501c1 0x3478886c70592 0x24741fe828121ae 0x1ac4ee9037004e) (w 0x272403c81b9066e 0x94007802f11f6 0x4c2e6400d801e 0x2722006c02f001a)) (q (w 0x143738a29184e 0x179c5db8da110ae 0xcdc08d80210e92 0x2774236842c804b) (w 0xdfc4d38337004a 0x3c00689c111ba 0x31441ef828c804b 0x8478d89dd004e))) (q (q (w 0x2ffa017c00f1392 0x281c0bc853100e6 0x218c42c87c714d6 0x22f4280914115a6) (w 0x46c06080b702a6 0x272478d89dd07f6 0x13ba035c00f0042 0x281c395869f065a)) (q (w 0x368422788590dce 0x1ac2ea895b1b0a 0x3c6c4ee8027003e 0x272401789a70236) (w 0x8da017c3370042 0x1bec19582271912 0xcdc00280270712 0x944ed802f0486)))) (q (q (q (w 0x364e088dd001a 0x31140d6824106a1 0x46c1f78988804b 0x187468181c0804f) (w 0x2040c0402f9ebe 0x1f1c3d08a6b13aa 0xbc43188591032 0x8400989a70236)) (q (w 0x344bc8991139e 0x21ba006c9c111ba 0x71c32f85e320fe 0x27243598679100e) (w 0x2fb4199821115e6 0x1bac28c8517088e 0x29ac29885370dde 0x276c4c889cf157a))) (q (q (w 0xec44d3811b0af2 0x2edc42c8b1b073e 0x1262035c9a70042 0x46c5cb8b1b0f7e) (w 0x1efc42c849880e7 0x1cc1cb846880f3 0x15e44ed806b13ba 0x27044c889cf0042)) (q (w 0x1bbc074406b934e 0x34246d0886307e6 0x46c4e785e7176e 0x1ac4e08021134e) (w 0x237400689790026 0x29ac43840738e4a 0x1a8428c81590103 0x27a442c83f51c4e)))))) (q (q (q (q (q (w 0x2edc02d8a0b1b42 0x1cc4ed870d0bce 0x46c4c889cf13ba 0x4c4e08021134e) (w 0x11a202dc8dd001a 0x56462e407387a6 0x12c42118d3b09f6 0x146428b83330e56)) (q (w 0x14c429b86ef0dce 0x46c55e8a6b140e 0x1cc4ed807980f2 0x269c03588fb00b6) (w 0x273c01089790026 0x344e088dd1322 0x1f1c3d0838c80b7 0x46c01788631032))) (q (q (w 0x16c00989a700d7 0x23744c889cf0042 0x2a2006c00d1382 0x11c012405b8d72) (w 0x2940bb810100e2 0x6fc0e984470332 0x8443d08535037a 0xc1c37787bb15aa)) (q (w 0x2bdc3df88a11136 0x220c09d8ab91756 0x8447d814d076a 0x1c3446e89a70236) (w 0x28cc6e988e4804b 0x195c5a586ae80e7 0x6ac042c32d09be 0x17541f28cb51b4e)))) (q (q (q (w 0x14d422390171f92 0x226c3d083210dde 0x1cbc56a88a10422 0x1c345d587ff15ee) (w 0x11541138084814b 0x32d46d38f95035a 0x1a7c13282ae815f 0x1cac7dc841b2196)) (q (w 0x2645038c110356 0x113424a8d871142 0x175408a8623184e 0x27240528397015e) (w 0x7bc053832d000a 0x27743868337004a 0x25e401989db0042 0x3400d89a70236))) (q (q (w 0x32002c00f11ba 0x2641be4025843e 0x25e40128004814b 0x960078288800b) (w 0x292a057c00f1729 0x3c1eb40b5801e 0x3060078cd4816f 0x356206bc00f0885)) (q (w 0x3c71840db801e 0x3a60078f0881bb 0x43fa08fc00f2195 0x3c2b34125801e) (w 0x4f600782d2825b 0xe420acc00f0539 0x3c6fb4161801e 0x5e600782c482cf))))) (q (q (q (q (w 0xcf20c8c00f16c5 0x3c55541ab801e 0x6e600781c88367 0x8e20ddc00f2105) (w 0x3c21841c1801e 0x71e007834a8387 0x11020e4c00f0559 0x3c0a841cd801e)) (q (w 0x74e007827282a3 0x269a007c00f0479 0xcc4ed801b0af2 0x17d421141df801a) (w 0x3e461385350bda 0x1ef45358add1452 0x12920f0c70d0f7e 0x2cc06f848d034e))) (q (q (w 0x346c04380c105ee 0x21e0f78cb50a1e 0xa9c3df81e11639 0x272433c8087117a) (w 0x7540a9801f08aa 0x369c7ca8073035a 0x1dd44ee870d196a 0x269c08d81ef014e)) (q (w 0xcc4ed88dd0036 0x340ef88fb0042 0x55410a8806810f 0x1f415387b504be) (w 0x1b5c26780b9117a 0x444079872b0d3e 0x1f1c3f687a1140e 0x27c80b88a91142)))) (q (q (q (w 0x113446189c90cf2 0x45430f86230d3a 0x1c3404385d50bf6 0x7bc053877513ba) (w 0x273c01081df11f6 0x46c01989db1322 0x2374006801b134e 0x30a002c979000a)) (q (w 0x11c24a86570a1e 0xcb404c8455044e 0x136437c8d60808f 0x14622807300ba) (w 0x5341968047001a 0x2b8a023c00d0036 0x6fc1c2802b096a 0x20443dd840d037a))) (q (q (w 0x220c5d582f105c2 0x273c4cb88b50032 0x11c00cc9db074e 0x6c4d3811b11f6) (w 0x8400288dd001a 0x205427c80308057 0x89c20884950cae 0x6b4178809908aa)) (q (w 0x37546d38f95117a 0x230c4e486b30432 0xfbc196813d0d3a 0xac2df805113ba) (w 0x123a018c005001a 0x29c3c085fd065a 0x20441f188bd03da 0xc44ed83a90ffe))))))) (q (q (q (q (q (q (w 0x46c00284050042 0x2374006801b134e 0xad44e4402b8056 0x12d40ea838b0063) (w 0xa429a86ed0202 0x397c60083270332 0x29ac0de81bf147e 0x204456e87cd157a)) (q (w 0x273c3a48b21101e 0x23ec1d3814d0056 0x3400d89a70236 0x11e010800511ba) (w 0x101402381d313b9 0x269c08d88fb0032 0x1446e800d0036 0x2bec29a40478042))) (q (q (w 0x52407c8ca90466 0x19dc33e89c900a3 0x1765148add05da 0x230c4e4867900a1) (w 0x413c02e813d0d3a 0x28a455e8a6b10fe 0x203c408881515ba 0x27741f78b330612)) (q (w 0x46c01087250492 0x2374006801b134e 0xac00282ed008e 0x140108538808f) (w 0x3400d89a70236 0x16023802b11ba 0x2c34d8a5d0359 0x2e05089a70a3e)))) (q (q (q (w 0x64c01f82090ca5 0x5ac1a784470aba 0x1b9c7d483cd0a6a 0x27246fd8c2707ca) (w 0x179c005832d0782 0x28a442c8a6b0142 0x179c010861910ae 0xec0b2400d800a)) (q (w 0xbfc1ce80e7032e 0x13e428088bd03e2 0x3d5c836402b8142 0xcb456088e5089a) (w 0x5ac1fd80528077 0x76c1bc803a808f 0xac00689dd14ce 0x2904050800b0242))) (q (q (w 0x144bc89c111f6 0x105c43c400b8e4a 0xee1b08004801b 0x22f4177800d0dc1) (w 0x1acc33c8005073a 0x1460b58004801b 0x36028803b0019 0x140445e83610739)) (q (w 0x360028051001a 0x40dc301803b008d 0x272400689dd14ce 0x25e40058725000a) (w 0x141ec800b9382 0x12fc25e8746801b 0x36f444a8e11115a 0x2774533828f024a))))) (q (q (q (q (w 0x1c94005846f001a 0x12005c00512f2 0xac02a89dd028a 0x3600289791482) (w 0xae57c8fd11121 0x22f42268bf50ca9 0x256c01f814f0082 0xfec04b839d0baa)) (q (w 0x1c0b584c702c6 0x19e401589dd0076 0x23ec01089c9001a 0x12006c00512f2) (w 0x3ea472a403b8402 0x3401dc03b07f6 0x144bc800b13b6 0x88432b400b9382))) (q (q (w 0x180c075400d8546 0x2ec28580e0807f 0xbec01f889501a2 0x734523827b03fa) (w 0x64c585898f13ba 0x28419d888d001e 0x2704005816b080a 0x50a007c00511f6)) (q (w 0x397c82786ed056a 0xddc00989a70242 0x291c01f8895094e 0x2af453a898f13ba) (w 0x204440b8add0f9a 0x3c1768413101e 0x273c01089c902d6 0x2c47d83a71322)))) (q (q (q (w 0x432007c0051382 0x127a020c00503b6 0x48430c853509f2 0x366428989a70baa) (w 0x39545358a751a6e 0x2c84408881702d6 0x2c1d3800f0082 0x23ec00280211382)) (q (w 0x1a9c2be8aa68017 0x1be42098811157a 0xe9c0728ddd0586 0x374c23a88e505da) (w 0x269c090800502d6 0x269c09080190036 0x932007c0210036 0x66002897903ea))) (q (q (w 0x4cc1f785ed193d 0x3e4c08288bd05e2 0x129c1d3800501ca 0x1c341ca88908083) (w 0x1044ed813b008f 0xcb424a40418242 0x113c2848ca302ce 0x1cc54788bf035a)) (q (w 0x11ac4ed862b02d6 0x844e4804113ba 0xe9c00d89a70242 0x5ac0398a330032) (w 0x3c944ee4041800a 0x10423783c1001e 0x23ec002800b0032 0x2c1dd89788017)))))) (q (q (q (q (q (w 0xdd4002400f800a 0x3c18680198016 0x1862020c9c113ba 0x37cc1bb82d50bb6) (w 0x14633c82ef0a02 0x6bc05e83db039d 0x33c14381b30e62 0x5ac523855f1f2a)) (q (w 0xe9448640558e2e 0x2c8416f83e700bb 0x365443188191cfa 0x140417685d50c32) (w 0x4d47be8054810f 0xfc6b58a47112a 0x97445e405582d6 0x844ed8055010e))) (q (q (w 0x129c00c86790016 0x5ac01f8a47112a 0x272402089c1001e 0x34e4028403f800a) (w 0x281c43f8a75117a 0x204440a881703ca 0xea431584130206 0x3c176816b007e)) (q (w 0x2c4c880210032 0xfe00289c11392 0x1401f81e90135 0x39f41c140418016) (w 0x5ac2148073101e 0x29c4ee878107de 0x1014002800b03d2 0x272433c803f001e)))) (q (q (q (w 0x5ac0a8400f8082 0x2c01f81e9001e 0x2c44659400b800a 0x3e1d483ef170a) (w 0xfe00282010015 0x16005803b0009 0x11bc6de84271129 0xee005803f051e)) (q (w 0x19f42268ba51291 0x2c8464988110d3e 0x225401d89db0752 0x25e401f828f1b7a) (w 0x2c2378021000a 0x11c5c240058032 0x3e00780448017 0x12bc37682b51219))) (q (q (w 0x397c8278eb70dba 0x2af443f8d57037e 0x205456e8a290f9a 0xe9c590880f1022) (w 0x66176811b0d66 0xb6c06d84e71879 0x114476487b7134a 0x87201dc51f1512)) (q (w 0x1201fca3b14c6 0x2ecc6c340418316 0x25ca023cc1f12ca 0x25ea028c015182a) (w 0x1a1c01d805586c6 0x10c4b64087941a 0x25b2021ce470ef2 0x1543bc80430236))))) (q (q (q (q (w 0x1acc0438a0d1c8e 0x42fc4be404380a2 0x11a021c04313be 0x3b242288f390d0e) (w 0x283459d8e46808f 0x10e02187250c1e 0x10e0218c151195 0x3ca44b940879446)) (q (w 0x26e00a89bb012f 0x2442b9850f16d9 0x246343867908aa 0x117c2ea8c31202d) (w 0x1be4359855d0ab6 0x1cc226835f0c76 0xd8c4b88091163e 0x19e43928a0d0d0e))) (q (q (w 0x2712039c09b0d66 0x10c04380731b1a 0x10e02080050042 0x5446b80271341) (w 0x1a1c3c1803b1fda 0xbb4202860f1c8e 0x10c00280410042 0x1f1c19284a2804f)) (q (w 0x46c01788631032 0x1a1c3c1803b1356 0x183c2a386911c8e 0xbb44708999080a) (w 0x1040218021004e 0x3de42984027800a 0x21ec43c8a6b15ba 0x6b401b84f91d6e)))) (q (q (q (w 0x23cc07f8da71f2a 0x267c33c86b30032 0x1ddc01d89bb07c2 0x391c17680150e4a) (w 0x104010800f0d0e 0x3e0218027000a 0x237a00cc52701ad 0x5446b8eef05d6)) (q (w 0x104021800f11aa 0x277a007c027000a 0x26ac08d8eef0a42 0x3c47089c50036) (w 0x140108043004e 0x1dc0bb400f8082 0x2a8c056883f1f62 0x6e16e82e720b2))) (q (q (w 0x1b8c36e84ff1051 0x84410986570d3e 0x202c01f40278cf2 0x2bdc12d86e90466) (w 0x67c0cd801b004e 0xddc57681bd033a 0x1f9442c887b0f76 0x13a420e8bab0f7e)) (q (w 0x1144023810311d6 0x1a1c7ae860f1e72 0x29443b9897512d2 0x1d24723826f0cf2) (w 0x6c03c8b0e8037 0x1dcc528896912ea 0x232a00dc7491c8e 0x39cc4b8402f9ce6)))))))) (q (q (q (q (q (q (q (w 0x6e017801b1e5a 0xc9c0ce819f004d 0x1f3455e887f037a 0xc041768811102a) (w 0x544e5899511fa 0x40c444862b1112 0x1d2479c8451008e 0x391c3b586870c1e)) (q (w 0x265403589a8804f 0x1b9415a8710805f 0x281c53a872f06ee 0x203c408881715ba) (w 0x324c59089a112fe 0x9c01783a91fe2 0x54723876b1726 0x148402240278036))) (q (q (w 0x391c79683e10ed6 0x3ce2013c0270036 0x1a1c24e83a918c2 0x319a017ce470ed6) (w 0x34e4397801d100e 0x48c3508add140e 0x324c4078811021e 0x23440a3862b132e)) (q (w 0x1dac24e83a9005e 0x23644668e470d0e 0x9c00a88d70cf2 0x104007801b080a) (w 0x1477680050042 0x26847f889ca800b 0x276c009875e801f 0x26d2010c0050037)))) (q (q (q (w 0x3f0a013c0051896 0xbe80b88a3165a 0x44d38515004e 0x144da89dd0e4a) (w 0xbe2f9802e8077 0xfe23085ef1661 0xfe463a86f11089 0x90c2f990f700ae)) (q (w 0x26445e7863d066e 0xcac4ee870d139e 0x269c28a89c90c7e 0x144da87250002) (w 0x2cb41c7854a8083 0x1ae42f78dab1146 0x269c28a859b0082 0x144da80010c7e))) (q (q (w 0x272419589dd0e4a 0x237401089790076 0x1042c4820a8083 0x145401740418042) (w 0x10e00089a7005f 0x44da01dc03b1391 0x229c08880f311c6 0x15c4268b6b0f42)) (q (w 0x27744e78991004e 0x26d428a811b0cb2 0x269c2c4859b000a 0x24c2013c7250002) (w 0x17bc6d588a3165a 0x145401384d10d72 0x433e863f134e 0x27743928005136a))))) (q (q (q (q (w 0x237401080410076 0xee01e81ca804f 0x277201ec7250001 0x8400289b5059a) (w 0x1ec3cb4027804e 0x43dc121903504b2 0xae4443830b0636 0xd0415882b70c7a)) (q (w 0x1cbc5518bcf092e 0x18fc33e8b4309b6 0x1fb45028a291132 0x210441b8ad50f8e) (w 0x14545c785310d46 0x264401e89a70236 0x144da88dd139e 0x2774010870d004e))) (q (q (w 0xf401040419392 0x46c28a8b8e808f 0x1043508047134e 0x9c46e8005136a) (w 0x1064ee80210e1a 0x46c2988393106d 0x10428d803d134e 0x9c00289b511ba)) (q (w 0x10c46e40278042 0x26d401080270e4a 0x120a013c9dd000a 0xcac1b2403d800a) (w 0x272401c80008083 0x9c2000c005136a 0x90c19b89f105fe 0x5f2021c8bd0656)))) (q (q (q (w 0x3f202bc5510156 0x44d381870972 0x26d44e4803911ba 0x1aac267406b800a) (w 0x24c5f54073817e 0x138c0d180b91326 0x1cc057802504da 0x113481681c3016a)) (q (w 0x1d6c31f867d2032 0x1d941fd8775034a 0x23ec0f7805904d6 0xe44ed85810b3e) (w 0x27044bc80271392 0x26d400089a700d6 0x2943cc4079800a 0xe24020814d062e))) (q (q (w 0x8ac1af404180b2 0x56c02b4087815e 0x113404390690baa 0x10431f867d2032) (w 0x210441b87c7140a 0x46c28a80790a62 0x6943b28001134e 0x1ac4e0877504d6)) (q (w 0x26d44e4803907f6 0x25e401388dd000a 0x20a46ed90e48003 0x4440798533002e) (w 0x29ac4368e8302fa 0x211442487c70f42 0x56c2ea89ef109a 0x1643b286791956)))))) (q (q (q (q (q (w 0x16244e088fb04d6 0x14542c8859f0b36 0x6c02389a70236 0x23744e789910b02) (w 0x144da800112f2 0x56c1894001804e 0x269c00289b50a2a 0x646e8001008e)) (q (w 0x2200bc30302f5 0x400989a708b2 0x144da89cf1322 0x2540a2400191ba) (w 0x9e1b080008037 0xe64d3900511f5 0x4c4d385911c05 0x8400289b50bc2))) (q (q (w 0x22645cd849a8083 0x5a47828ad510b2 0x9c4bc40578b22 0x16442cc8038804f) (w 0x40a98d770073 0x8400289b513ba 0x166013804112f2 0xf44560812d00a5)) (q (w 0x25e44ed8a6707f6 0x3162029c74902a6 0x19412282bf0952 0x79c0c681ad0116) (w 0x145401e8b8d11f6 0x58c76d8013134e 0x144da80530072 0x1040a989790002)))) (q (q (q (w 0x1b7a013c059004e 0xe63858727195a 0x269c2c0813903a1 0x229c53a82990c32) (w 0x47c28089ed0542 0x56421788bd07ca 0x27743bf83611a52 0x144da83970c1e)) (q (w 0x23ec0f38725007a 0x25e40138021076a 0x31b41dc40418002 0x1041b0816307f6) (w 0x841da88fb03ce 0x8601389790002 0xd8407186650855 0xbb44998410804f))) (q (q (w 0x20741bd40418e1a 0x281c5ed878b0522 0x2164087812302be 0x16446c282a51c06) (w 0x269c029c0090752 0x844c8803d0026 0x269a010c005136a 0x2a4021403d8022)) (q (w 0x405c6d584dd1392 0x1f4c5028a290aa6 0x28bc44d889107e6 0x26444ee813b0be6) (w 0x167c0908515139e 0x11c4d38009076a 0x121c47d8005136a 0x27040fa819502a6))))) (q (q (q (q (w 0x419d80a10042 0x20e200dc0010036 0x3b9c0ec853507ca 0xcb40064043888e) (w 0x22f458582f10086 0x14540e680a30326 0x241da859f0242 0xcec050806d13ba)) (q (w 0x844e0848711f6 0x25e400289b50002 0x3602389a70036 0x11541138c250109) (w 0x34467801b865a 0x1405080470ebe 0x419d80211382 0x16d4286890e801b))) (q (q (w 0x2954568847e8087 0x10e0fa804300c2 0x36aa023c0110ebd 0x2eac45087bb00b6) (w 0x4842cf888307e6 0x276c4d383b5145a 0x26440fa8033004e 0x844e08001139e)) (q (w 0x144da89dd0be6 0x25e4036803c804f 0x844e08001004e 0x22f400289b513ba) (w 0x233c51a402791f6 0x1d7c5a28b2f0272 0x31b47be8c3480b3 0x3d544bc83611daa)))) (q (q (q (w 0x9c0f4805913b6 0x40068005136a 0x22f44ee80211382 0x27040028046804f) (w 0x272202dc0010042 0x125422f867d005a 0x2b5429a8447091a 0x1454090859f1756)) (q (w 0x276c1da8011134e 0x273c4c888fb00b6 0x144da89dd001a 0x27401089c10a1e) (w 0x276a016c001004e 0x166000800500b2 0xd844bc83ef0081 0xb402c85f30756))) (q (q (w 0x144da89dd001a 0x270401381f3013a 0xf2013c0010042 0x11c4e0402d916a) (w 0x276c01689c0807b 0x8400682ef007a 0x9b2020c0050002 0x10cc21786d3053e)) (q (w 0x7d41fd877506c2 0x22f401e804112f2 0x844e08001000a 0xf647d8027001a) (w 0x2fac06f80670919 0x1842e884cb0986 0x143c0218775121e 0xb2020c1f3013a))))))) (q (q (q (q (q (q (w 0x276c020897905da 0x23ec01e81f30bd6 0x844e0800d0002 0x2abc488402d804e) (w 0x7a43ba845b0e12 0x14242de890e807b 0x223a01ec03d14aa 0x12426686ed0062)) (q (w 0x3df40c28321209e 0x2b744e789910206 0x2c5c4088abd101e 0x22f433283ab0752) (w 0xf4006897900b2 0x9c01681e90bd6 0xc600080211382 0x19dc87d8d650075))) (q (q (w 0x11543b486b10dc2 0x2f5c0c788cf0686 0x120433283ab0062 0x13e43b285030e3a) (w 0x205443f82ef0c62 0x16445e83a9162e 0x17ac01e800d12f2 0xb40f48cb5004e)) (q (w 0xee01089c10002 0x31c058807501a9 0x2f3c55187ab107e 0x43c09186a10f46) (w 0x324c4cb8d3909a2 0x6c42c089110c56 0x7440a87b105de 0xea458b8811140e)))) (q (q (q (w 0x409480308083 0x135c12f4031805a 0x195c03883170cee 0xc45eb818f146a) (w 0x1cc4678731045e 0x29542848a17089a 0x204c5a080410076 0x264445e82ef162e)) (q (w 0x444d383a9139e 0x9c2f5803d12f2 0x3401681e900b2 0x4600080211382) (w 0xc67be80cd1b89 0xc40c78263119d 0x27428781e91222 0x1cc16380e68063))) (q (q (w 0x375452a80b9089a 0x44287809d0062 0xb40f485eb007a 0x844e08001001a) (w 0xac4dc4001804e 0x3ec4db8015135e 0x25ba006c001000a 0x4600080051ce6)) (q (w 0x3ec4db862b0315 0x340088001000a 0x3ec4db83b50b32 0x40028bf32052) (w 0x4610a81b6801b 0x860bd80d90f79 0xd9c465402782b6 0xb677688d88057))))) (q (q (q (q (w 0x237a018ca511c8d 0x9c4b9403b800e 0x5460a811312fa 0x62c00040278002) (w 0x404c41f8222807b 0x106541815d02ae 0x33cc020843b1331 0x29d4193818104ae)) (q (w 0x281455e8b8310fe 0x20444098815102e 0xbb4590871f101e 0xf41d380110226) (w 0xd145064027804e 0x11e00080270087 0x2a8a003c00711ad 0x1ba423084ff01de))) (q (q (w 0x309c4af86e107d2 0x19e464f86b319d6 0x177c6a380f1000e 0x28a455e887f1c42) (w 0x203c408881515ba 0x233400a82ed1642 0x11c60e818b074e 0x9e0008009004e)) (q (w 0xc601380310001 0x10421c843d1d81 0x604129825719e6 0x2e0c43f8a75064e) (w 0x205440b8add157a 0x1c7c40788111026 0x4408982ed1642 0x62c00a8031074e)))) (q (q (q (w 0x321453740118002 0x307401d876b14c2 0x2400080270022 0xa5c6fa4011801a) (w 0x140427f8ce10052 0x23e441e844b1002 0x9e2cc83b50242 0x3912014cb0f0e05)) (q (w 0xc6089841d0f7e 0x410a020c0010086 0x18d40138ad51132 0xe8c63540278242) (w 0x19e456e8a070e5e 0x1a84003880f1022 0x265c085811d0d1e 0x62c3158bcb1642))) (q (q (w 0xed400a8027183a 0x10420288cd0b32 0x4400680010062 0x4660a88ea801b) (w 0x1e4c03d82150609 0x181c0ae81371252 0x862ef86790042 0x114457e8037087d)) (q (w 0x13e401081030d0e 0x23b42ef86b315ca 0x19e400882ed11ee 0x23d400488ef0316) (w 0x3d7447f4021802a 0x20a010c8fd0042 0x204c40b8b8314ea 0x841d4818b1642)))))) (q (q (q (q (q (w 0x77447b88ed0022 0x3400288f10002 0x4660a8970801b 0x27140ab815d026d) (w 0x62c17684090e3e 0x26f44c38009133e 0x441d380151376 0x141b589ad0226)) (q (w 0x100c21a40218002 0x843928579133e 0xdac4798011080a 0x234a006c001001a) (w 0x3dbc4af401197e6 0x1a8c3508add1452 0xbb45908b99101e 0x2a541f683e90e1a))) (q (q (w 0x9e02680008043 0x1e3461d4031801a 0xde000800512de 0x122a020c29312f9) (w 0x1d942c0897d082a 0x1d5c0d584511eb6 0x544b989690d0e 0xac089817312ea)) (q (w 0xf4000852d1e52 0x11e00a80968057 0x3ca47ad804112d9 0xdc02183b50d0e) (w 0xc400680010056 0x1445a899c8057 0x4842cf86988083 0x18ac2c081aa8093)))) (q (q (q (w 0x2fcc814804d8d0e 0x1661da8001000a 0x1c0b981130099 0x3fba003c3b5002a) (w 0x206c330865d1d1e 0x3cc82186ed0616 0x2b7455e8a071476 0x203c408858d0b42)) (q (w 0x44c33484670c56 0x19e41768405076a 0x13413a8e20809b 0x1647968007076a) (w 0xc4015800d0002 0x2eec46b4007807a 0x544d0859f1dda 0x136796804c80b3))) (q (q (w 0x16402680491839 0xc417680070082 0x4006803d0056 0xae7948000800f) (w 0x122c47f845f0041 0x1d5c22887710eca 0x144788e470d0e 0x23ac1d488f711da)) (q (w 0x19e4018800d0056 0x5400388f5007a 0x3cc44540218002 0x2304093846708ba) (w 0x23c54a83ed1dda 0x14543438f5b11fe 0xbb433c802111de 0x23ac01883a9007a))))) (q (q (q (q (w 0x23d447688f70056 0x14006800711e2 0x26da003c001002a 0x2d14205400d81f6) (w 0x400380218b8a 0xac02a8a0c8057 0x6d2018c001007a 0x2f740ac8857173a)) (q (w 0x19e43bc85df06c6 0x99a020c0151882 0x1040d48e6516a6 0x26a44cf896d0ef2) (w 0x24003803d0062 0xc60028001001a 0x259462e84f91b0d 0x1062288f8b0206))) (q (q (w 0xfa4590805d1951 0x203c43c84ff07da 0x177c06c8ae5193a 0x12633c82ed0d66) (w 0x102a015c02b0079 0x1a1c020404d9ca2 0x1c02685810b86 0x34015815b0002)) (q (w 0x10601e80050002 0x10400080210089 0xea010c03d000e 0x4212010c0210056) (w 0x2c8407488150d62 0x290c1cb83db0d3e 0xae3b582ed0296 0xac1338a190375)))) (q (q (q (w 0x1c02481a90ed6 0x31044cf803d0cf2 0x8401889a9002a 0x14000800d0012) (w 0x14000800d02b6 0xac776847a8057 0x3400480211352 0x8601380050002)) (q (w 0x9e04c808d0359 0x215c3e38a0500dd 0xae1d4890910c6 0x14000878d1419) (w 0x3e2c08185208063 0xee02685810b86 0x4002803112de 0xc60108725000e))) (q (q (w 0x204c24b8b8300c5 0x1061d48b211212 0x177c020826f1c8d 0x271c4c585d70bba) (w 0x16040264041802a 0x1441d482ed14ee 0x139445940418082 0x3e2c0818965144e)) (q (w 0x1342c08c1f0b86 0xf43928c1508a2 0x11600080070042 0x281c5c1904300dd) (w 0x203c4088813140a 0x10141d48b211212 0x40188041008a 0xc601e8021000e))))))))) (q (q (q (q (q (q (q (w 0x170c7c581310869 0xf40188725009a 0x305400080070042 0xc600080430002) (w 0xf401887250075 0xc601080070002 0x16e4000804d0079 0x26b2018c0070062)) (q (w 0x3c4dd403b937e 0x1062f08052801f 0x26e2022c5910095 0x840fb80451ea6) (w 0x267408d8015135e 0x4002878d0062 0x64402589b8808b 0x7fc45c839703d6))) (q (q (w 0x16443c68045144e 0x26bc4ce896f0236 0x400a8005135a 0x1160188021000e) (w 0x1ef442b8b2d0311 0x177c7a38bdd1146 0x1264d086790d66 0xd8c02486870051)) (q (w 0xf48a2801512da 0x11401880210002 0x5401789ba8053 0x1240c187028093) (w 0xc4a024c1f7066a 0x8cc55e8111226e 0x36043df85f10426 0x56c5dc8fcd1aa6)))) (q (q (q (w 0x56445d807d05de 0x19e41b1802f0306 0x25c45c485150092 0x26ec4c389bd133e) (w 0x540b980450052 0xc401080070002 0x13fc23180808053 0x48c5ac8b311142)) (q (w 0x177c01f8f47021e 0x145438686b3227a 0xca4465403f8b22 0x34c01f8e210256) (w 0x440188c1d005a 0x401088cd000a 0xc743f6807e808b 0x5a402b88410742))) (q (q (w 0x19e435186a11a76 0x23344e88123021e 0x21fc2a586e308c6 0x184c42b885d140a) (w 0x22ac28085e114da 0x1dcc1a28159197a 0x164428a80071dda 0x3074016803f1c42)) (q (w 0x233400280110062 0x406986790042 0xa41b580452272 0x56c00b40298002) (w 0xc47f8897f1346 0x81c01d40178042 0xa47f88031000a 0x40943aa402d8042))))) (q (q (q (q (w 0xb8436886d70db2 0x2264437804f0826 0x13ec06289f9102e 0xaec30d901319fa) (w 0x161440d802d0056 0x41c08b83a91212 0x3c4d1897f002e 0x1401d80150e4a)) (q (w 0x840148ff10062 0xac30b40178002 0x1c940078017005a 0x1401d8001002a) (w 0x840148ff11346 0x11644cf400f8062 0xec0078987137a 0x840148031000a))) (q (q (w 0xc460e8000801f 0x141b580110082 0x3e014800f119a 0xc40008f2912d9) (w 0xdc0074017801e 0xbc796897c8053 0x5c01080471e52 0x10c014800f0002)) (q (w 0x271c22c40178002 0x26aa014c0151316 0x2ac44d7402b9e5a 0x5c01083a9000a) (w 0xbb46728001002a 0xb60108017007a 0x268201bcf2d1371 0xda200ac0150052)))) (q (q (q (w 0x2eec2cd85891e5a 0xb401b80150056 0xea4018800502e6 0x400b8021007a) (w 0xbac0694005801e 0x7a44218e20802b 0xf400280150662 0x840038001002e)) (q (w 0xb4413e4001801e 0xc5c82440038006 0x1a4c328400582da 0x3e1768668800f) (w 0x4e00080230025 0x4fc14f82a3000d 0x156a003c00101da 0x6437f40158dfa))) (q (q (w 0x128200bc0011752 0x41ea40198f8a 0x36004800c8043 0x205c1a389e70945) (w 0x16444cb82ed0032 0xa600083568047 0xc3a015c0010671 0x410d402d8002)) (q (w 0xde00082288063 0x241a01dc0010459 0x426a403d8002 0x10600080b6807f) (w 0xb2a021c0010c95 0x433340458002 0x126000873e808f 0x266a025c0010fcd)))))) (q (q (q (q (q (w 0x44f5404d8002 0x1460008a20809f 0x2d32029c0010af5 0x439b40558002) (w 0x1660008ac880af 0xd6202dc00102c1 0x4097405d8002 0x18e0008bf880c3)) (q (w 0xd72032c00106b5 0x42ab40678002 0x1b600083ca80d7 0x502037c00108f1) (w 0x418840718002 0x1d600082f280e7 0x1a203cc00101d9 0x40dc40698002))) (q (q (w 0x1fe00081c080fb 0x812040c001067d 0x40e240838002 0x21e0008174810b) (w 0xaa2045c0010891 0x40e4408d8002 0x17e000805e811f 0x11da048c0010579)) (q (w 0x62c4d340018002 0x343af40938026 0x1be400b400d86de 0x2a3c65180150dea) (w 0x6b200ac5fd065a 0x20403c8053010a 0x21670589c0802f 0xb402880610359)))) (q (q (q (w 0x71a030c0810116 0x1141a68c45006a 0xb44ed80410476 0x204045808700f2) (w 0x374724840e806b 0x27c409f800705ae 0xcb46c291410baa 0x164c212881110b2)) (q (w 0x1c943c389c111f6 0xe5c03c802d006a 0x2040458103010e 0x24c0468061080a) (w 0x30a437380f4800f 0x1a022ca6b140e 0x6a003c081141a 0x5407b8c45004e))) (q (q (w 0x27740c580810116 0x272447d859f0016 0x62c04980350e4a 0x1740468061000e) (w 0x32003c087072e 0x2e04980070026 0x9041cd817904d1 0x1e401680170112)) (q (w 0x24a00ac0870102 0x1744e4800b005e 0x5446e8007136a 0x1bc398839a802f) (w 0x204045802d009e 0x409200bc01713ba 0xf94118840f0daa 0x20a40b8834f06a2))))) (q (q (q (q (w 0x1cbc39983b70d42 0x21a444c801d1a72 0x167c0228ad51022 0x5c47d8cc704f2) (w 0x27244da801511ba 0x17401680131322 0x22c0818087072e 0x24c00580070102)) (q (w 0x28344bc40078316 0x1c0438081011e 0x2e0338a0c800f 0xdc01f40158416) (w 0x12b423240178082 0x21fc11a8ca90dc2 0x1c4c2fa81490c4e 0x10dc64e880f102a))) (q (q (w 0x19e417683ef1666 0x1744c889c90d66 0x6e00385470d22 0x194041801700fd) (w 0xb8c4318f72802f 0x5ec47d87c70b26 0xec015810300e2 0x34640168153163e)) (q (w 0xe5c17684110702 0x264400c88171642 0x237400a85470d22 0x276c00d89dd002e) (w 0x1f6c1594027800e 0x96c03d82950062 0x9c1aa823104be 0x1fac2088b2107ca)))) (q (q (q (w 0x1a440168019102e 0x264417680150a8e 0x1c02e89c90cf2 0x6c4ee801711ba) (w 0x377a00bc9c113b6 0x150c20087310082 0x277438b80170eda 0x104200bc01b13b6)) (q (w 0x12cc6928d5105b2 0x40c02f90f88033 0x11f48124027805a 0x3d469c801d0e66) (w 0x203c4088add140e 0x23ec11883af081e 0x13c02a83e50516 0x194467800100fe))) (q (q (w 0x164401188dd00a6 0x542a386911382 0xbb400d89dd1322 0x1744e48679002e) (w 0x1d46494001800e 0x22f41cb82b10f6a 0x17c010802b004a 0x19e4016806f00e6)) (q (w 0x7c003805d1392 0x13f445e401d8076 0x23ec35a86e11baa 0x26442c0859f20ba) (w 0x205443f867905da 0x32449788708043 0x1adc16082d50196 0x265c69c87f1100e))))))) (q (q (q (q (q (w 0x1ee46928d050042 0x264400a85470d22 0x23742fe805d1392 0x203c00d89dd0122) (w 0x2e0c4088a0714d6 0x104440a887f1026 0x1c17680170002 0x3e5400e81ac8047)) (q (w 0x23742fe80171b4e 0x6c4ee80010122 0x1f0c3f4887f0922 0x3c1d688fb0032) (w 0x542a386911642 0x19e400b82ed1322 0x2374003805d1392 0x6c4ee80010122))) (q (q (w 0x265a007c02307ce 0x2e0c2598d250042 0x151c348800f1026 0x27244c88015002e) (w 0x23742fe800700ba 0x6c4ee80010122 0x3202000c00b0046 0x4c67283c50012)) (q (w 0xbb4000801100ba 0xf94222400f800e 0x40c035834f11f6 0x15c0298065119e) (w 0x269c4ee88dd0012 0x4008802d0026 0x2c007800705da 0x2724575800c801f)))) (q (q (q (w 0x17400983ef134e 0x4600382ed0002 0x29ac503887f0925 0xfac1f38729075a) (w 0x2f8438f87bf0f86 0x14540ad8a4d1826 0xa6c4978038802b 0x349440d85d50936)) (q (w 0x16942a6854f041a 0x29ac5038b8310fe 0x20444098815140a 0x5e28a815b101e) (w 0x1fc440385c9107d 0x2c8468c8d51075a 0x4240138731002e 0x273c33c80150232))) (q (q (w 0x56c4ee89911392 0x444d389b5001a 0x402e801305da 0x2c003800f02e6) (w 0x403489788003 0x6846bc400f91ba 0x1441cb803d13b6 0x1240b78c450086)) (q (w 0x26d44e0805b0052 0x4016801312f2 0x6f40eb8fc88023 0x22443e98a2914d2) (w 0x167c33c872f1136 0x1441cb90f911f6 0x3114118870d0086 0x1241a689db02de))))) (q (q (q (q (w 0x26d402d80290066 0x82c00889791392 0x4003805d005a 0x32008c00f02e6) (w 0x3c00989a7010a 0x2722006c0110a8e 0xc1b789a7005e 0x442a3800d0c1e)) (q (w 0x3c000805d0026 0x1dc0cd87968007 0x21640bf81bd1216 0xdb421287c70fa6) (w 0x3c00389c10342 0x14400f81530d22 0x1341cb803b0096 0x5bc0d680470206))) (q (q (w 0x26d4031800500fa 0x44bc8029005a 0x372003c013134e 0x276c00387750bfa) (w 0x12c4c889dd11f6 0x5bc0d6803b00a2 0xa4031800500fa 0x401689b512f2)) (q (w 0x43e44b540058006 0x1640ad804300da 0x14544bc807d0052 0x269c00289dd0012) (w 0x5cc00080130006 0xb001e 0x0 0x0)))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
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
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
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
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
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
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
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
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h15 h16 h28 h36 h44 h56 h58 h59 h60 h64 h91 h100 h108 h114 h120 h122 h123
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2612989 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3566,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u21 (R u1 Z836 1) 21),(R u91 Z1597 91),Z2420⟩,⟨⟨(R Z164 u36 36),Z3830,(R Z164 u36 36),(R Z164 u36 36)⟩,(R u85 Z1064 85),(R u100 Z1848 100),(R u100 Z2681 100)⟩,⟨⟨Z455,Z3981,Z455,Z455⟩,(R Z1230 u120 120),(R u56 Z2031 56),(R (R (R Z3099 u108 108) u122 122) u123 123)⟩,⟨⟨(R (R (R Z591 u16 16) u28 28) u44 44),Z4082,(R (R (R Z591 u16 16) u28 28) u44 44),(R (R (R Z591 u16 16) u28 28) u44 44)⟩,(R u21 Z1449 21),Z2329,(R Z3312 u120 120)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3639,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u114 Z922 114),Z1646,Z2465⟩,⟨⟨(R u100 Z187 100),Z3882,(R u100 Z187 100),(R u100 Z187 100)⟩,(R u85 Z1105 85),(R u101 Z1895 101),(R u56 Z2767 56)⟩,⟨⟨Z478,Z4003,Z478,Z478⟩,(R (R Z1311 u28 28) u58 58),(R u121 Z2096 121),(R u121 Z3150 121)⟩,⟨⟨(R Z643 u5 5),Z4117,(R Z643 u5 5),(R Z643 u5 5)⟩,Z1507,Z2349,Z3339⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3715,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u91 Z970 91),(R u101 (R u65 Z1698 65) 101),(R u114 Z2571 114)⟩,⟨⟨(R Z296 u69 69),Z3918,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1154,(R u101 Z1935 101),Z2850⟩,⟨⟨Z502,Z4024,Z502,Z502⟩,(R u91 Z1372 91),(R (R Z2167 u108 108) u122 122),(R Z3206 u122 122)⟩,⟨⟨Z700,(R Z4138 u60 60),Z700,Z700⟩,Z1530,Z2372,Z3434⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3763,(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z1015 u28 28),Z1782,(R Z2618 u59 59)⟩,⟨⟨Z402,Z3939,Z402,Z402⟩,(R u56 Z1191 56),(R u37 Z1974 37),(R (R u56 Z2884 56) u64 64)⟩,⟨⟨(R Z536 u27 27),Z4045,(R Z536 u27 27),(R Z536 u27 27)⟩,(R u91 Z1426 91),(R Z2222 u123 123),(R Z3258 u123 123)⟩,⟨(R (R u15 Z748 15) u16 16),Z1550,(R u15 Z2389 15),Z3505⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3591,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 (R u65 Z862 65) 85),(R (R Z1627 u16 16) u28 28),(R Z2432 u79 79)⟩,⟨⟨Z175,Z3835,Z175,Z175⟩,(R u85 (R Z1075 u69 69) 85),(R u100 Z1863 100),(R u114 Z2688 114)⟩,⟨⟨Z463,Z3987,Z463,Z463⟩,(R u57 Z1242 57),(R u100 Z2048 100),(R (R Z3104 u108 108) u122 122)⟩,⟨⟨Z602,Z4086,Z602,Z602⟩,(R u85 Z1475 85),Z2335,Z3317⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3651,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u114 Z927 114),Z1651,Z2476⟩,⟨⟨Z261,Z3886,Z261,Z261⟩,(R u85 Z1109 85),(R u37 Z1906 37),(R u114 Z2797 114)⟩,⟨⟨Z486,Z4008,Z486,Z486⟩,Z1316,(R u121 Z2109 121),Z3178⟩,⟨⟨(R (R Z665 u69 69) u79 79),Z4122,(R (R Z665 u69 69) u79 79),(R (R Z665 u69 69) u79 79)⟩,Z1513,Z2356,Z3359⟩⟩,⟨⟨⟨Z88,Z3721,Z88,Z88⟩,Z981,(R (R Z1735 u36 36) u50 50),(R u114 Z2580 114)⟩,⟨⟨(R u15 Z317 15),Z3923,(R u15 Z317 15),(R u15 Z317 15)⟩,(R u85 Z1159 85),(R u101 Z1939 101),(R Z2855 u120 120)⟩,⟨⟨Z506,Z4029,Z506,Z506⟩,(R u91 Z1381 91),Z2188,Z3211⟩,⟨⟨Z718,(R Z4151 u60 60),Z718,Z718⟩,Z1537,Z2376,Z3445⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3786,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1036,(R u100 Z1796 100),Z2636⟩,⟨⟨Z406,Z3944,Z406,Z406⟩,(R u56 Z1197 56),(R u101 Z1987 101),(R u57 Z2925 57)⟩,⟨⟨Z547,Z4065,Z547,Z547⟩,(R u91 Z1430 91),(R u37 Z2285 37),(R Z3263 u123 123)⟩,⟨Z816,Z1557,Z2394,Z3512⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3615,(R u65 Z23 65),(R u65 Z23 65)⟩,Z883,(R (R (R Z1631 u16 16) u28 28) u64 64),Z2437⟩,⟨⟨Z179,Z3873,Z179,Z179⟩,(R u21 Z1079 21),(R (R u100 Z1868 100) u108 108),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z470,Z3991,Z470,Z470⟩,(R u121 Z1268 121),(R Z2061 u120 120),(R u57 Z3112 57)⟩,⟨⟨(R Z614 u108 108),(R Z4097 u60 60),(R Z614 u108 108),(R Z614 u108 108)⟩,(R u85 Z1490 85),Z2341,Z3323⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3668,(R u1 Z45 1),(R u1 Z45 1)⟩,Z936,Z1656,(R Z2483 u108 108)⟩,⟨⟨(R Z272 u5 5),Z3901,(R Z272 u5 5),(R Z272 u5 5)⟩,Z1129,(R u37 Z1910 37),Z2806⟩,⟨⟨Z492,Z4014,Z492,Z492⟩,Z1331,(R (R Z2140 u44 44) u58 58),(R Z3183 u58 58)⟩,⟨⟨Z671,Z4127,Z671,Z671⟩,Z1517,Z2362,Z3395⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3746,(R u1 Z92 1),(R u1 Z92 1)⟩,Z990,(R u114 (R u100 Z1752 100) 114),(R (R u114 Z2589 114) u122 122)⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z3929,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,(R u85 Z1170 85),Z1958,(R u56 Z2869 56)⟩,⟨⟨Z511,Z4035,Z511,Z511⟩,(R (R u91 Z1391 91) u123 123),(R (R Z2195 u44 44) u59 59),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z723,(R Z4157 u60 60),Z723,Z723⟩,Z1541,Z2380,Z3456⟩⟩,⟨⟨⟨Z141,Z3810,Z141,Z141⟩,Z1040,(R u100 Z1800 100),(R Z2644 u123 123)⟩,⟨⟨(R u65 Z434 65),Z3951,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u56 Z1202 56),(R u101 Z1997 101),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨(R Z560 u79 79),Z4070,(R Z560 u79 79),(R Z560 u79 79)⟩,Z1434,(R u101 Z2307 101),Z3296⟩,⟨Z820,(R u15 Z1569 15),(R u15 Z2400 15),Z3521⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3619,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z906 u50 50),Z1636,(R (R Z2459 u16 16) u64 64)⟩,⟨⟨(R u100 Z183 100),Z3878,(R u100 Z183 100),(R u100 Z183 100)⟩,(R u21 Z1083 21),(R u101 Z1889 101),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z474,Z3997,Z474,Z474⟩,Z1288,(R u57 Z2074 57),(R u121 Z3137 121)⟩,⟨⟨Z618,Z4101,Z618,Z618⟩,Z1501,Z2345,Z3328⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3708,(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z962 u27 27),(R u37 (R u1 Z1672 1) 37),(R Z2487 u108 108)⟩,⟨⟨Z288,Z3908,Z288,Z288⟩,(R u21 Z1140 21),(R u37 Z1915 37),(R u56 Z2814 56)⟩,⟨⟨Z498,Z4019,Z498,Z498⟩,(R Z1339 u122 122),Z2150,Z3192⟩,⟨⟨Z690,Z4132,Z690,Z690⟩,Z1524,Z2368,Z3417⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3759,(R u1 Z104 1),(R u1 Z104 1)⟩,(R Z1010 u28 28),Z1756,Z2594⟩,⟨⟨(R Z379 u16 16),Z3934,(R Z379 u16 16),(R Z379 u16 16)⟩,Z1187,(R u37 Z1962 37),(R u56 Z2878 56)⟩,⟨⟨(R u15 Z517 15),Z4040,(R u15 Z517 15),(R u15 Z517 15)⟩,(R u91 Z1422 91),(R (R Z2217 u108 108) u123 123),Z3245⟩,⟨⟨(R u15 Z741 15),Z4161,(R u15 Z741 15),(R u15 Z741 15)⟩,Z1545,Z2385,Z3488⟩⟩,⟨⟨⟨Z152,Z3826,Z152,Z152⟩,(R u21 (R Z1059 u5 5) 21),Z1810,(R u56 Z2654 56)⟩,⟨⟨(R u65 Z443 65),Z3956,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1219,Z2011,(R u121 Z2942 121)⟩,⟨⟨(R (R Z587 u16 16) u44 44),(R Z4076 u60 60),(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,Z1439,(R u101 Z2316 101),Z3303⟩,⟨(R Z824 u79 79),(R u91 Z1584 91),Z2411,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3568,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u21 (R u1 Z842 1) 21),(R Z1603 u79 79),Z2425⟩,⟨⟨Z172,Z3831,Z172,Z172⟩,(R u85 Z1065 85),(R u100 Z1850 100),Z2682⟩,⟨⟨Z459,Z3982,Z459,Z459⟩,(R Z1231 u120 120),(R u100 Z2042 100),(R (R Z3100 u122 122) u123 123)⟩,⟨⟨Z592,Z4083,Z592,Z592⟩,(R u21 Z1455 21),Z2330,(R Z3314 u120 120)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3641,(R u1 Z37 1),(R u1 Z37 1)⟩,Z923,Z1647,Z2469⟩,⟨⟨Z188,Z3883,Z188,Z188⟩,(R u85 Z1106 85),(R u101 Z1898 101),(R u56 Z2768 56)⟩,⟨⟨Z479,Z4004,Z479,Z479⟩,(R (R Z1312 u28 28) u58 58),(R u121 Z2100 121),Z3155⟩,⟨⟨Z650,Z4118,Z650,Z650⟩,Z1510,Z2351,Z3340⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3716,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u91 Z971 91),(R u101 (R u65 Z1703 65) 101),(R u114 Z2573 114)⟩,⟨⟨(R Z297 u69 69),Z3920,(R Z297 u69 69),(R Z297 u69 69)⟩,(R u85 Z1156 85),(R u101 Z1936 101),Z2851⟩,⟨⟨Z503,Z4025,Z503,Z503⟩,(R u91 Z1373 91),(R Z2168 u122 122),(R Z3207 u122 122)⟩,⟨⟨Z709,Z4139,Z709,Z709⟩,Z1532,Z2373,Z3436⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3764,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1017,Z1785,(R Z2619 u59 59)⟩,⟨⟨Z403,Z3941,Z403,Z403⟩,Z1193,Z1983,(R (R u56 Z2885 56) u64 64)⟩,⟨⟨(R u91 Z541 91),(R Z4047 u60 60),(R u91 Z541 91),(R u91 Z541 91)⟩,(R u91 Z1427 91),Z2276,(R Z3259 u123 123)⟩,⟨(R (R u15 Z749 15) u16 16),Z1551,Z2390,Z3508⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3602,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 (R u65 Z868 65) 85),(R (R Z1628 u28 28) u64 64),(R Z2433 u79 79)⟩,⟨⟨(R u100 Z176 100),Z3854,(R u100 Z176 100),(R u100 Z176 100)⟩,Z1076,(R (R u100 Z1865 100) u108 108),(R u114 (R u100 Z2689 100) 114)⟩,⟨⟨Z465,Z3988,Z465,Z465⟩,(R u57 Z1245 57),(R u100 Z2050 100),Z3105⟩,⟨⟨Z603,Z4089,Z603,Z603⟩,(R u85 Z1481 85),Z2336,Z3318⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3661,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u114 Z928 114),Z1653,Z2477⟩,⟨⟨Z262,Z3895,Z262,Z262⟩,(R u85 Z1111 85),(R u37 Z1907 37),(R u114 Z2798 114)⟩,⟨⟨Z488,(R Z4011 u60 60),Z488,Z488⟩,Z1325,Z2112,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R (R Z666 u69 69) u79 79),Z4123,(R (R Z666 u69 69) u79 79),(R (R Z666 u69 69) u79 79)⟩,Z1514,Z2358,Z3372⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3722,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u91 Z982 91),(R u100 Z1749 100),(R u114 Z2583 114)⟩,⟨⟨(R u15 Z320 15),Z3925,(R u15 Z320 15),(R u15 Z320 15)⟩,(R u85 Z1166 85),(R u101 Z1940 101),(R Z2856 u120 120)⟩,⟨⟨Z507,(R Z4031 u60 60),Z507,Z507⟩,(R u91 Z1384 91),(R (R Z2191 u44 44) u59 59),(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z719,Z4152,Z719,Z719⟩,Z1538,Z2377,Z3449⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3787,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1037,(R u100 Z1797 100),Z2639⟩,⟨⟨(R u1 Z417 1),Z3946,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1199,(R u101 Z1988 101),(R u57 Z2926 57)⟩,⟨⟨(R u91 Z548 91),Z4066,(R u91 Z548 91),(R u91 Z548 91)⟩,Z1431,(R u37 Z2287 37),Z3291⟩,⟨Z817,(R u15 Z1561 15),(R u15 Z2395 15),Z3514⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3616,(R u65 Z25 65),(R u65 Z25 65)⟩,Z894,(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R Z2456 u44 44) u64 64)⟩,⟨⟨(R u100 Z180 100),Z3874,(R u100 Z180 100),(R u100 Z180 100)⟩,(R u21 Z1080 21),(R (R u100 Z1869 100) u108 108),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z471,Z3992,Z471,Z471⟩,(R u121 Z1271 121),Z2064,(R u57 Z3117 57)⟩,⟨⟨(R Z615 u108 108),(R Z4098 u60 60),(R Z615 u108 108),(R Z615 u108 108)⟩,(R u85 Z1493 85),Z2342,Z3325⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3670,(R u65 Z62 65),(R u65 Z62 65)⟩,Z943,Z1657,(R Z2484 u108 108)⟩,⟨⟨Z284,Z3903,Z284,Z284⟩,(R u21 Z1130 21),(R u37 Z1911 37),(R u56 Z2811 56)⟩,⟨⟨Z495,Z4015,Z495,Z495⟩,(R Z1336 u122 122),(R (R Z2141 u44 44) u58 58),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z678,Z4128,Z678,Z678⟩,Z1518,Z2365,Z3399⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3747,(R u1 Z99 1),(R u1 Z99 1)⟩,Z992,(R u100 Z1753 100),(R (R u114 Z2591 114) u122 122)⟩,⟨⟨Z365,Z3930,Z365,Z365⟩,(R u85 Z1171 85),(R u37 Z1959 37),(R u56 Z2871 56)⟩,⟨⟨Z512,Z4036,Z512,Z512⟩,(R (R u91 Z1392 91) u123 123),(R Z2196 u59 59),(R Z3237 u59 59)⟩,⟨⟨(R u15 Z736 15),Z4158,(R u15 Z736 15),(R u15 Z736 15)⟩,Z1542,Z2381,Z3458⟩⟩,⟨⟨⟨Z146,Z3816,Z146,Z146⟩,Z1041,(R u100 Z1801 100),(R Z2645 u123 123)⟩,⟨⟨(R u65 Z437 65),Z3952,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1213,(R u101 Z1998 101),(R u121 Z2939 121)⟩,⟨⟨Z565,Z4072,Z565,Z565⟩,Z1436,(R u101 Z2310 101),Z3297⟩,⟨Z821,(R u15 Z1573 15),(R u15 Z2401 15),Z3522⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3620,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z908 u50 50),Z1641,(R (R (R Z2460 u16 16) u44 44) u64 64)⟩,⟨⟨Z184,Z3879,Z184,Z184⟩,(R u21 Z1085 21),(R u101 Z1890 101),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z475,Z3998,Z475,Z475⟩,Z1293,(R u57 Z2076 57),(R u121 Z3138 121)⟩,⟨⟨(R u15 Z619 15),Z4102,(R u15 Z619 15),(R u15 Z619 15)⟩,Z1503,Z2346,Z3331⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3710,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u91 Z967 91),(R u37 (R u1 Z1677 1) 37),Z2488⟩,⟨⟨Z289,Z3909,Z289,Z289⟩,(R u21 Z1143 21),(R u101 Z1932 101),(R u56 Z2815 56)⟩,⟨⟨Z499,Z4020,Z499,Z499⟩,(R Z1340 u122 122),Z2152,Z3198⟩,⟨⟨Z691,Z4134,Z691,Z691⟩,Z1525,Z2369,Z3428⟩⟩,⟨⟨⟨Z113,Z3760,Z113,Z113⟩,(R Z1011 u28 28),(R u114 Z1757 114),Z2610⟩,⟨⟨Z399,Z3935,Z399,Z399⟩,Z1188,(R u37 Z1969 37),(R (R u56 Z2880 56) u64 64)⟩,⟨⟨(R u15 Z519 15),Z4041,(R u15 Z519 15),(R u15 Z519 15)⟩,(R u91 Z1423 91),(R (R Z2219 u108 108) u123 123),Z3246⟩,⟨⟨(R u15 Z742 15),(R Z4165 u60 60),(R u15 Z742 15),(R u15 Z742 15)⟩,Z1546,(R u15 Z2386 15),Z3491⟩⟩,⟨⟨⟨Z155,Z3827,Z155,Z155⟩,(R u85 Z1060 85),Z1811,(R u114 Z2675 114)⟩,⟨⟨(R u65 Z446 65),(R Z3958 u60 60),(R u65 Z446 65),(R u65 Z446 65)⟩,Z1220,(R u56 Z2019 56),(R u121 Z2943 121)⟩,⟨⟨(R (R (R Z588 u16 16) u28 28) u44 44),Z4077,(R (R (R Z588 u16 16) u28 28) u44 44),(R (R (R Z588 u16 16) u28 28) u44 44)⟩,Z1440,(R u101 Z2317 101),Z3306⟩,⟨(R Z825 u79 79),(R u91 Z1586 91),Z2413,Z3559⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3569,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u21 (R u1 Z847 1) 21),Z1606,(R Z2430 u79 79)⟩,⟨⟨Z173,Z3832,Z173,Z173⟩,(R u85 Z1066 85),(R u100 Z1854 100),(R u100 Z2683 100)⟩,⟨⟨Z460,Z3983,Z460,Z460⟩,(R Z1232 u120 120),(R u100 Z2044 100),(R (R (R Z3101 u108 108) u122 122) u123 123)⟩,⟨⟨Z594,Z4084,Z594,Z594⟩,(R u21 Z1461 21),Z2332,(R Z3315 u120 120)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3645,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u114 Z924 114),Z1648,Z2471⟩,⟨⟨Z247,Z3884,Z247,Z247⟩,(R u85 Z1107 85),(R u101 (R Z1904 u69 69) 101),(R Z2778 u50 50)⟩,⟨⟨Z481,Z4005,Z481,Z481⟩,(R Z1313 u58 58),(R u121 Z2102 121),Z3158⟩,⟨⟨Z651,Z4119,Z651,Z651⟩,Z1511,Z2353,Z3341⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3718,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u91 Z979 91),(R u101 (R u65 Z1704 65) 101),(R u114 Z2574 114)⟩,⟨⟨(R Z298 u69 69),Z3921,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1157 85),(R u101 Z1937 101),Z2852⟩,⟨⟨Z504,Z4027,Z504,Z504⟩,(R u91 Z1375 91),(R (R Z2169 u108 108) u122 122),(R Z3209 u122 122)⟩,⟨⟨Z710,Z4140,Z710,Z710⟩,Z1533,Z2374,Z3437⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3769,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1018,(R Z1787 u36 36),(R Z2620 u59 59)⟩,⟨⟨Z404,Z3942,Z404,Z404⟩,Z1194,(R u101 Z1985 101),(R u57 Z2923 57)⟩,⟨⟨Z542,Z4048,Z542,Z542⟩,(R u91 Z1428 91),(R u37 Z2278 37),(R Z3260 u123 123)⟩,⟨Z814,Z1553,(R u15 Z2391 15),Z3509⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3613,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 (R u65 Z873 65) 85),(R (R (R Z1629 u16 16) u28 28) u64 64),(R Z2434 u79 79)⟩,⟨⟨(R u100 Z177 100),Z3861,(R u100 Z177 100),(R u100 Z177 100)⟩,(R u21 Z1077 21),(R (R u100 Z1866 100) u108 108),(R u100 Z2693 100)⟩,⟨⟨Z466,Z3989,Z466,Z466⟩,(R Z1256 u27 27),Z2052,(R u57 Z3106 57)⟩,⟨⟨Z612,Z4090,Z612,Z612⟩,(R u85 Z1482 85),Z2339,Z3321⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3665,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u114 Z929 114),Z1654,Z2481⟩,⟨⟨Z265,Z3899,Z265,Z265⟩,(R u85 Z1112 85),(R u37 Z1908 37),Z2799⟩,⟨⟨Z489,(R Z4012 u60 60),Z489,Z489⟩,Z1326,Z2117,(R (R Z3180 u58 58) u64 64)⟩,⟨⟨(R (R Z668 u69 69) u79 79),Z4124,(R (R Z668 u69 69) u79 79),(R (R Z668 u69 69) u79 79)⟩,Z1515,Z2359,Z3378⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3724,(R u1 Z90 1),(R u1 Z90 1)⟩,Z985,(R u114 (R u100 Z1750 100) 114),(R u114 Z2586 114)⟩,⟨⟨Z333,Z3926,Z333,Z333⟩,(R u85 Z1167 85),(R u101 Z1941 101),(R u56 Z2862 56)⟩,⟨⟨Z508,Z4032,Z508,Z508⟩,(R (R u91 Z1389 91) u123 123),(R (R Z2193 u44 44) u59 59),(R (R Z3233 u59 59) u64 64)⟩,⟨⟨Z721,Z4153,Z721,Z721⟩,Z1539,Z2378,Z3452⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3789,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1038,(R u100 Z1798 100),(R Z2641 u123 123)⟩,⟨⟨(R u1 Z421 1),Z3947,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u56 Z1200 56),(R u101 Z1995 101),(R u57 Z2927 57)⟩,⟨⟨(R u91 Z554 91),Z4068,(R u91 Z554 91),(R u91 Z554 91)⟩,Z1432,(R u37 Z2291 37),Z3293⟩,⟨Z818,Z1562,(R u15 Z2398 15),Z3515⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3617,(R u65 Z26 65),(R u65 Z26 65)⟩,Z897,Z1634,(R (R Z2457 u16 16) u44 44)⟩,⟨⟨Z181,Z3875,Z181,Z181⟩,(R u21 Z1081 21),(R (R u100 Z1870 100) u108 108),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z472,Z3995,Z472,Z472⟩,(R u121 (R u91 Z1274 91) 121),(R u57 Z2067 57),(R u57 Z3118 57)⟩,⟨⟨(R Z616 u108 108),Z4099,(R Z616 u108 108),(R Z616 u108 108)⟩,Z1496,Z2343,Z3326⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3680,(R u65 Z63 65),(R u65 Z63 65)⟩,Z946,Z1658,Z2485⟩,⟨⟨Z286,Z3905,Z286,Z286⟩,(R u21 Z1131 21),(R u37 Z1912 37),(R u56 Z2812 56)⟩,⟨⟨Z496,Z4016,Z496,Z496⟩,(R Z1337 u122 122),(R Z2142 u58 58),Z3186⟩,⟨⟨Z688,(R Z4130 u60 60),Z688,Z688⟩,Z1519,Z2366,Z3410⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3756,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1001,(R u114 (R u100 Z1754 100) 114),(R (R u114 Z2592 114) u122 122)⟩,⟨⟨(R Z374 u16 16),Z3931,(R Z374 u16 16),(R Z374 u16 16)⟩,Z1180,(R u37 Z1960 37),(R u56 Z2872 56)⟩,⟨⟨(R u15 Z513 15),Z4037,(R u15 Z513 15),(R u15 Z513 15)⟩,(R (R u91 Z1393 91) u123 123),Z2207,Z3239⟩,⟨⟨(R u15 Z737 15),Z4159,(R u15 Z737 15),(R u15 Z737 15)⟩,Z1543,Z2382,Z3460⟩⟩,⟨⟨⟨Z147,Z3817,Z147,Z147⟩,(R u21 Z1044 21),Z1808,(R Z2646 u123 123)⟩,⟨⟨(R u65 Z440 65),Z3954,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1214,(R u101 Z1999 101),(R u121 Z2940 121)⟩,⟨⟨Z567,Z4073,Z567,Z567⟩,Z1437,(R u101 Z2311 101),Z3300⟩,⟨Z822,(R u91 Z1580 91),(R u15 Z2402 15),Z3524⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3632,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z920,Z1642,(R (R (R Z2461 u16 16) u44 44) u64 64)⟩,⟨⟨(R u100 Z185 100),Z3880,(R u100 Z185 100),(R u100 Z185 100)⟩,(R u85 Z1103 85),(R u101 Z1891 101),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z476,Z3999,Z476,Z476⟩,Z1305,(R u57 Z2080 57),(R u121 Z3143 121)⟩,⟨⟨(R u15 Z621 15),Z4114,(R u15 Z621 15),(R u15 Z621 15)⟩,Z1504,Z2347,Z3333⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3712,(R u65 Z67 65),(R u65 Z67 65)⟩,Z968,(R u37 (R u1 Z1678 1) 37),(R Z2511 u50 50)⟩,⟨⟨Z291,(R Z3915 u60 60),Z291,Z291⟩,(R u21 Z1144 21),(R u101 Z1933 101),Z2823⟩,⟨⟨Z500,Z4021,Z500,Z500⟩,(R u91 Z1369 91),(R (R Z2164 u108 108) u122 122),Z3204⟩,⟨⟨(R Z694 u16 16),Z4135,(R Z694 u16 16),(R Z694 u16 16)⟩,Z1527,Z2370,Z3432⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3761,(R u65 Z115 65),(R u65 Z115 65)⟩,(R Z1013 u28 28),(R u114 Z1758 114),(R Z2615 u59 59)⟩,⟨⟨Z400,(R Z3937 u60 60),Z400,Z400⟩,(R u56 Z1189 56),(R u37 Z1970 37),(R (R u56 Z2881 56) u64 64)⟩,⟨⟨Z521,Z4043,Z521,Z521⟩,(R u91 Z1424 91),(R (R Z2220 u108 108) u123 123),Z3247⟩,⟨⟨(R u15 Z743 15),(R Z4166 u60 60),(R u15 Z743 15),(R u15 Z743 15)⟩,Z1547,Z2387,Z3495⟩⟩,⟨⟨⟨Z158,Z3828,Z158,Z158⟩,(R u85 Z1061 85),Z1817,(R u114 (R u100 Z2676 100) 114)⟩,⟨⟨(R u65 Z447 65),Z3959,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1222,(R u56 Z2021 56),(R u121 Z2944 121)⟩,⟨⟨(R (R Z589 u28 28) u44 44),Z4078,(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,Z1446,(R u101 Z2320 101),Z3309⟩,⟨(R Z827 u79 79),Z1588,Z2414,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3570,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u21 (R u1 Z849 1) 21),Z1608,(R Z2431 u79 79)⟩,⟨⟨(R u100 Z174 100),Z3833,(R u100 Z174 100),(R u100 Z174 100)⟩,(R u85 Z1069 85),(R u100 Z1860 100),(R u114 (R u100 Z2687 100) 114)⟩,⟨⟨Z462,Z3984,Z462,Z462⟩,Z1235,Z2046,(R (R (R Z3102 u108 108) u122 122) u123 123)⟩,⟨⟨Z597,Z4085,Z597,Z597⟩,Z1470,Z2333,(R Z3316 u120 120)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3649,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u114 Z925 114),Z1650,Z2475⟩,⟨⟨Z258,Z3885,Z258,Z258⟩,(R u85 Z1108 85),Z1905,(R u114 Z2796 114)⟩,⟨⟨Z484,Z4007,Z484,Z484⟩,(R (R Z1314 u28 28) u58 58),(R u121 Z2106 121),Z3167⟩,⟨⟨Z654,(R Z4121 u60 60),Z654,Z654⟩,Z1512,Z2354,Z3351⟩⟩,⟨⟨⟨Z87,Z3719,Z87,Z87⟩,(R u91 Z980 91),Z1712,(R u114 Z2579 114)⟩,⟨⟨(R u15 Z308 15),Z3922,(R u15 Z308 15),(R u15 Z308 15)⟩,(R u85 Z1158 85),(R u101 Z1938 101),(R Z2853 u120 120)⟩,⟨⟨Z505,Z4028,Z505,Z505⟩,(R u91 Z1379 91),Z2170,(R Z3210 u122 122)⟩,⟨⟨Z715,Z4148,Z715,Z715⟩,Z1536,Z2375,Z3439⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3784,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1029,(R Z1788 u36 36),Z2630⟩,⟨⟨Z405,Z3943,Z405,Z405⟩,(R u56 Z1195 56),(R u101 Z1986 101),(R u57 Z2924 57)⟩,⟨⟨(R u91 Z546 91),Z4049,(R u91 Z546 91),(R u91 Z546 91)⟩,(R u91 Z1429 91),(R u37 Z2281 37),(R Z3262 u123 123)⟩,⟨Z815,(R u15 Z1556 15),(R u15 Z2392 15),Z3510⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3614,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 (R u65 Z875 65) 85),(R (R Z1630 u16 16) u64 64),Z2435⟩,⟨⟨Z178,Z3866,Z178,Z178⟩,(R u21 Z1078 21),(R u100 Z1867 100),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z469,Z3990,Z469,Z469⟩,(R u121 (R u91 Z1265 91) 121),(R u100 Z2055 100),(R u57 Z3111 57)⟩,⟨⟨(R Z613 u108 108),Z4093,(R Z613 u108 108),(R Z613 u108 108)⟩,(R u85 Z1488 85),Z2340,Z3322⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3666,(R u1 Z44 1),(R u1 Z44 1)⟩,Z930,Z1655,(R Z2482 u108 108)⟩,⟨⟨(R Z270 u5 5),Z3900,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1128,(R u37 Z1909 37),(R Z2803 u120 120)⟩,⟨⟨Z491,Z4013,Z491,Z491⟩,Z1328,(R (R Z2138 u44 44) u58 58),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨(R (R Z670 u69 69) u79 79),Z4126,(R (R Z670 u69 69) u79 79),(R (R Z670 u69 69) u79 79)⟩,Z1516,Z2361,Z3380⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3742,(R u1 Z91 1),(R u1 Z91 1)⟩,Z989,(R u100 Z1751 100),(R (R u114 Z2588 114) u122 122)⟩,⟨⟨Z336,Z3927,Z336,Z336⟩,(R u85 Z1168 85),Z1957,(R u56 Z2865 56)⟩,⟨⟨Z510,Z4033,Z510,Z510⟩,(R (R u91 Z1390 91) u123 123),(R (R Z2194 u44 44) u59 59),(R (R Z3234 u59 59) u64 64)⟩,⟨⟨Z722,(R Z4156 u60 60),Z722,Z722⟩,Z1540,Z2379,Z3454⟩⟩,⟨⟨⟨Z139,Z3791,Z139,Z139⟩,Z1039,(R u100 Z1799 100),(R Z2642 u123 123)⟩,⟨⟨Z429,Z3950,Z429,Z429⟩,(R u56 Z1201 56),(R u101 Z1996 101),(R u57 Z2928 57)⟩,⟨⟨(R u91 Z558 91),Z4069,(R u91 Z558 91),(R u91 Z558 91)⟩,Z1433,(R u101 Z2304 101),Z3294⟩,⟨Z819,(R u15 Z1563 15),Z2399,Z3517⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3618,(R u65 Z27 65),(R u65 Z27 65)⟩,Z900,Z1635,(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,⟨⟨(R u100 Z182 100),Z3876,(R u100 Z182 100),(R u100 Z182 100)⟩,(R u21 Z1082 21),(R u37 (R Z1888 u5 5) 37),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z473,Z3996,Z473,Z473⟩,(R u121 (R u91 Z1277 91) 121),(R u57 Z2070 57),(R u121 Z3132 121)⟩,⟨⟨(R Z617 u108 108),Z4100,(R Z617 u108 108),(R Z617 u108 108)⟩,Z1500,Z2344,Z3327⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3707,(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z957 u27 27),(R u37 (R u1 Z1666 1) 37),(R Z2486 u108 108)⟩,⟨⟨Z287,Z3907,Z287,Z287⟩,(R u21 Z1133 21),(R u37 Z1913 37),(R u56 Z2813 56)⟩,⟨⟨Z497,Z4017,Z497,Z497⟩,(R Z1338 u122 122),(R (R Z2143 u44 44) u58 58),Z3187⟩,⟨⟨Z689,Z4131,Z689,Z689⟩,Z1520,Z2367,Z3412⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3758,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1005,(R u114 Z1755 114),(R (R u114 Z2593 114) u122 122)⟩,⟨⟨(R Z378 u16 16),Z3933,(R Z378 u16 16),(R Z378 u16 16)⟩,Z1182,(R u37 Z1961 37),(R u56 Z2875 56)⟩,⟨⟨Z516,Z4039,Z516,Z516⟩,(R u91 Z1421 91),Z2211,Z3240⟩,⟨⟨(R u15 Z740 15),Z4160,(R u15 Z740 15),(R u15 Z740 15)⟩,Z1544,Z2383,Z3467⟩⟩,⟨⟨⟨Z149,Z3823,Z149,Z149⟩,(R u21 Z1057 21),Z1809,Z2647⟩,⟨⟨(R u65 Z441 65),Z3955,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1216,(R u101 Z2000 101),(R u121 Z2941 121)⟩,⟨⟨(R (R Z586 u16 16) u28 28),Z4074,(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,Z1438,(R u101 Z2313 101),Z3302⟩,⟨Z823,Z1583,Z2409,Z3525⟩⟩⟩,⟨⟨⟨⟨Z35,Z3635,Z35,Z35⟩,Z921,Z1644,Z2464⟩,⟨⟨(R u100 Z186 100),Z3881,(R u100 Z186 100),(R u100 Z186 100)⟩,(R u85 Z1104 85),(R u101 Z1894 101),Z2753⟩,⟨⟨Z477,Z4000,Z477,Z477⟩,(R (R Z1310 u28 28) u58 58),(R u121 Z2093 121),(R u121 Z3144 121)⟩,⟨⟨(R u15 Z622 15),Z4115,(R u15 Z622 15),(R u15 Z622 15)⟩,Z1506,Z2348,Z3337⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3713,(R u65 Z68 65),(R u65 Z68 65)⟩,Z969,(R u101 (R u65 Z1692 65) 101),(R u121 (R u114 Z2516 114) 121)⟩,⟨⟨Z293,Z3916,Z293,Z293⟩,(R u21 Z1145 21),(R u101 Z1934 101),Z2849⟩,⟨⟨Z501,Z4023,Z501,Z501⟩,(R u91 Z1370 91),(R (R Z2166 u108 108) u122 122),(R Z3205 u122 122)⟩,⟨⟨(R Z697 u16 16),Z4136,(R Z697 u16 16),(R Z697 u16 16)⟩,Z1529,Z2371,Z3433⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3762,(R u65 Z116 65),(R u65 Z116 65)⟩,(R Z1014 u28 28),Z1765,(R Z2616 u59 59)⟩,⟨⟨Z401,Z3938,Z401,Z401⟩,Z1190,(R u37 Z1972 37),(R (R u56 Z2883 56) u64 64)⟩,⟨⟨(R u15 Z530 15),Z4044,(R u15 Z530 15),(R u15 Z530 15)⟩,(R u91 Z1425 91),(R (R Z2221 u108 108) u123 123),Z3252⟩,⟨⟨(R (R u15 Z747 15) u16 16),Z4167,(R (R u15 Z747 15) u16 16),(R (R u15 Z747 15) u16 16)⟩,Z1548,Z2388,Z3501⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3829,(R Z163 u36 36),(R Z163 u36 36)⟩,(R u85 Z1062 85),(R u100 Z1845 100),(R u114 Z2677 114)⟩,⟨⟨(R u65 Z450 65),Z3960,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1225,(R u56 Z2025 56),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨(R (R (R Z590 u16 16) u28 28) u44 44),Z4081,(R (R (R Z590 u16 16) u28 28) u44 44),(R (R (R Z590 u16 16) u28 28) u44 44)⟩,Z1447,Z2325,(R Z3311 u120 120)⟩,⟨Z830,(R u91 Z1592 91),Z2416,Z3564⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
