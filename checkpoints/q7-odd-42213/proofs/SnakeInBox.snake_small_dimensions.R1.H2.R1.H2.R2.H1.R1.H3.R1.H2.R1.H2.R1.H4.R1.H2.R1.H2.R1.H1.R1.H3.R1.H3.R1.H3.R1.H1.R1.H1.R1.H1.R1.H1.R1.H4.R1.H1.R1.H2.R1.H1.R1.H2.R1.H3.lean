import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s2720664 : Store4 := (node (node (node (node (node (lf 57349) (lf 4362592315) (lf 62129454243941) (lf 16644333688)) (node (lf 3025491222364862709779) (lf 876621) (lf 679987) (lf 117661971955796)) (node (lf 12953329809) (lf 5839167571) (lf 3293453) (lf 12953329809)) (node (lf 12819226767) (lf 69825498701903) (lf 3318163) (lf 12819226767))) (node (node (lf 2483134469) (lf 35738289143856) (lf 13429720636300764741676) (lf 16644374648)) (node (lf 29139004465157) (lf 7315529805) (lf 1153060608667254972) (lf 136353804124246)) (node (lf 99517145063557) (lf 51682885648454) (lf 3162411) (lf 99517145063557)) (node (lf 106114751733905) (lf 17114587355) (lf 3252619) (lf 106114751733905))) (node (node (lf 4764917767) (lf 811075) (lf 110620845065368920025317422) (lf 139650057355316)) (node (lf 2214780949) (lf 5302181903) (lf 141304359002361) (lf 16913301604)) (node (lf 385069) (lf 16711950553) (lf 3350935) (lf 385069)) (node (lf 103366241058964) (lf 123710025113761) (lf 139647641436176) (lf 103366241058964))) (node (node (lf 42333143965709) (lf 12027736546106338197510) (lf 508967238281003088) (lf 14362001475)) (node (lf 12819112087) (lf 62128917192721) (lf 141303419248833) (lf 16913399920)) (node (lf 12684992677) (lf 12839366271999406604316) (lf 3178833) (lf 12684992677)) (node (lf 35738222026805) (lf 468429893160960036) (lf 2064412) (lf 35738222026805)))) (node (node (node (lf 1335429) (lf 69823350956079) (lf 1925227) (lf 12080971828)) (node (lf 1220629) (lf 1695949) (lf 2040021) (lf 14227955796)) (node (lf 319523) (lf 5839151123) (lf 3293473) (lf 319523)) (node (lf 62126769446959) (lf 12913288357932669026382) (lf 3342691) (lf 62126769446959))) (node (node (lf 10000343173) (lf 106115691421873) (lf 132507057627309) (lf 12080144436)) (node (lf 116558232961156) (lf 7315628109) (lf 69826438225983) (lf 126458870415456)) (node (lf 6912598055) (lf 122060287959238) (lf 3309867) (lf 6912598055)) (node (lf 434227) (lf 1843297) (lf 3342715) (lf 434227))) (node (node (lf 11208302727) (lf 55531042086981) (lf 140203907735759) (lf 117660629778496)) (node (lf 2147663880) (lf 14966989007) (lf 141304358969569) (lf 131956831289446)) (node (lf 1433773) (lf 6376087635) (lf 3342661) (lf 1433773)) (node (lf 4161159190) (lf 9445746397716005126304) (lf 12080021532) (lf 4161159190))) (node (node (lf 1187857) (lf 14430036103) (lf 141303419363537) (lf 15302418532)) (node (lf 999903581619568782) (lf 15101206735) (lf 3195139) (lf 17047715966)) (node (lf 3288719375) (lf 139103322218715) (lf 3162451) (lf 3288719375)) (node (lf 35738221977629) (lf 56631493189671) (lf 12080930868) (lf 35738221977629)))) (node (node (node (lf 1597575) (lf 12953575611) (lf 1007723) (lf 14228455508)) (node (lf 29139004465171) (lf 1794255) (lf 2072757) (lf 16913170516)) (node (lf 1368227) (lf 50583239802948) (lf 3309861) (lf 1368227)) (node (lf 62126769446929) (lf 123710025162959) (lf 3309933) (lf 62126769446929))) (node (node (lf 13221798021) (lf 1153027620231151776) (lf 1957999) (lf 123157382692916)) (node (lf 188423) (lf 14832738501) (lf 69826371108926) (lf 136354475212896)) (node (lf 783718705347707014) (lf 122060220711062) (lf 3244337) (lf 783718705347707014)) (node (lf 417811) (lf 53332555735073) (lf 116557896908816) (lf 417811))) (node (node (lf 1122313) (lf 14295867589) (lf 8855513644349823500462) (lf 12885778496)) (node (lf 1270064574820999186) (lf 8781650092566125265038) (lf 141304358772929) (lf 16108052592)) (node (lf 3288703013) (lf 1810525) (lf 3293511) (lf 3288703013)) (node (lf 4228358203) (lf 106993846205060452603936802) (lf 14227767324) (lf 4228358203))) (node (node (lf 2951695233922430500872) (lf 118761216065732) (lf 9445818464107209818288) (lf 16107044931)) (node (lf 4362346525) (lf 15101206733) (lf 3293443) (lf 4362346525)) (node (lf 7449468967) (lf 139103322218701) (lf 3342675) (lf 7449468967)) (node (lf 11658617006051033448476) (lf 468430992672604198) (lf 14228414548) (lf 11658617006051033448476)))) (node (node (node (lf 1089541) (lf 17114325179) (lf 62129722662989) (lf 15436415078)) (node (lf 5704491029) (lf 1053962173398220994) (lf 17181909208) (lf 126458199326806)) (node (lf 55528894275589) (lf 990910679573102740) (lf 3227943) (lf 55528894275589)) (node (lf 106114751783081) (lf 15101321423) (lf 3244399) (lf 106114751783081))) (node (node (lf 4764803079) (lf 1597507) (lf 69826572574767) (lf 15772057652)) (node (lf 5838659591) (lf 6376005711) (lf 140754603065534) (lf 15301697636)) (node (lf 792726454291169416) (lf 136904298930391) (lf 3277117) (lf 792726454291169416)) (node (lf 32988906012708) (lf 436900847076114464) (lf 15771762704) (lf 32988906012708))) (node (node (lf 11342520455) (lf 1630279) (lf 62129856946257) (lf 16913006656)) (node (lf 51129505521685) (lf 62127843434513) (lf 141304224686273) (lf 2064619)) (node (lf 7315234853) (lf 53332555767837) (lf 3244363) (lf 7315234853)) (node (lf 8254906427) (lf 57731139018789) (lf 15435874332) (lf 8254906427))) (node (node (lf 1543675923) (lf 118761216065672) (lf 1007699) (lf 2064451)) (node (lf 4362346513) (lf 16175079633) (lf 3211529) (lf 4362346513)) (node (lf 11879702695) (lf 53332690034775) (lf 3342685) (lf 11879702695)) (node (lf 139101174472885) (lf 130857387475110) (lf 15436374118) (lf 139101174472885))))) (node (node (node (node (lf 155653) (lf 69823350956091) (lf 66527500755045) (lf 2064419)) (node (lf 10134659219) (lf 745551) (lf 67076786634802) (lf 123159530176596)) (node (lf 15100813457) (lf 6107603027) (lf 3244315) (lf 15100813457)) (node (lf 16040583343) (lf 69825364451415) (lf 3342687) (lf 16040583343))) (node (node (lf 2483200005) (lf 35738289143840) (lf 139104396091621) (lf 2064552)) (node (lf 46732801187861) (lf 6241755205) (lf 2089087) (lf 16913186902)) (node (lf 8412526040113556504708) (lf 51682885648406) (lf 3195179) (lf 8412526040113556504708)) (node (lf 132504104607913) (lf 140202699579599) (lf 3187075) (lf 132504104607913))) (node (node (lf 4765048839) (lf 1614019) (lf 110621361574202983892762670) (lf 12885450816)) (node (lf 2214764553) (lf 7449862223) (lf 141304359002353) (lf 139653278580836)) (node (lf 483375) (lf 6376104027) (lf 3178821) (lf 483375)) (node (lf 4228276263) (lf 9445746397716005191888) (lf 286748) (lf 4228276263))) (node (node (lf 9887797121271134789636) (lf 14430101703) (lf 508967238281003056) (lf 14362894422)) (node (lf 12819062935) (lf 12396644407632502292496) (lf 9482770506747171700928) (lf 139654083887216)) (node (lf 15906349229) (lf 12839352759550854397980) (lf 3244369) (lf 15906349229)) (node (lf 35738222026781) (lf 1892455) (lf 17046683676) (lf 35738222026781)))) (node (node (node (lf 1597573) (lf 8523341883) (lf 893035) (lf 12886278208)) (node (lf 1946329107) (lf 1679555) (lf 2039989) (lf 15772319828)) (node (lf 417827) (lf 102157552558725185994768402) (lf 3178789) (lf 417827)) (node (lf 62125695688721) (lf 123710025195735) (lf 3178861) (lf 62125695688721))) (node (node (lf 11074084997) (lf 141300197744817) (lf 139104127393965) (lf 13087703092)) (node (lf 1237015) (lf 3984911095072614285324) (lf 69827176546398) (lf 15033262176)) (node (lf 6912532487) (lf 999917878962077846) (lf 3326251) (lf 6912532487)) (node (lf 3959857203) (lf 53332690051153) (lf 10939924496) (lf 3959857203))) (node (node (lf 13355786375) (lf 55531042021381) (lf 140203907735727) (lf 123158187999296)) (node (lf 2147647496) (lf 16040730831) (lf 141304358969537) (lf 16913317990)) (node (lf 1433763) (lf 8255168603) (lf 3162439) (lf 1433763)) (node (lf 3355754518) (lf 9445746397715736690848) (lf 12885426204) (lf 3355754518))) (node (node (lf 26940249612301) (lf 15503777927) (lf 1153054011731837136) (lf 15436636262)) (node (lf 999903581619536014) (lf 16174948559) (lf 3227907) (lf 999903581619536014)) (node (lf 7449485359) (lf 139103053766869) (lf 3227987) (lf 7449485359)) (node (lf 35738221912093) (lf 61029808136231) (lf 12886237248) (lf 35738221912093)))) (node (node (node (lf 1335443) (lf 12953575599) (lf 1941739) (lf 14362673238)) (node (lf 46732801122323) (lf 1925327) (lf 1876181) (lf 139652204838996)) (node (lf 1351717) (lf 50583239802900) (lf 3326245) (lf 1351717)) (node (lf 11215908654132681342992) (lf 140202833862871) (lf 3342701) (lf 11215908654132681342992))) (node (node (lf 1006706695) (lf 9445602264933595480224) (lf 69826572574823) (lf 125356405981236)) (node (lf 5838659591) (lf 15906480325) (lf 572024230268092478) (lf 16913268832)) (node (lf 1035923583015338118) (lf 123709622509781) (lf 3309873) (lf 1035923583015338118)) (node (lf 1482805) (lf 53332622934096) (lf 117657408552976) (lf 1482805))) (node (node (lf 1140924423) (lf 13758931077) (lf 9372026984762365821102) (lf 15772155968)) (node (lf 1270064576834273307) (lf 1712209) (lf 141304224751841) (lf 16643981419)) (node (lf 4094042157) (lf 53332555817045) (lf 3342663) (lf 4094042157)) (node (lf 4094124083) (lf 1876069) (lf 14362001436) (lf 4094124083))) (node (node (lf 2951695242168969052168) (lf 972891882010476680) (lf 1153054011731607728) (lf 16107724912)) (node (lf 6509830173) (lf 16174948557) (lf 3326211) (lf 6509830173)) (node (lf 4228243471) (lf 139103053717709) (lf 3244381) (lf 4228243471)) (node (lf 106115557187765) (lf 131407143297191) (lf 14362632278) (lf 106115557187765)))) (node (node (node (lf 1409359877) (lf 17114325167) (lf 62129722662957) (lf 1376363)) (node (lf 3556941829) (lf 1679437) (lf 8523833435) (lf 14362173526)) (node (lf 10773132750418740527108) (lf 1761367) (lf 3260711) (lf 10773132750418740527108)) (node (lf 132503030849705) (lf 17114603743) (lf 3285391) (lf 132503030849705))) (node (node (lf 1543626759) (lf 565315) (lf 69826438291535) (lf 131953475846196)) (node (lf 14429642899) (lf 7449747535) (lf 140754602934462) (lf 15772450916)) (node (lf 92919873962120) (lf 16711885015) (lf 3309885) (lf 92919873962120)) (node (lf 32988906012692) (lf 53332622835744) (lf 131951059927056) (lf 32988906012692))) (node (node (lf 9731907717) (lf 56630687883271) (lf 62129856946225) (lf 139650862661696)) (node (lf 51131384602653) (lf 62128917192781) (lf 141304224555201) (lf 17046683755)) (node (lf 7315365933) (lf 53332555702301) (lf 3260747) (lf 7315365933)) (node (lf 4501284810151336230938) (lf 59930162274341) (lf 1925148) (lf 4501284810151336230938))) (node (node (lf 3422724115) (lf 118761216049288) (lf 1007667) (lf 2064579)) (node (lf 6509830161) (lf 15101206673) (lf 3227913) (lf 6509830161)) (node (lf 12819243183) (lf 69825498701915) (lf 3211615) (lf 12819243183)) (node (lf 139101174472877) (lf 15503769766) (lf 1335403) (lf 139101174472877))))) (node (node (node (node (lf 9518817198302440767492) (lf 4362592303) (lf 66528037642343) (lf 2064547)) (node (lf 10403094675) (lf 876623) (lf 2072825) (lf 125358553464916)) (node (lf 15101075617) (lf 5704933395) (lf 3293467) (lf 15101075617)) (node (lf 1450033) (lf 69825364418639) (lf 3162467) (lf 1450033))) (node (node (lf 4630683653) (lf 35738289045536) (lf 139104396091597) (lf 17047027838)) (node (lf 46732801122309) (lf 7315497029) (lf 69827243663423) (lf 139652339056726)) (node (lf 1368103) (lf 47834259308566) (lf 3244331) (lf 1368103)) (node (lf 132503030800529) (lf 14967038159) (lf 3219847) (lf 132503030800529))) (node (node (lf 2582715319200744800263) (lf 1630403) (lf 140203907735783) (lf 13087801408)) (node (lf 2147663892) (lf 4058707078566841466894) (lf 141304359002337) (lf 15435915366)) (node (lf 876591) (lf 6241869907) (lf 3227973) (lf 876591)) (node (lf 4228177943) (lf 8302034753247350751392) (lf 1335324) (lf 4228177943))) (node (node (lf 13892722831) (lf 15503843527) (lf 508967238012370992) (lf 15033172035)) (node (lf 999887088542466190) (lf 12396716465226540220432) (lf 3162371) (lf 16913465464)) (node (lf 3288719399) (lf 12839366271999003951132) (lf 3293521) (lf 3288719399)) (node (lf 33539064504349) (lf 61029942616103) (lf 1376419) (lf 33539064504349)))) (node (node (node (lf 1204359) (lf 8523341871) (lf 909419) (lf 1376323)) (node (lf 3556941843) (lf 1925325) (lf 2072805) (lf 131955623329876)) (node (lf 811043) (lf 1744981) (lf 3195173) (lf 811043)) (node (lf 35737416605713) (lf 140202833862875) (lf 3195245) (lf 35737416605713))) (node (node (lf 13221568645) (lf 141300197630113) (lf 8855504637150434525356) (lf 116560312827956)) (node (lf 188435) (lf 14027432133) (lf 69827176546366) (lf 15772418144)) (node (lf 10847144907794593103878) (lf 122060287959190) (lf 3178801) (lf 10847144907794593103878)) (node (lf 3557187603) (lf 53332690051105) (lf 98965710602256) (lf 3557187603))) (node (node (lf 11208351879) (lf 11953868503918561476612) (lf 140203773452495) (lf 125357211287616)) (node (lf 1269787) (lf 16040714439) (lf 141304358904033) (lf 139653412798566)) (node (lf 1925295) (lf 4501428942933745877018) (lf 3211591) (lf 1925295)) (node (lf 4161060886) (lf 9445746396616225063072) (lf 548892) (lf 4161060886))) (node (node (lf 26940249612297) (lf 127008023109831) (lf 1153054011731837104) (lf 1925187)) (node (lf 1318945) (lf 14027448465) (lf 3252619) (lf 1318945)) (node (lf 4228243495) (lf 123709890928845) (lf 3277139) (lf 4228243495)) (node (lf 33538661785629) (lf 495453140528414790) (lf 1335363) (lf 33538661785629)))) (node (node (node (lf 1597587) (lf 140200686117039) (lf 1958123) (lf 15033761888)) (node (lf 1946329093) (lf 1794243) (lf 1876149) (lf 123159664394326)) (node (lf 55528894341157) (lf 46734747664404) (lf 3162407) (lf 55528894341157)) (node (lf 11216124835161333678124) (lf 15101321431) (lf 3162479) (lf 11216124835161333678124))) (node (node (lf 1543577607) (lf 1153027620231053472) (lf 62129856897071) (lf 126455917625396)) (node (lf 712727) (lf 1695823) (lf 141304358887647) (lf 139653010145376)) (node (lf 792726454291169416) (lf 14564384981) (lf 3178813) (lf 792726454291169416)) (node (lf 29140480991253) (lf 436900847076114464) (lf 123154966773776) (lf 29140480991253))) (node (node (lf 1140924421) (lf 14295801989) (lf 9372022478413690945710) (lf 131954281152576)) (node (lf 1270064576834265106) (lf 62128917192783) (lf 141304224751809) (lf 16644923512)) (node (lf 7315267629) (lf 53332555816989) (lf 3162443) (lf 7315267629)) (node (lf 8254890043) (lf 59930162520101) (lf 15033171996) (lf 8254890043))) (node (node (lf 7674638256168252850312) (lf 114362498449544) (lf 1153054011597390000) (lf 16643981379)) (node (lf 53328528777233) (lf 14027432081) (lf 3350935) (lf 53328528777233)) (node (lf 7449600047) (lf 1135028616763703500) (lf 3277149) (lf 7449600047)) (node (lf 139101174472891) (lf 15973802182) (lf 15033720928) (lf 139101174472891)))) (node (node (node (lf 2483101701) (lf 1581121) (lf 13429734148749317144620) (lf 1925288)) (node (lf 5704425477) (lf 5436448837) (lf 8523833403) (lf 15772336214)) (node (lf 10773348923200854310916) (lf 52232641470535) (lf 3309863) (lf 10773348923200854310916)) (node (lf 132503030833321) (lf 140202699612375) (lf 3309935) (lf 132503030833321))) (node (node (lf 2617368583) (lf 581699) (lf 69826438291503) (lf 136351522422836)) (node (lf 14429642887) (lf 6375989319) (lf 1153061708313116862) (lf 131956697071716)) (node (lf 96768366002312) (lf 15101272277) (lf 3211583) (lf 96768366002312)) (node (lf 29140413874196) (lf 53332488618016) (lf 136349106503696) (lf 29140413874196))) (node (node (lf 11342520453) (lf 12027736550504854511682) (lf 62129856716849) (lf 14227767363)) (node (lf 3394345040695296950284) (lf 53331750395921) (lf 141303956250817) (lf 17047576702)) (node (lf 12685025453) (lf 51132995575837) (lf 3293515) (lf 12685025453)) (node (lf 12819341499) (lf 486445941139456068) (lf 16107044892) (lf 12819341499))) (node (node (lf 5570207763) (lf 647245) (lf 811091) (lf 17046683715)) (node (lf 6510092321) (lf 16174948497) (lf 3326217) (lf 6510092321)) (node (lf 16040468655) (lf 53332690001999) (lf 3244383) (lf 16040468655)) (node (lf 1135012671898730668) (lf 130857387475110) (lf 1925283) (lf 1135012671898730668))))) (node (node (node (node (lf 1106053) (lf 8523358271) (lf 66528037642341) (lf 17046986878)) (node (lf 10403111059) (lf 12175328519692063703106) (lf 2040037) (lf 126458065109076)) (node (lf 303139) (lf 6107619411) (lf 3326235) (lf 303139)) (node (lf 35737416622097) (lf 12913153249393756520526) (lf 3195235) (lf 35737416622097))) (node (node (lf 4630814725) (lf 35738154827808) (lf 139104396091565) (lf 105565196386356)) (node (lf 98966046916740) (lf 5167947789) (lf 69827243532351) (lf 125359358771296)) (node (lf 3154436103) (lf 51682885550102) (lf 3260715) (lf 3154436103)) (node (lf 132504104607889) (lf 17114587351) (lf 3277179) (lf 132504104607889))) (node (node (lf 10134560903) (lf 1613893) (lf 132507192058063) (lf 116561118134336)) (node (lf 1476558856) (lf 14027448519) (lf 141304359002305) (lf 15772467302)) (node (lf 10994736881380318609442) (lf 8255152219) (lf 3293509) (lf 10994736881380318609442)) (node (lf 4161159206) (lf 9445746397716005191840) (lf 1376284) (lf 4161159206))) (node (node (lf 927837190414786694) (lf 15503909063) (lf 508966138500743216) (lf 15033983072)) (node (lf 999903581619568790) (lf 12396716473473078771728) (lf 3187075) (lf 139654620758136)) (node (lf 4228259887) (lf 123709890978005) (lf 3342673) (lf 4228259887)) (node (lf 35738221977645) (lf 61029808365607) (lf 12080021539) (lf 35738221977645)))) (node (node (node (lf 1335431) (lf 11732696719620923932718) (lf 876643) (lf 1597608)) (node (lf 5704425491) (lf 1695939) (lf 2072789) (lf 136353669906516)) (node (lf 1351843) (lf 51132995510293) (lf 3227941) (lf 1351843)) (node (lf 62126769446957) (lf 15101321435) (lf 3260781) (lf 62126769446957))) (node (node (lf 11074183301) (lf 1153027620231151792) (lf 9298226494919463764140) (lf 117659824472116)) (node (lf 5838659603) (lf 15906513101) (lf 69827176415294) (lf 131956428636256)) (node (lf 127004935774343) (lf 118761685827734) (lf 3211569) (lf 127004935774343)) (node (lf 483379) (lf 53332689952801) (lf 13087408144) (lf 483379))) (node (node (lf 11208417415) (lf 11953940561512599404548) (lf 140203773452463) (lf 126456722931776)) (node (lf 1270046982634954770) (lf 16040845519) (lf 141304358904001) (lf 16107044971)) (node (lf 1053944579064430754) (lf 122060556427418) (lf 3227975) (lf 1053944579064430754)) (node (lf 1531963) (lf 6913040483) (lf 1597468) (lf 1531963))) (node (node (lf 44533509529617) (lf 14564335753) (lf 1085498367919390896) (lf 1597547)) (node (lf 2214830097) (lf 132506252353743) (lf 3260675) (lf 2214830097)) (node (lf 3154436111) (lf 139103322218709) (lf 3293523) (lf 3154436111)) (node (lf 11658630518499585654812) (lf 495453140528414758) (lf 1597603) (lf 11658630518499585654812)))) (node (node (node (lf 873787397950718084) (lf 17114341567) (lf 1941613) (lf 15302197348)) (node (lf 3557007381) (lf 1925339) (lf 1745077) (lf 125358687682646)) (node (lf 55528357404677) (lf 50583239688212) (lf 3211559) (lf 55528357404677)) (node (lf 11216124826914795126800) (lf 140202833862863) (lf 3211631) (lf 11216124826914795126800))) (node (node (lf 2617319431) (lf 1153027620096835744) (lf 69826572574799) (lf 12080472116)) (node (lf 5838659603) (lf 5436465223) (lf 140754603065566) (lf 126459138850916)) (node (lf 96768366002340) (lf 15101272279) (lf 3244349) (lf 96768366002340)) (node (lf 33538661720085) (lf 53332622934048) (lf 126453501706256) (lf 33538661720085))) (node (node (lf 1188959098322862084) (lf 8412670172895966150788) (lf 1974385) (lf 136352327729216)) (node (lf 33537319477275) (lf 53331750412305) (lf 141304224686305) (lf 2064491)) (node (lf 4094009381) (lf 53332555767885) (lf 3195211) (lf 4094009381)) (node (lf 4228341787) (lf 55531981545509) (lf 15301640220) (lf 4228341787))) (node (node (lf 1204243) (lf 118760544960648) (lf 1007715) (lf 16644595832)) (node (lf 53330676293661) (lf 132506252353741) (lf 3178761) (lf 53330676293661)) (node (lf 4058562945784431820814) (lf 1826911) (lf 3293533) (lf 4058562945784431820814)) (node (lf 106115557138605) (lf 15973802150) (lf 15302156388) (lf 106115557138605)))) (node (node (node (lf 4630585349) (lf 35738356260897) (lf 13429734148749316948012) (lf 16107503728)) (node (lf 5704687637) (lf 6241787981) (lf 13946306040904549089338) (lf 131955757547606)) (node (lf 95119098552453) (lf 52232641372183) (lf 3326247) (lf 95119098552453)) (node (lf 106114751766673) (lf 14967070935) (lf 3342703) (lf 106114751766673))) (node (node (lf 2617434119) (lf 680003) (lf 69826438094895) (lf 16912908340)) (node (lf 117657878806662) (lf 7449731143) (lf 140203706269886) (lf 136354743648356)) (node (lf 96768365985928) (lf 16711885013) (lf 3277119) (lf 96768365985928)) (node (lf 32988905898004) (lf 123710025212065) (lf 16912613392) (lf 32988905898004))) (node (node (lf 11342585993) (lf 12027664488512300269574) (lf 62129722499121) (lf 14228676692)) (node (lf 10805797015) (lf 62127843418129) (lf 141303956119745) (lf 136355548954736)) (node (lf 15906250925) (lf 12839366271999406669852) (lf 3342667) (lf 15906250925)) (node (lf 1548349) (lf 486445941139456036) (lf 16643981340) (lf 1548349))) (node (node (lf 5570224147) (lf 745549) (lf 811059) (lf 17047249022)) (node (lf 10625756967207516209168) (lf 8855446076609906966672) (lf 3244301) (lf 10625756967207516209168)) (node (lf 16040452263) (lf 69825498701911) (lf 3293535) (lf 16040452263)) (node (lf 1564735) (lf 130857387475110) (lf 16107462768) (lf 1564735))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xc8a24fc411093d 0x11e425746eb8602 0x1bbe04f81ba8ddb 0xe8c19446f18352) (w 0xfc423f81ca8de7 0x1bde04f80c48deb 0x1394273850b0239 0x2d406246f9800a)) (q (w 0x1bf621984ac8df7 0xc8a37fc47b0391 0x6a40e447018902 0x1c1618083128e07) (w 0x1c1e1c882630655 0x7a4384c0970375 0x146e2cd851a8e17 0x1c3626a84d30c95))) (q (q (w 0x1c3435984df0cb1 0x1acc08286588e1b 0x844109814e8e1f 0x1c461e783ec8423) (w 0x1c4e26584c10cb1 0x163a38ac5a50aad 0xc04190458f8b36 0x130626084988e2f)) (q (w 0x12ea38cc40508c9 0x99c1fd471b842e 0x1c7e133832e8e3b 0x12aa390c3950659) (w 0xc0418a472388f2 0x1c9e134832a8e4b 0x1a9a394c207095d 0x6a40de472b8806)))) (q (q (q (w 0x5cc0b781c68e5b 0x1cbe128831882df 0x18fa398c1a3046d 0xee2245c48b090a) (w 0x4940e343b986ee 0x1cd6247868e8e67 0x123c3164737890a 0x157239dc4910e73)) (q (w 0x51c14385290b02 0x1244242863c8e7b 0x51c27a852a8e7f 0x1d0621984b08a57) (w 0xab613b82ad04f1 0x18063008677002d 0x12ba33bc269065d 0xdc41e147438936))) (q (q (w 0x1d1e24083148e8b 0x12c2294c529028d 0x81c0e347498862 0x1d3624081ba8e97) (w 0x1d2e3a5847b0e51 0x14943a7c5a109d5 0x1d3c2ac4751800a 0x6e23a7c287000a)) (q (w 0x16842ac47538352 0xc861bf83208eab 0x71a3abc2070449 0x6a40e3475988fe) (w 0x13ce27a84f28eb7 0x13d6188847d07b9 0x1d6a05fc087017d 0x28c189475d840e))))) (q (q (q (q (w 0xe9c25b475f86b2 0x11cc0af846a8ec3 0xc9a217c46b085e 0xeea3b1c37f016a) (w 0x2642e4476585c2 0x13b427580048ecf 0x13b60ef86f089d7 0xef23b4c4790625)) (q (w 0xc4a3b5c0fb05c2 0x3123b6c1bd0902 0x27c396476f8156 0x1d463a881468ee3) (w 0xa1a292c525028d 0x7cc0a745598ab2 0x1dce04c85dc83e7 0x1d9a3bac09f0379))) (q (q (w 0x11ec2574767813e 0x139c27280048eef 0x139e1ac831289cb 0xc923bcc0990bc1) (w 0xc0412c877b816a 0xeda3bec2670d46 0x3cc1db477f86b2 0x1dea3c1c3590f03)) (q (w 0xe8425f47858602 0x1e260ff81cc8f0f 0x17223bec4850ef9 0x6a40e5478b89ce) (w 0x1e3e13386808f1b 0xeea3c8c0510191 0x12040e5445d88ba 0x1e5605a8793864a)))) (q (q (q (w 0x1e523cbc09b0195 0x1e3c3ccc12504b2 0xddc196477d8efa 0x3a405f80ea8f1f) (w 0x3a6244877c817f 0x6a409281ff038d 0xa1c38a857a8efb 0x1e6e0c882268e2b)) (q (w 0xf120f9c1f703e5 0xabc23641f7872a 0x11f41f6479d88e6 0x10cc255479f864a) (w 0x1e8e1c883288f43 0x7ca3d2c38b0651 0x12ea0f9c1f90db2 0xf3c1f747a78736))) (q (q (w 0xdd61ba83c28f53 0xfc23d5c2cd08a5 0x11dc1f647ad88fa 0x1ec617883cc8f5f) (w 0xe541e547b386e2 0x8dc0cf82108f6b 0x1eb4192419f8462 0x1ede199832c8f5b)) (q (w 0x1ee634684330d0d 0xf32025c04b07f5 0x13cc00242af855e 0x1eee17c847489e7) (w 0x118a3dec3930659 0x19416847bf8866 0x3400380a885a3 0x7ec0fa814e801b)))))) (q (q (q (q (q (w 0x1f061a0849883eb 0x93c14387550a89 0x53c10c84ba8a8b 0x115620a84548433) (w 0x95a228c41508a1 0xcdc38342578486 0x4c608881308e0f 0x114a099c1110265)) (q (w 0x104c2164453882a 0x48e0878122885b 0x10823aac4150f55 0x102c20f44218816) (w 0x1076205841c883f 0xc2a084c1090259 0x8ec127412d847e 0x97e11e825e849f))) (q (q (w 0x98212ec23d04b9 0x41c08d4261847a 0x93611d824c8237 0x1102185c40d0885) (w 0x103c1e84441881a 0x476083811c87a3 0x1be20cfc101033d 0x13c40024443820e)) (q (w 0x13a6274800489e3 0x51a002c4ef0009 0x148c0a344ef8a42 0x51e29381468a43) (w 0xa1a291c555050d 0x156c14345278aae 0x155e2ae82868aab 0x4b2143c55f050d)))) (q (q (q (w 0x15ac096455b8ade 0x157e2b6812c8abb 0x4b22b5c5710259 0x16241e8412d8ad2) (w 0x15b62c383d08ad3 0x127a1e8c58507a1 0x16a424f456f8b4e 0x14562d18514893f)) (q (w 0x16522a5c5a30a95 0x168c27745718b46 0x148e2d1852289df 0xf42096c5a30259) (w 0x169428643d18b46 0x16162d2858c8a1b 0x1482274c5a509d1 0x169429345218b4a))) (q (q (w 0x15b62d2856c8a4f 0x143a27dc5a109f5 0x168428c450f8b42 0x153e2d0854e8a33) (w 0x122aec5a10ab9 0x166c0a340058b36 0x15562cd8554828f 0x1412280c5810a01)) (q (w 0x160428445058b02 0x151e2c085468a13 0x15922a8c5810aa1 0x16042bb45658b02) (w 0x15fe2c0857e8aef 0x155a278c58109e1 0x16042ad45578b02 0x144e2a085128ab7))))) (q (q (q (q (w 0x147a283c5410a0d 0x150427e451f8a82 0xa3e147801689fb 0x5a121c243002d) (w 0x8e400b45418cde 0x91612280168473 0x5a145c28b002d 0x183c00b4295852a)) (q (w 0x161e33480168b03 0x5a2c4c65f002d 0x19ec00b458d8c8a 0x166e33f80168b2b) (w 0x5a2d0c673002d 0x19ac00b45a38cc6 0x169e33380168b4b 0x5a2d4c62b002d))) (q (q (w 0x173c00b45af8b5e 0x5600a8298802f 0xa622e7c5ef0531 0x4414c400b8016) (w 0xa662fe85ce8023 0x8e22a0c5fb0a81 0x4342b442398bda 0xf4608683d08ad3)) (q (w 0x1602086c10d0ad9 0x17dc2c3456d8bca 0x161e2f885888b03 0x16522c4c5eb0b19) (w 0x181c2cd458d8c0a 0x166e2ff85a08b2b 0x16922d0c5f30b45 0x17d42d345a38bf2)))) (q (q (q (w 0x169e2f485a88b4b 0x5a2d4c5ab0b5d 0x7a42f040178b8a 0x6b40d587508b57) (w 0x4400a86008b5f 0x89a2e7c6d50016 0x6a40dd45e583d2 0x18ec21986348bdb)) (q (w 0x17f60c882248bdf 0x183e31d84070c65 0x18ae20184070d91 0x1c6a322c2ef0785) (w 0x150c126465f874e 0xc14181874e8cc7 0xd6404c83168ccf 0x19ae3a381ba8cd3))) (q (q (w 0x1d0a337c0ad09d5 0xb6c143467386f6 0x126c255467b85aa 0x118237cc67b0cff) (w 0xdec33f471b8832 0x102c20684628cff 0x155c2c884208e87 0x1eae0d881c88e9f)) (q (w 0x3b43b747c3815a 0x1f1e1a983108f8b 0xd4c3e4c37b076d 0x1f3624081c88f97) (w 0x7c60f881470a71 0x1f223e7c4c70cbd 0x22c27847c986aa 0xf3c21983ec8fa3))))))) (q (q (q (q (q (q (w 0x4400a85888fa7 0x11ec0e347d58016 0x2c00885948faf 0x85c11947d98dba) (w 0x1f7616d83bc8fb7 0x1c9a337c0b10cdd 0x51c29f4727817a 0x19da29fc1d1041e)) (q (w 0x6bc2414677817a 0x59c0b584ac8fbf 0x8fc11d83108fc3 0x59c0b584b08623) (w 0x5943eb87e08fc7 0x133c3ed47d782ce 0xb9429185608fb7 0x1586133832885cb))) (q (q (w 0x152220fc155083d 0x8ec012824d09e6 0x1f9619a832c8fc3 0xf7a3f3c4c3096d) (w 0x130c25d47e9881e 0x59c0b281cc8fd7 0x1f6e08087da8fdb 0xfc23f7c3a70cb5)) (q (w 0x5943d440418082 0xf3c1ef47f182d6 0xc5c12486668fe7 0xfb2188c3110626) (w 0x1023fac2bd0586 0xa8420f4041807e 0x1fde1d386e8883f 0xd8a3fcc3cf07b9)))) (q (q (q (w 0x13ac2ba808f0116 0x12aa3fdc5590aaa 0x12ba3fec411081a 0x1b5a3ffc203093a) (w 0x125c34848018922 0x201613383f49007 0x9d2403c3cf0081 0xaec255480985fa)) (q (w 0x1fa2405c3810776 0xf5424147e98816 0x540088580901b 0xcd438f480f8016) (w 0x200e24888029023 0x1f52409c3770655 0xa8427a47d58ca6 0x96440944f5853a))) (q (q (w 0x20561c084ae9027 0x91240bc49d0959 0x442d04819802a 0x206e34e80150016) (w 0x8ca40ec2670661 0x158240fc1a70202 0x10c42554561866a 0x208e13382789043)) (q (w 0x12ea412c2b9076d 0xdec2ab48278436 0xdec2ac48298702 0xc0c3e3482b8702) (w 0x1b7400a87d88f8f 0x20b618584628fb3 0x206613182691031 0x1b4400a80110b35))))) (q (q (q (q (w 0x98c1d28328905f 0xab412b82769063 0xfd40bf81309067 0xb4138483587f6) (w 0x95c138402d84f2 0x12dc0c1845084f3 0xbd413941838976 0x10ba02dc05b04a6)) (q (w 0x86c25c442f8892 0x1fc411248378896 0x20e61a484828fe3 0xeea41dc3a7097d) (w 0x10c12f47f58fea 0x209641283bc907b 0x20fe1028129038d 0x19bc420c12b0395))) (q (q (w 0x210e294852509e2 0x211615d82b707d9 0x63411347f58fea 0x92c04e8316908f) (w 0x212e26e84989093 0x1dfa426c33f0931 0xba41e5484f81ee 0x3940c0806690a3)) (q (w 0x12402540e581ce 0x185c203861e8093 0x39e26384b88097 0x6062728543049d) (w 0x3a61fa80e907ed 0x12aa429c09f0625 0xb4c2324855886e 0xf3c20083de90af)))) (q (q (q (w 0xcdc17c83ca90b3 0xd0c1a4831290b7 0x8fc11e877a90bb 0x8fc04f8314847b) (w 0x2642e6485f8476 0x173611d823f062a 0x3cc430c0970189 0x219607e80c490c7)) (q (w 0x120a433c2070bf9 0x112c25e48698352 0x173424b865c90d7 0xbe419b83c28b9b) (w 0x1974247867890db 0x1734314486f90be 0x111425b45cd90de 0x1f7e0ea87de90df))) (q (q (w 0x21c605181e90375 0x9e2439c26704ed 0xcdc2128279805a 0x1c223ddc7bb05f2) (w 0x2ac39047098352 0x6a438548758392 0x21de42f865c8e17 0x88a19cc3390e41)) (q (w 0x14bc0cb4721840e 0xab613382ac90f3 0x11ca43dc1030795 0x3ec3b2487d834a) (w 0xabe15784a08ecb 0x1c9a43fc1e90bd9 0x11d2440c395066e 0xe4c1e148838346)))))) (q (q (q (q (q (w 0x221e1038220910b 0x722444c26707f9 0x22360d4888b840e 0x11ca43dc39b10f5) (w 0x3dc111488f85d6 0x9a613488329123 0x12da449c2f904f5 0xbbc21748958726)) (q (w 0x72a217c4cd0512 0x542c348978e02 0x226634580110016 0x72c10080790ea1) (w 0x114a3a8c1c7107e 0xc04192417d82fa 0xff622283fc9137 0x2276105820d0e79))) (q (q (w 0x197a168c2ed05a1 0x294279465f89a2 0xbc4008489f8126 0x1c040e448a185d2) (w 0x25c2ee4701816a 0x1b44005882e9147 0x16be2d781ba905f 0x127a452c30f0bd9)) (q (w 0x10c19248a78696 0x88a454c0b90396 0x3c406248ab83fe 0x22be07d83ba915b) (w 0x12e2391c7230645 0x15542af48b1888a 0x137e26f87c09167 0x170a301c4910c05)))) (q (q (q (w 0x112444745c3812e 0x1f761ab87dc911f 0x179c083810b0379 0x180c2f385c30c06) (w 0xadc23c8320820f 0xb4c1dd410b9016 0xcec24c432186ee 0x109417b84748b87)) (q (w 0xabe1b882ae8bcf 0x15a22a1c54b0a85 0x9041e8454b8482 0x436120810c87a3) (w 0x22c2120c45f083d 0x100c3d4441f8986 0x15a6201880688bf 0xab20d3c1a70fb5))) (q (q (w 0x10043e942ad8676 0x1f4e20187f28c07 0x1d3a217c293085d 0x135c3dd474f8816) (w 0x13d614f84f48f77 0x1f6e310805f0b79 0x1fce1a98357050d 0x25608380950fa1)) (q (w 0x6023e8c1190379 0x131425b4181820e 0x202e05a86ea900f 0x71a458c2b30941) (w 0xfba45ac1d103a6 0x1d660b581670eb2 0x203a45bc0b5018d 0xcf41e1480f8d76))))) (q (q (q (q (w 0x2bc19148b985f2 0x149c2bd83889177 0x113e22784be917b 0x4400580150b51) (w 0xd241d948bf8b72 0x5c423248c1868a 0x11e442a48c382ca 0x231610b87a690ab)) (q (w 0x211a463c3490abd 0x106c39e484781f2 0x41c1f083df054a 0x232e13387a49193) (w 0x982466c6ff0959 0x6ac37748cf8aa6 0xeec14f83b691a3 0x139608384e4853f))) (q (q (w 0x13a2002c1070009 0x41c33344e9820e 0x13ce08384f28ccf 0x13c2275c10709d5) (w 0x41c29444f1820e 0x14ae083852a8a53 0x13ba292c1070a49 0x41c29044ef820e)) (q (w 0x51e08381468a43 0x1cf2188c1070621 0x41c0f8473d820e 0x1fee08387fa83e3) (w 0x14fa3f0c1070fc1 0x41c337453f820e 0x210e08388428cdf 0x22723a8c1070ea1)))) (q (q (q (w 0x41c2d7489d820e 0x41e083889e8b5f 0x227e278851d0211 0x1a5a469c5550ae9) (w 0x13c429448d58926 0x2366285811c91af 0x636172818d0e79 0x13de02b84e509ed)) (q (w 0x13c428848db8fa2 0x236c00e844291bb 0x12c246dc09f0eea 0x442d248df870a) (w 0x238635680150016 0x238e21282f308d5 0xfba472c4f3050d 0x11d2473c1cb08fe))) (q (q (w 0x22c2211c2f90846 0xac09b48b18562 0x25c2e8402b827a 0x6ec474c09f027b) (w 0x58c0af823291d7 0xdf41bc855882c7 0x5ae0b5844091db 0x95418c802904e5)) (q (w 0x6a405a81c88883 0x2014382869c91df 0x68c30e48f1882a 0x28c2ed48f38da2) (w 0xd4425086d891eb 0x23d4115841311e2 0xbe423548f18452 0x21d247ac413082a)))))))) (q (q (q (q (q (q (q (w 0x1b6243ac1ff0352 0x23c6478868b091e 0xfe247bc4930d75 0x124436c48f984b2) (w 0x23c447ec63911f7 0x23fe20a880491e3 0x1efa479c40511e5 0xc5c36886dd07b6)) (q (w 0x1db430e81a3042e 0x203c31c809f0806 0x123424883510d16 0x104c0c284a1091e) (w 0xa4c14b82290456 0x1b6447886c7051a 0x8ae24286d88453 0x31a114c2290daa))) (q (q (w 0x12a40e648f1813e 0x6ec04b85da9203 0x105407386d89207 0xb6439e49058452) (w 0x126c0b684190836 0x12c43df8719093a 0x123440787a90956 0x102414b8293051a)) (q (w 0x22fc0c284330cda 0xa3414b82930342 0x68c36888f30db2 0x241e48286dd0c3a) (w 0x153444e88ef04bd 0x10c20c841b0a4e 0x180c3d487bf057a 0x203c345809f10ba)))) (q (q (q (w 0x1244246848f0c72 0x19b42048185120e 0x10cc14682970526 0x68c36888f30db2) (w 0x23ce48286dd0c3a 0x1b6447984850da9 0x1b1c20a80e891e7 0x215c1e5490591e6)) (q (w 0x101c0e481050952 0xc9c407848106ee 0x226c34584930ef6 0x2d414b8293051a) (w 0x68403380be901f 0x8a4149814d0262 0x13402780ea8263 0x225c1bb81050262))) (q (q (w 0x203c12c83f9024a 0x201434e8185016a 0x23cc36384b90dba 0x23d436884150452) (w 0x23e2026c9050daa 0x2d444b8327024a 0x1a7402688e106fe 0xa341498297100a)) (q (w 0x23cc36384b90dba 0x225a026c4150452 0xcf4356404f816a 0xc9c44d837f0d16) (w 0x964402869d016a 0x105411484b90dba 0x1341fa88f30d8e 0x13620a88f30d8e))))) (q (q (q (q (w 0xfd2075c4f3119d 0x201434e83f70f32 0xddc098428d882a 0x8b4092812f112e) (w 0x1a74026861d016a 0x23cc3638415100a 0x19c1bb80be825f 0xfe412c826b064e)) (q (w 0x684116814d025e 0x134114861d016a 0x1b1c20a88050d3a 0xef2026c29311e6) (w 0xae4472406786a2 0x4be3bb81c6817f 0x4c605a87cd0ef5 0x8840a6c1e90bb5))) (q (q (w 0x71e0268653030a 0x894114c0f10bb5 0x120c1a5856e845b 0x4ac27583090646) (w 0x14941e7866d0396 0x1d42149c409028e 0x46414980b9038a 0x6e40dd8201022a)) (q (w 0x61433684090442 0xa3436381a9107e 0x194c0a6804d0ca6 0x123436c428d809a) (w 0x1340a686528527 0x81c41d86dc829b 0x88414bc1ff082a 0x1343298185029a)))) (q (q (q (w 0x1341038652829b 0x53434e81c7051a 0x1aea026c2930d76 0x13447e414d892a) (w 0x55c0ad83de809b 0x88620188f6838f 0xf7a146c4151129 0x79c29542938226)) (q (w 0x2e43d643f783c2 0x3f411240b984b6 0x15be295859e8973 0x1cf230ec2070961) (w 0x240a3a8c41b0832 0x1054236479983be 0x210a3d6c04d0826 0x1b423e6c09b011a))) (q (q (w 0x19bc29247ad8f5a 0x194c26c86d8901f 0x13cc2b5483b8da2 0x2c4056844290af) (w 0xe0421d84aa912b 0x1eb641d87ac919f 0x53241dc56909e1 0x27431c87fb0ad2)) (q (w 0x1b543368409013e 0x123c34583570456 0x1b1c36c80c90196 0x312479c415100a) (w 0x20ac3fd84eb015a 0xe041a1866d0812 0x124c3fc86ba91eb 0xd5c15182a90d16)))))) (q (q (q (q (q (w 0x23cc02a805311ea 0xdfc34e88050d8e 0xeec2dc83430702 0x11bc16982fd077a) (w 0x1b740268413082a 0x135c35680fd0986 0xc52154c6d10db2 0x1fcc33381070a8a)) (q (w 0x534345863906ae 0x14c36384030442 0x23cc40285b900aa 0x1b54336840905fa) (w 0x1054026846f0456 0xe041bf869d0826 0xb4c1de83bb0686 0x1ab407e82a908de))) (q (q (w 0x105426184d70dba 0x1b64368804d0826 0x105436887ad08da 0x19aa083c04d0826) (w 0x80c40b414d813e 0x7de19b81f68407 0x13ca110c0f30bb5 0x176a057c0af0166)) (q (w 0x202c34542a983d6 0x8ca236c6d9091e 0x16e637881df020a 0x23ec24786390d16) (w 0x7fc14b865309b6 0x1282335c6d9009a 0x6ec1a886d183be 0x27c37687770626)))) (q (q (q (w 0x123c36e86390d16 0x194c26d828d11f6 0x11b434e866b045a 0x8b636c86ad0826) (w 0x422146c4c50519 0x145c09786ff007e 0x12c43ff84330a42 0x6240c78409095e)) (q (w 0xa3436e8297020e 0x1340ff85b88827 0x16e626d848f0d16 0x10dc15181530e79) (w 0xc4c24d849d0376 0x12bc3bb84b1062a 0x27c3f185b90dda 0x23ec24786390d16))) (q (q (w 0xa3436e84130ca6 0x1024116846d0d3a 0x1b6435681070cda 0x104e47f86c6845b) (w 0x1aea2dcc4910c71 0x1b540838407091a 0x2743fd422b8456 0xedc14f80c50fea)) (q (w 0x10c110866d0812 0x126c1f783ed038a 0x41c21987a108ee 0x11b434e88ff0d8e) (w 0x8ae36c822d0456 0x1a2a073c41501cd 0x1b741158415891e 0x1a7414b865301ce))))) (q (q (q (q (w 0x8ae36c81ff08da 0x16e2236c46d0d39 0xd4c16a873d03c2 0xa7c111818f0312) (w 0x3f425c83b70776 0x8b4083866d0812 0x1b6420a822b0db2 0x41c3a08412845b)) (q (w 0x1b7410b80e686a7 0x8b4329835301cf 0x8ae11586d908da 0xd82116c0990bb5) (w 0x13ec2ba805701de 0xe415185590aaa 0x1c9438282bd003e 0x226c42e86fb116e))) (q (q (w 0x8ac3368409045a 0xd4e36c8415016a 0x1e64119833710e9 0x104e47d86390352) (w 0x3b4114865309b6 0x1b641a9869d009a 0x6a446d42298d5a 0x17f415484910c72)) (q (w 0x41c33682070446 0x31406580b1015a 0x104a116c6dd045a 0x8b432984db020a) (w 0x1a74146804d0452 0x105435686d906a6 0xe4275404d8db2 0x1dec064808f013a)))) (q (q (q (w 0xc0447680b50df6 0x8a6115866d0812 0x1bdc065803f11b5 0x18e404f81a90eb6) (w 0x1f0c0c784910bfa 0x8a434e8297044a 0x41c33680fd0fba 0x227433781c88453)) (q (w 0xe0433684091056 0x884026422d8456 0x7411680e68443 0x6a442e80cb02ae) (w 0x18e404f86f10e5a 0x194c11087dd11f6 0x13436c822b0452 0xdc3c9404d820e))) (q (q (w 0x1052073c0b50072 0x34a026c6d9009a 0x145a069c08103ae 0x1bf2083c1090a42) (w 0x4940e641d78f5e 0x2e609580b88443 0x8a60b6817507dd 0x8ae43884810ebd)) (q (w 0x1192116c1250eb5 0x17f2146c2c30572 0x131425d429781f2 0x13cc12d83248553) (w 0xd1c2414353815e 0x15542ba8360868f 0x104e04c85c68813 0x1fca20ac1f90b95))))))) (q (q (q (q (q (q (w 0xeb41be80c5015e 0x83a057c3010626 0x3bc069420f8a7a 0x13cc02b87c30362) (w 0x39c143850709fa 0x22dc42e82a30496 0xaf418983150df6 0x2d437583010ef6)) (q (w 0x11b623086ce81a7 0x60227dc2070959 0x7c2a244fd8546 0x141e19280c7057a) (w 0x2bc1d6801f0195 0x2be18083150626 0xa8c375885d0a0d 0x141e1808313062a))) (q (q (w 0xfac0e6453d816a 0x155614e83bc8a8b 0x7bc0a3c1470a71 0x16e617c82708aeb) (w 0x120a2edc74907f1 0x11822fec411081e 0xa1a31cc2b7057e 0x12c425782bf0936)) (q (w 0x194e21c84b0857f 0x19ae24e81d1095d 0x13f618984fd0629 0x18ea336c0b70101) (w 0x1eaa345c63109ae 0x1340a7469d816e 0x8460268210829f 0x7d20cfc04d033d)))) (q (q (q (w 0x13410c41f5809a 0x2e026800a8433 0x52008c04d0021 0x13440c4015809a) (w 0x13602688a08d5b 0x169a0e1c1c30905 0xaf445e46bb8016 0x1b5610285288d8f)) (q (w 0xc4a36cc0990bc5 0x22a236ec3010ef2 0x4435d46fd8352 0x12443b346bb802a) (w 0x15b236ec6dd0e0a 0x8622b6c00b002a 0xfa408446ff906e 0x7840f385288e0b))) (q (q (w 0x10c3c487a68e4b 0xf82075c35301d6 0x86c2274353879e 0x32407387fa8437) (w 0x113e2e680b5013a 0x113a399c7330271 0xdf41ab83ad0686 0x1734057437d8dba)) (q (w 0x34c28340af86fa 0xd74363878486fb 0x1b741a185e106bb 0x23c075444f8b9a) (w 0xa8c2c18315013a 0x131415e84090712 0xc042ea8785016a 0xd0c1ae86dd0686))))) (q (q (q (q (w 0x2bc22785cd0dba 0x2d43b3837c815f 0xd642e440eb8c52 0x14e02980c886bb) (w 0x120a069c0d30a79 0x1b64069437d8e0a 0x2be40580af0cfa 0x2c00a8011002d)) (q (w 0xff43be841e8713 0x1026008856c87fb 0x113e10281890449 0xf7a283c16d0211) (w 0x178229ec113082e 0x34a2b6c0990922 0x34e075856d0b9a 0x72c253820d06f9))) (q (q (w 0x10e425640eb8392 0xc043b3831486fb 0x135c32c456d8366 0x10e4231458389c2) (w 0xac09181368d8f 0x48e0ab811c8057 0xfa413046dd8376 0x147425385510906)) (q (w 0xc7c07581cb0392 0x9c47240eb870a 0x98618a81bd0546 0x13ac292820d057d) (w 0x19ac013815709e6 0xc3c15188a5037a 0x2dc3b38260857f 0xe0c1c280eb064a)))) (q (q (q (w 0x1bf40d481b3015e 0x3ae06985cd0602 0x1bac05b82bf0ad9 0x1bf40d480eb0e2e) (w 0x34c05785cd0602 0x2be069830110a6 0x2de05786371002 0x103c180841110d1)) (q (w 0x177a057c0af016e 0x13243e040b78132 0x3ae07885de81a7 0x177a05bc0b70625) (w 0x2de18080b706b2 0x4ea130c4330f5d 0x175215fc051024a 0x4a41f7430181e2))) (q (q (w 0x1f02192c435061f 0x5c4256438589a6 0x134e01b84f68993 0x154623382bb08c5) (w 0x8622b6c037113d 0x1134403466b904e 0xda41b886ba889b 0x6d60da83e08dd7)) (q (w 0x4ca1f0c1890d8d 0x4ce09f813b02f2 0x14fa0bcc3d70629 0x1c160e586fd82da) (w 0x11d238bc2f70799 0x44409b474985e6 0x4ac46b4777821e 0x19603280748ef3)))))) (q (q (q (q (q (w 0x6ec0de81e70239 0x7bc106814680eb 0x80436a414782ae 0x1dee00e81be8dab) (w 0x7443bec1570ae9 0x1e2602f813e8f0b 0x1e4e08282110461 0x11ca3c5c7670f15)) (q (w 0x101c3534799888e 0x123435f47a78d5e 0x217c0d684fc8f57 0x13f60d18776835b) (w 0x48e3b881230de1 0x1dde35e84050d6d 0xfe23ccc2eb0f31 0x3b445543f9824a))) (q (q (w 0x1ebe27887248f5b 0x23123e0c3371195 0x135c2f347e389a2 0x108e26b84228bcf) (w 0x1efa333c23f0ccd 0x8ec0c047bf880a 0x19b60d8866c8303 0x1eea3a8c40b0ea1)) (q (w 0x4a43ac44238846 0x1eee10588168eb3 0x19b23f4c7e91191 0x36c18b466d8612) (w 0x1ffe1ae83b68ff7 0x2a0adc15b08c5 0xc2a400c2f105d2 0x2642e2456f8ade)))) (q (q (q (w 0xda41c783c69017 0x60614e81809033 0x209e36184030d99 0x20de31984030c69) (w 0x1752395c72b0d51 0x17e2429c1a910e2 0x1dda2fbc5f70806 0xbc18c45f98c56)) (q (w 0x42e08583ba805f 0x1dde26b84c30d69 0x21a60ac815108cd 0x17420bdc17b029d) (w 0x7ac294487186de 0x7b4294487583c6 0x61c25c489b83ca 0x22860d581ba830f))) (q (q (w 0x233421888f90261 0x88605a8221016a 0x882452c0af0e75 0xafc45b4221840e) (w 0x6a439681130396 0x227a15fc8a5016a 0x17f429048a98612 0x42444f85170612)) (q (w 0x74073815703a2 0x72c45b85ed02da 0x17340d4872d11de 0xafc30480e7816a) (w 0x83445442bf87c6 0x173438088970646 0x54411345fd816a 0xc9a0dfc1e7037e))))) (q (q (q (q (w 0x3f411147018086 0x22ae15084629153 0x2d444b87010bf9 0x2bc24785d08bfb) (w 0x1aea15fc2bf012e 0xafc452437386e6 0xdae1b583728e03 0xe0c183c3070645)) (q (w 0xc2618488ba8647 0x1f421b9c1e90ba1 0x25c37d40a18142 0x21ba44bc0f30707) (w 0xba41e148a5871a 0x22f604180a69177 0xbbe17783990795 0x1762226c3970899))) (q (q (w 0xd6c1de48c581e6 0xb9402a84f29193 0x3cc2e242e5850e 0x105620a85c89197) (w 0x89c111818f0da9 0x239616d88c891b7 0x42a1b1c8d306c5 0x21d446d410b86fe)) (q (w 0x36c06c85ec91a7 0xedc1aa867a81b3 0x6843c443558776 0x236c22788748f13) (w 0x220a476c55711b7 0x1034236488389b2 0xb7443c446d8816 0x23b20c6c18d0a42)))) (q (q (q (w 0x234279487991ca 0xb7446448ed8136 0x196176806485bb 0xbb623e831d07d9) (w 0xc7602c805d0b35 0x1c02464c48d106d 0x1dec06547018922 0x23be082860a8ef7)) (q (w 0x1182479c09510e9 0x129c0e148f585be 0x5443df41c3919a 0x23e607c80ca91ef) (w 0x23ee059825b064d 0x3c4456809511a5 0x1e7c254832691a7 0x1762193c0b50262))) (q (q (w 0x81c312479f812e 0x127410584ae91fb 0x157e2af8482895f 0xc4a47fc3330651) (w 0x13140c1474d8e9a 0x6442f2873a9207 0x191c2d882f90d1a 0x2416057848f0ba2)) (q (w 0x7a417c879b0d3d 0x19242e985b30c5e 0x12441a780df065a 0xf0c0828103120a) (w 0x1e6e1b483c701da 0x1282216c48d0859 0x2bc317490583f6 0x123c30849078c5a))))))))) (q (q (q (q (q (q (q (q (w 0x242e05785869213 0x3c2f9890d891e 0xca2487c0130012 0xe4445d491184c6) (w 0xe4419b89109177 0xcdc1c888509223 0x90c35685b890a3 0x4400a800b105e)) (q (w 0x2bc44c4913866e 0xe2c3cd48999036 0x245e05185ec922b 0x2ac45f80ef10c1) (w 0x1ed4195838905f6 0xcdc48a8395020a 0x12442d348bf89b6 0x1ab414788bf917e))) (q (q (w 0x220426d8337122a 0x246e08288509233 0xcdc48a89190532 0x4143d9491989b6) (w 0x246619b84db1232 0x1c1a48ec0150016 0x24723e2c8510f8a 0x247619b84db122a)) (q (w 0x246e48e84db1235 0x24761c084370961 0x6e064801b0189 0x96e095825b0f29) (w 0x1b3a08bc11707bd 0xe4c15447438e86 0x32c01a83108553 0x199a3cac849018a)))) (q (q (q (w 0xc5c1898035003e 0xfc248fc0c50196 0x15a406480370072 0x15a63f682248073) (w 0x3240d7803711ad 0x15a40e481cd0036 0x91419445698f86 0x248605786488fdb)) (q (w 0x248e29585930841 0x1a0a38dc2db0e35 0xfea492c0af091e 0x17cc493c2670222) (w 0xe8c1ce86ba9253 0x241e2478906873b 0x54412f854f0a49 0x97e42c87bf0c72))) (q (q (w 0x201a38ac715070d 0x81c46648078726 0x1712496c0ab1257 0xc14189492f83d2) (w 0x1ec2049c0931263 0x12442f447b186da 0x148429781929267 0xef415c891e926b)) (q (w 0x202c1ac88e50efe 0x242fd80171196 0xfb22fdc00f0026 0x17c241ec3ef107a) (w 0x17ee302848f0bf6 0x1ed2465c1b31265 0x232c30247b5820a 0x24ce1b383c69197))))) (q (q (q (q (w 0x4c004890d0c09 0xd9c14c4937801e 0x249c2d0493986da 0x3c0098009126e) (w 0x12f43e28450924f 0xe4c0a58457042e 0x16842fd85f509a2 0x3c0098009126e)) (q (w 0x232c2d38927013e 0x52e0098009001e 0x162404f892f0bd9 0x232c2d385f10296) (w 0x52e00780130012 0x52c228c48f0c09 0x249e01b80c68297 0x17ec2fa89190c09))) (q (q (w 0x4c00489370b42 0x24bc11145f5801e 0x17d446585a70b12 0x17ee00780130012) (w 0x81c2fd80f10b89 0x52c30385f50b12 0x52e0098009001e 0x168a0fbc2fb03ed)) (q (w 0x10c4219812507fe 0xcc405588cd039a 0xe222e2c14b048a 0xa2c147829501e2) (w 0xe9c19843898296 0xca419082728beb 0x17ee248858c8643 0x181e0a583350fd9)))) (q (q (q (w 0xe2430386f70b0d 0x2ac1d385fb0b4e 0x17d60a582450bea 0xe54258845d11c1) (w 0x15a4055833106ee 0x15041038225031e 0xa3c12282950472 0x16541c4814b0516)) (q (w 0x27427843898bea 0x5fc229445d811e 0x128c0bfc3fb07ea 0x115c0a58245051e) (w 0x17d645f858c88a7 0x20ac303c54f1079 0x8e42a087a1119e 0x114c2d184330636))) (q (q (w 0xc541ed825e917f 0x11ec23c81d9037a 0x27c1148043117e 0xf3c22f86030e36) (w 0x123424785810b0e 0xc6c2a084050b1a 0x169c22985a30866 0x181c2ac425f8bf6)) (q (w 0x173c242858c88a7 0xa2c147829504be 0x17d4470425f8296 0xe243ea824504be) (w 0x52c1458295051e 0x97c1bb85c484bf 0xffc092812e88f7 0x12c42d1812f8862)))))) (q (q (q (q (q (w 0x97c122847b0e82 0x144190425f8296 0xc8619780ab0192 0xe243ea87cf0b19) (w 0x52c1458295051e 0x163212fc25f0b2a 0xa5412f881b121a 0x97e0a5828b051e)) (q (w 0x1c9a197c48f0b19 0xe2c39343ff8722 0x52410a81fc88f7 0x13143cd41fd83ba) (w 0x80403c81c8842b 0x1e62e6852109d2 0x8a61e782290fe1 0x1656417800b04bd))) (q (q (w 0x136178804d002a 0x842017c031005d 0x67c0d0823502c2 0xb3c19540318202) (w 0x9b43d14161859a 0x9b624786e88343 0x1f82166c36d0e2d 0x14c0cb42a5854a)) (q (w 0x1484278852f0166 0x89c11181670a52 0xb3e38281c88167 0x1eaa2dcc2670b71) (w 0x10a43a445c5890a 0x1ab4131800a8853 0x17d6246860e8b9f 0xf2a2fdc4570e7e)))) (q (q (q (w 0x1e82070c16101c2 0x153c293882b0936 0x1fd422941618a9a 0x181c29244538fba) (w 0x2f405d87ec8c0f 0xd5c33346ad865a 0x70e1f481c28e0b 0x106c3df815110b1)) (q (w 0x99c301863487d3 0x524015471784b2 0x5260b0883c8057 0x17220b0c0fb0b59) (w 0x94435d473f81e6 0x6860d085b90f82 0xccc0d08493106d 0x16b407d80c88343))) (q (q (w 0x2ac411805100be 0xe7c35d47498e3e 0x15843a482f30592 0x124c30788370c12) (w 0x124c30742c9866a 0x68616486310342 0x75a163c2c70de5 0x3c448f41d78866)) (q (w 0xb262e486370ece 0x2322020c0411081 0x241c2fa83370b72 0xef2179c48b0c7a) (w 0xe74437435d86ba 0x1dfc1c087948c1f 0x614211863106b2 0x77c3198637044e))))) (q (q (q (q (w 0x3c40d0862d0ece 0x17d441b82670b92 0x1bce245863d120e 0x130c22288e30c1d) (w 0x122c31e89070bea 0x183c37986408c1f 0x1bce245863d106e 0x68431682d306b9)) (q (w 0xd76245863d120e 0x24ac103816b0971 0x1d2648383310156 0xddc1c088290b3a) (w 0x18a41de83bb06ae 0x18cc20185fb0c6e 0x241c0d0862d04ce 0x20dc307864101fa))) (q (q (w 0x7322cec48b0c7a 0x16642758207006e 0x2ac3a4808f0192 0xddc1c083310f2a) (w 0x18dc31483b71092 0x1d2a047c0fd120e 0x23c1d583fb024a 0x18cc20185fb0b3a)) (q (w 0x241c0d0862d04ce 0x18f441b860f0c82 0x22c413c408f8916 0x1a2c17c833705e6) (w 0x17ec379808f0c62 0x20dc13385f50342 0x23e245863d120e 0xbce3b3873f0edd)))) (q (q (q (w 0x109435d839f0662 0x18b426c87991106 0x189c0d184230c62 0x6842fa8609011e) (w 0x18f441b890704ce 0x5841ae43ab8916 0x108c31883ab05fa 0x17d404786270346)) (q (w 0x241c13386090342 0x1234245863d106e 0xe7c1d286ba811f 0x1a2c19b89148343) (w 0x169a1aec9070c62 0x2ac3c843ab8176 0x16663e7864087f7 0xb262e483590591))) (q (q (w 0x11f4194825907d9 0x241c496832a8b3b 0x3f43ee82c88b4f 0xcd4318862d0702) (w 0xddc48385a7066e 0x123431989070e2e 0x18cc38b89068b4f 0x169c30e45f5891a)) (q (w 0x17bc133812e8b4f 0x115c10389070b4e 0x169c40e85ee825f 0x4bc1bb8457120e) (w 0x2ac1fc81cc825f 0x99c2188207025e 0x241c22b85a70bde 0x18c43b38864825f))))))) (q (q (q (q (q (q (w 0x4fc08f8219098a 0x86c2b0825f0c5a 0x17c1d380bd0176 0x6140c885ad0c12) (w 0x2ac09786410bd2 0x106c0f8411f920e 0x219423182270132 0x12fc318843101fa)) (q (w 0x7fc10082050552 0x190448386330c6e 0x866047848d025e 0xcdc26282fb10f5) (w 0xbee2d6821b8c62 0x18b410c82970972 0x190448383a70ac2 0x47e08f80ab025e))) (q (q (w 0x15c03d807909f1 0x32400d803909ee 0x2ac31b8629018a 0x47c31a8633079e) (w 0x1234047848b0c7a 0x15e0c88189031e 0x16b402b80fd0435 0x4bc32089070322)) (q (w 0x3f407c82fa80af 0x2540f84079920e 0xe40e881c70a52 0x8941138229018a) (w 0x18d41e7805700f2 0x18dc31480ab023e 0x18f42468633011e 0xe609786410916)))) (q (q (q (w 0xf3c21888050c69 0x15e20d81c708c6 0x7c41aa828d0591 0x1f7431b86290a56) (w 0x119416a82c880f7 0x18b43ee807b02ea 0x18c402b81d11022 0x89c11281ff0552)) (q (w 0x18cc09786410072 0x47e483808f091a 0xd5431683770fc9 0x8a429581f100f6) (w 0x18c402b811f0c6a 0x89c0ff81d10552 0x18cc31b8629044a 0x4bc3208039120e))) (q (q (w 0x4e202bc08f091a 0x1c44092845b0526 0x99c31a83cf07e2 0x23c1ce833104b2) (w 0x4bc320848d0c66 0x17c0c28039120e 0x1ee0c885ad0c12 0x18cc1e787f50591)) (q (w 0x23c246848f0c5a 0x22c425a8804823f 0x63e13382750662 0x18c410cc3931205) (w 0xbd40c78635023e 0x241c03d82890536 0x115c09786410072 0x6442d6860900be))))) (q (q (q (q (w 0x18d202bc1df00ae 0x96413384310e22 0x7fc1d38331097e 0x18cc04780570446) (w 0x190401c8907091a 0x4bc3208079025e 0x136c17887b48073 0x241c48d8907066e)) (q (w 0x114a02bc0390c4e 0x20c435d40798f96 0x1ffc316407b920e 0x15c39f8630823f) (w 0x19041ce8182825f 0x63e22b82670e2e 0x241c0d082f30655 0x63c39d80570c62))) (q (q (w 0x18cc483807b0522 0x1c5c2cc407b891a 0xe4313848d0c66 0x1054250418f920e) (w 0xecc20b835106b2 0x52416a83810c72 0x1f3c32086030bde 0x18dc3148635079e)) (q (w 0xe431384570636 0x1234319808f0536 0x241c03d848f0c5a 0xc8210dc0570c62) (w 0x16e129805b02c2 0x63c33b80bb04be 0x1c7c02b863100f6 0x190203dc9070436)))) (q (q (q (w 0x189c03d84c70bea 0x11e43c541618072 0x1c7c1bb86350f42 0x18c40b089070656) (w 0x1ec263864100ae 0x68203dc0390c4e 0x2ec12f832900b6 0x584483807b017a)) (q (w 0x16e39d80570c62 0x1194461849d1269 0x1e416a88cf01f6 0xfa41f7871b0292) (w 0x18a43e786410bde 0x189c22b831b0c6e 0x241c19a862d0072 0x15c3188635079e))) (q (q (w 0x18f42468633011e 0x47a01cc05b0916 0x18c402d8377066a 0x18c439f890700ae) (w 0x1d9c062405780ae 0x15c19880ab025e 0x241c02d83350c5a 0xe6483803904ce)) (q (w 0xbe419b86eb0785 0x18ec48386310d16 0x3d416e40578072 0x16e483826300ae) (w 0x18b41ac8767123d 0x15c2e48637091e 0x3d402d890704c6 0x10ec131837700ae)))))) (q (q (q (q (q (w 0x172448382670c6a 0x16c3f3864080b7 0xddc01c863b0862 0x1234319808f0e22) (w 0x241c133863504b2 0x3d43bf873880b7 0x1e6483826300ae 0x18c431680f50efd)) (q (w 0x16c03c8395091e 0x16e2d689070b92 0x4e203cc2fd10f9 0x69402f846f0a7a) (w 0xfc421881250c12 0xf3c12c808f0e22 0x18cc48382670c6a 0x18ec02d82fd091a))) (q (q (w 0xe5402b405b8072 0x15e48386310512 0x1aec45d836f04f1 0xd7402d848d00ae) (w 0xe431d868b05f2 0x15e4838631066e 0x1c4422f80430ccd 0x13d43c588490fea)) (q (w 0xd441b5862d00ce 0x10c402b808f0c6e 0xf3c245863d0fce 0x18ec261886f0c6a) (w 0x1b4424686330072 0x189c21380f70446 0x7fc2e487cf0dfe 0x241c02b85e90fd6)))) (q (q (q (w 0xe431d86410986 0x19e4838641074e 0x1ee19587270755 0x1e0c2e440f586ee) (w 0x15a08fc73b00ae 0xd6439d412f8e7e 0x3d20a4c0570b92 0x1d9c3ca402d805a)) (q (w 0xb4c01683350c5a 0x18cc31b8149077a 0x47c0978381091a 0x241c02d805700ce) (w 0x3cc1ac879480cf 0x3d631b85c90ece 0x241c01683350c5a 0xbac15a805b0c66))) (q (q (w 0x15c01c863b00ce 0x11243f3402d891a 0xcd4220807a823f 0xedc1a880f50c5a) (w 0x18cc16885ad01f6 0x123417582b500b6 0x241c01c863b00ce 0x1cfc14f405b80ae)) (q (w 0x126c41e854d0a4e 0x111c255863508ee 0x18dc314805b0862 0x190415a808f0636) (w 0xe431d8067023e 0xe940168057120e 0x1f9a016c067120e 0x22ca01cc4490746))))) (q (q (q (q (w 0x1c8202bc34900fa 0xb431f405b81fa 0x19e27082cc805b 0x15a402d81530449) (w 0x15a203dc0fd040e 0x5740bd407d82a6 0x74396408f83ba 0x174a07ac7970136)) (q (w 0x4be317811f812e 0x526277858b0839 0x5761b2827f06bd 0x17fa0b0c25f0b35) (w 0x2bc350414b8296 0x10ac482417b8d1e 0x6860608222831f 0x7760e485070395))) (q (q (w 0x85210dc4fd0295 0x40c0fb4215871a 0x94e19b85b883ef 0xc212fc40b1245) (w 0x102c0a44031821e 0x9d614c89128293 0x1b02149c0f710f1 0x1b2a14dc6cb0806)) (q (w 0x2292164c6e1080a 0x200435642cd899a 0x1f0419b87b5072a 0xbae1c9832885a3) (w 0x191a179c0af0d09 0x7440e442f59242 0x123c34341d383a6 0x123c2f042fb815e)))) (q (q (q (w 0x188a190c5d105fb 0xe3c499432b9212 0x16ac38485e08693 0xd7e16383ca86bb) (w 0x1ba21b2c70d0931 0xd040698365111a 0xce2069c48b0752 0x2d435143398156)) (q (w 0x219a069c0d30672 0xac413c433981f2 0xfac39142b184e2 0xd960ec88a68683) (w 0xa4a1b5c3a10975 0x32c02a8197123a 0x13bc27880950a5a 0x1d5c33987d710ea))) (q (q (w 0x78c0f580b1015a 0x81c07e805b00f6 0x173407a87ae812b 0x1b5c04a85e0873b) (w 0x173404a43a38b9a 0x5ac3ee873a812b 0x145c28f85270b3e 0x22d410188150212)) (q (w 0x19cc1d181f103aa 0x1ec058839d02a6 0x1f0c3ab87d70b9a 0x25407e805b040e) (w 0x1ee101860680b7 0x22e204ac4030ff1 0x148c331416b899a 0x7c622e852883ab)))))))) (q (q (q (q (q (q (q (w 0x1ed2101c20509dd 0xa440c1439d866e 0x11940aa89348523 0x2404027415588c2) (w 0x1b406243a3816a 0xaec44e406d818e 0x17b437684ab03da 0xc5c23c8303053a)) (q (w 0xd641d980a30ebe 0x1ecc40c881a8577 0x12840478470874b 0x7cc016408f884a) (w 0x77c08f85ec8757 0xb21d9c6130e62 0xaf41f643ef8922 0xf041df808e87e3))) (q (q (w 0x1114226886f1036 0x23e2f9841f059a 0xb361b483711035 0x17b21dfc1f90059) (w 0x17cc0f9802d025e 0x2b4421412f83be 0x11ec1ff801083e7 0xfe601281d48783)) (q (w 0xd921ffc3590d21 0xd960ec84a70a56 0xbca20ac4d70e89 0x215444e42f3891e) (w 0x9843d044178dda 0x106e26a86e084c3 0x107635180af0d21 0x1a7c212c0af0d19)))) (q (q (q (w 0x106c24c833b067e 0x109e19d841c8837 0x137442684851096 0x111e05785d08857) (w 0x121420e44498ba6 0x8be10b822e889b 0x5da20dc42b0835 0x5bc21e81290eb2)) (q (w 0x228c3964453841a 0x6a445181ba88df 0x1096247842488e3 0x218c23dc0f50cdd) (w 0x1f14417449181e6 0x136c48a81050f66 0x124429244b5866e 0x12d435785dd03ca))) (q (q (w 0x55c0db84250d3e 0x1b3c229846f08e2 0x124636481a90ce2 0x3cc07a88950189) (w 0x5da25ac1b702ae 0x10f409484bb8fae 0x1eea25fc20d02de 0x12fc3be88b507ca)) (q (w 0x1b3c2378471096a 0x20ba1f2c1a90ce2 0xcdc48a8851055e 0x12d626d8105055f) (w 0x123c25a84ed0d19 0xf9435784250d3e 0x1b8c37084910c56 0x106c36486df043a))))) (q (q (q (q (w 0x12463e7869e87cb 0xf961f286e1084a 0x6cc37082bf0921 0x123c370449187ca) (w 0x2bc168869e896b 0xb460a584b50d1a 0xb4616884db0dc1 0x7240e9816d0ef9)) (q (w 0x12bc0f744c78396 0x131c33785371056 0xc5418982a3004e 0x55c0db81a90ebe) (w 0x31407984c689bb 0xaec0a386ec89db 0x13741988377095e 0x13b405588110d1a))) (q (q (w 0x11c434f81b704ce 0x19c436782bf08de 0x87437081a90366 0x124437182d10d5e) (w 0x21cc2fc414787ca 0x72c0b687788577 0x1b820e5c1a90e06 0xf9634f82d1884a)) (q (w 0x1c1a212c36d0e5d 0x136c157446f8176 0xb4434f86e103f2 0xabe0828147005a) (w 0x17e41e787f50f29 0x2ec35e871f0d92 0x3cc3b986cf092a 0x582168c5dd06b2)))) (q (q (q (w 0x12540e0812104d2 0x4840fc86e08243 0x48634682d1063a 0xc4416b878f0769) (w 0x2ac05680b109ee 0x2a400c80c50196 0x2a604480f306b2 0xad442283b901c9)) (q (w 0x1a40548795010a 0xaec27b86bd0d92 0x91c00f84950e3e 0x2b4058805108fa) (w 0x31406584e70cd2 0x3404486710d9e 0x4842ee835901e6 0x1a34357802d0c3e))) (q (q (w 0x51c15783e5096a 0x314055841b0dbe 0x48404485dd01e6 0xb41f284b50c3e) (w 0x1b7c15786af028e 0xa7405f400d8836 0x2b405880550606 0x139c334877f077a)) (q (w 0xd6404c80c50196 0x4042dd84b50d1a 0x1b3c00680ed0bba 0x3615786af0ce2) (w 0x7c14e80b1017d 0xef406583050606 0x139c334877f018a 0x1a607983590132)))))) (q (q (q (q (q (w 0x1e52042c2b90779 0x1a42ee40a9904a 0x1abc00683350d1a 0xf943678671055e) (w 0x2fe014827a801b 0xcdc17c84e10f69 0xb43b3813c81cb 0x1a9405786928203)) (q (w 0x4f612182708243 0x10720a3c33d0849 0xa7c1b141c1892e 0x9ee17d869884d3) (w 0x1a5a157c9250d29 0x78446842b985e6 0xb4619f84268577 0x1a5216bc0d30d65))) (q (q (w 0xde418342f3815e 0xc1e055833085f7 0xfcc015431d911a 0xae0bf875502fa) (w 0x4400a83891131 0x5f61b8836f0016 0x5fe1dd834306c5 0x126135804904ed)) (q (w 0x9ae00a80110b29 0x13aa13bc49b0e29 0xcec34043358f86 0xe0448f433f867e) (w 0x1bbc0f484488687 0xd6405443638352 0x1c2c2e940a981e6 0x9e21c4c64906f3)))) (q (q (q (w 0x1221dac3f508d2 0xbfa003c00704ae 0xb2c02f8499076a 0x1c41a83f504f2) (w 0xca2003c4870912 0x20cc005844d073e 0xfd413c82cb000e 0x1072003c4870912)) (q (w 0x1214244800704ce 0x1c7c1fd82ac800f 0x3f40038489089a 0x12624282d70cb2) (w 0xaa156c4850c45 0xab424c80e90996 0x6cc024841b08ae 0x1c14484870916))) (q (q (w 0x1214168848501a6 0xae04680c4800f 0x86440382c701c1 0xb2c1ba40498726) (w 0xa440c184b70512 0x34e1c280d281c3 0x1622074c70b0ba1 0x80a05dc0bb017a)) (q (w 0x10b425040bd8402 0x19c17784088307 0x19e10e88ef0692 0x7c6094812b03e1) (w 0x2bc308833d00cd 0xe72033c4e10c26 0x394033420385f2 0xd642aa891e80cf))))) (q (q (q (q (w 0x186c2e384130cd2 0xb1e057832a8523 0x186c30680690b8d 0x188a033c0670c2a) (w 0x19c19542d1891e 0xbb40e188e685df 0x2d421987a1064e 0x11f40bc87748387)) (q (w 0x247a0bcc09f08fe 0x1c31042ed813e 0xbdc20a40078c32 0xbfe1d3866a85ef) (w 0xcae36b848f0d11 0x7e401681010bd9 0x1514193410183be 0x207c34981ff119a))) (q (q (w 0x2d407785b1034e 0x9ea0d3c0af09b2 0x40418d81a70e02 0x4041c183ee8203) (w 0x129c0e14101888e 0x1a343dc88cd0e46 0x2bc34380b50202 0x24ac1f583a28203)) (q (w 0xc6c193810105ea 0x4060578687016a 0x100c0d3c48d0571 0x2bc18d86870202) (w 0x25c0df41018e02 0x6cc05341c381e2 0x7e624b802c814f 0xb2193c4950059)))) (q (q (q (w 0x6cc15f43499006 0x6ce0d988bc857f 0x1f42016c1c10059 0x1dd20e0c24b0e8e) (w 0x7c00e83150902 0x227405881c8803f 0xae409082490622 0x9c181848d0fc6)) (q (w 0x245c18b831302ae 0xfbc0d480a30eda 0xd441668449056a 0x72634086610d36) (w 0x92617483990791 0x136c2f9818f0f25 0x184c0ff8732831f 0xf240b1815f04de))) (q (q (w 0x63c44c838f0306 0x77c08984a1074a 0x9240d486f10ee2 0x136c1d986810392) (w 0x57e20e810507de 0x8d411b8213025d 0x1a7c0d184e1020a 0x135435141058c26)) (q (w 0xc60188788825f 0xd64018876b0b65 0x174c0978499067e 0x1a52018c41b0c26) (w 0xbaa018c03109be 0x122097c33704ce 0x12615484c5066e 0x208a026c2e90099))))))) (q (q (q (q (q (q (w 0x1e940264163866e 0x9aa0c1c3370882 0x1b2a0c7c27508ae 0x63c3e081c9891e) (w 0x11c0b042139222 0x99c0c1808304e6 0x51c0e482531022 0xcdc10982f104a2)) (q (w 0x17e413086e8808f 0x6ca0c1c3e30dca 0x7e41ca87b7017e 0x51c19b82f104a2) (w 0x37c1a7800a817f 0x2fc48887b70366 0x4cc388861681bf 0x4ce1f187870862))) (q (q (w 0x12a40e5859d0101 0x1cb40e981570dfa 0x6a42f686f50e06 0x4cc271821d06ee) (w 0x38c37285f908da 0xb4c17c834f019a 0x1224017800b0052 0xf141e3848f0032)) (q (w 0x37c12c80ab0366 0xcdc48888ff0f6e 0x11c1f185cd0926 0x22041bb8089017e) (w 0xe2c196401983f2 0xcdc0418707002a 0x342714081817e 0x1b942fc81330306)))) (q (q (q (w 0xf1c1a782f901c6 0xbc0058029078a 0x29c24780df0912 0x1edc47f825903f2) (w 0x20444083951222 0xf8c24983370032 0xcba00cc0bf008e 0x641e0831904aa)) (q (w 0xd3a00cc337017e 0x541c5832d010e 0xcdc05f89110032 0xd9c23780148033) (w 0x1952014c01906da 0x173c3d1402f801a 0xd9c19b814b04d6 0x4f2023c01906da))) (q (q (w 0x4449c800b048a 0xa402382f91222 0xcdc00c836706da 0xda41b885ce8033) (w 0x1ecc3cd826a8053 0xd7a023c33710a2 0x7a42e940818726 0x2f446c40838c92)) (q (w 0x5c40ba875a810f 0x7940f6880e8113 0x133c1d5822e814f 0x23415240bd8346) (w 0x1dd41ef872d06a6 0x2fe0d483cf0806 0x1cc03880ef00c5 0x20f413e88450582))))) (q (q (q (q (w 0x14cc27f8553032a 0x1dc27884eb09e6 0x17c02c85b30b42 0x46409c805100ba) (w 0x2f405f8113022a 0x1c4409281290256 0x17cc20183cf08be 0x10c432481a30cc2)) (q (w 0x1a7c22286990896 0x1a5c24686a280b3 0xb4c457405980b2 0xddc03c84730b66) (w 0x41434a8217097a 0x192426781a300b2 0x1a8202cc6130d3e 0x1a7c32480590856))) (q (q (w 0x1ce07680ca80b3 0x17f203bc2af0d65 0x2d402787630682 0xb941dd404f86fe) (w 0x1f24065810b053e 0x1e61bf830901e6 0x12c205ec04d0785 0x33621984a311fa)) (q (w 0x188a06fc1e11141 0x19c30540e3891a 0x42e104865280cf 0x20f2094c1510ea5) (w 0x12b429084770a9a 0xd64042412b902e 0xb4430885c70522 0x834093875a810b)))) (q (q (q (w 0x1d6c01f8702824f 0x4f610388908267 0x7ac0f187d70319 0x23f409e8293044a) (w 0x1f24251860d0c36 0xb44308877f0702 0x9e209ec3bd01ee 0x98c14480e305a2)) (q (w 0x12c2008006828f 0x1e30f80e30c2e 0x1052025c0a50381 0x188c48a8409072a) (w 0x3c406280ab0e0e 0x171c16886110826 0xbe41638613066e 0x213a052c2ef0c16))) (q (q (w 0x3dc1688611010a 0x29430a80858b8e 0x296168861100ce 0x19e16880670c21) (w 0x52e05284d70c45 0x185407b83590279 0x19c16886110296 0x130c31140678b8e)) (q (w 0x19e05280670c4a 0x180c21982bd00f5 0xf3c06683e90452 0xb1c07186170c36) (w 0x188403380070c3e 0x1c7c30c4007855a 0x3c445680070156 0x171c16886110826)))))) (q (q (q (q (q (w 0x184c0428615066e 0xb2c0a34007858e 0xf0a03dc2c70c26 0x85403d804d02fa) (w 0xe4c3118807098a 0xcdc30f80070c4a 0xb1c30980850c2a 0x85405e400780ce)) (q (w 0x1ee19b8393098a 0x1ed2042c36902f9 0xcdc48a80a5809a 0x104c054861509b6) (w 0x19c003860b0c46 0x185c2e382c70c26 0x186c168861101c6 0x21443d987d8800f))) (q (q (w 0x292033c337122a 0x136c19b891501ca 0x2f62478692814b 0x33605286a5015e) (w 0x332071c0af02bd 0x4040af413d8fc6 0x5ea09ec0a5027a 0x123c052813d09be)) (q (w 0x4f60cc8006814b 0x227a0a3c133020d 0x13243ad414b8266 0x2c42724171841a) (w 0xdc0ee4175815a 0x14540ba878d11e2 0x1782091c1230a16 0x6a4091417d87fe)))) (q (q (q (w 0x122c01883888247 0x4fe09f80068063 0x1a09ac135000d 0x74440b413b8276) (w 0x2b405884f68307 0xdf20c6c0c50196 0xa8413b4195841a 0x11d40cd84548333)) (q (w 0x59c2d741b388d6 0x89c01a82230386 0x25c0f480cb018a 0x178445686588383) (w 0x72607e83008387 0x16d20e9c0af0ba5 0x1cc3d941dd81fa 0x123c14585871016))) (q (q (w 0x6ca0f5c16109ae 0xa2426b84150726 0xacc17c83370b1a 0x584494801904ae) (w 0x6ce00382430636 0x6ce0d9848d0b19 0x90a0f6c4cd1109 0x6cc2d0890b08a2)) (q (w 0x91c33480168367 0x123c2c381b30b4a 0x17da0d9c2430c0a 0x15440742139252) (w 0x12e42d481c703a2 0x4e40c281a5044e 0x58406280cb00a2 0x4e607e82390a82))))) (q (q (q (q (w 0x71e405848f0be1 0xf3c07e82290271 0x98c0f582988273 0x224c48a827100a2) (w 0x169426b833705f2 0x180410981c70272 0x58449484850b46 0x12342c08111021e)) (q (w 0x17ac2c6831b0366 0x86c2c6890f000e 0x1a400b410f800e 0x8e42a0818f0b4a) (w 0xa3c19788990b0e 0x5e08782950516 0x132088c0af0655 0x4c087404d85f2))) (q (q (w 0x43e07c81dc8027 0xd9209cc0af0641 0xcf43d841618822 0x40624781008367) (w 0x11a0e3c40d0add 0x64211404790b6 0x15e11f805683a3 0xfe20eac23b03a9)) (q (w 0x131404741dd8476 0x7e04e801e811f 0x1a04ec23f082d 0x68c003419d833a) (w 0x6960d280068347 0x1a0cdc19b000d 0x174003405f80be 0x1e09b800680bb)))) (q (q (q (w 0xaa054c0990151 0x1f4111402b815a 0x17c404407d844a 0x7ae044830e826f) (w 0x26c063801d0379 0x6b624081ac818f 0x84e18a82a3049d 0x32a10ac2f902c5)) (q (w 0x1dec0e0410f821e 0x706078809703d2 0x86e2ef80eb10c1 0x89e22e893109e1) (w 0x12ca11bc09f0e99 0xa9c176882b087e 0x226c10684eb0cd2 0x9fc176423989e2))) (q (q (w 0x8e406e80d50506 0x1da40f28503013e 0x2b4058866f013e 0x8ee0d480a08473) (w 0x3140798239046d 0x8de07980990476 0x53e0ce819b029d 0x66e18d82bf04f5)) (q (w 0x1aca0cec0230239 0x204c0eb4239891e 0xc6c03b423b8e82 0x9c012872c847f) (w 0x83e290820e804b 0x1caa121c37f11f5 0x68c11742458926 0x192c38585d4845f)))))))))) (q (q (q (w 0x2400780128493 0x3e249829a8013 0x4e1b88369031d 0x191a0c7c3910c89) (w 0x2c00b424b814a 0x132005c0150022 0xcf41e583c706ce 0xe5c1c6800a8023)) (q (w 0x1c42008c1b30022 0xd141a34015857a 0x21c41d81ca802f 0x202043c2010daa) (w 0x131410c82a90f5a 0x6ce3e786b28103 0x1b120e5c8530c95 0x1b54142840d107a))) (q (q (w 0x6142a98179044a 0x4fc27984f100ea 0x14401a80ad0a16 0x3140df81750226) (w 0x27c07a87710196 0x17340d4831b01fa 0x89436286d482f3 0x4fc03a81850806)) (q (w 0x2b4028850b09e2 0x32c0ba81130162 0x3d43b886f7037e 0x6a40bc80fd013e) (w 0x758b9a 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1805979735667294212),(3,11812520100),(4,163),(5,14631420108),(6,16107708528),(7,1135033564229738601),(8,1153061707440627872),(9,1139534415615680718),(10,4058752127208975491151),(11,53882311630898),(12,15101255893),(13,2147663877),(15,46732801024005),(18,4630945797),(20,9335065932723656384674),(21,3557031955),(22,16913186868),(23,16107044928),(24,16711860310),(28,1148557009375387855),(32,468430992672440327),(35,9445872500154973216928),(36,9408979020254428274903),(37,55531041890309),(38,15101280465),(39,69825498636292),(41,17593662578695),(43,262472003489934794403223273493),(44,1148535560240545856),(45,572015433638223937),(46,1122437),(47,1187977),(50,932341890627543176),(51,77380624540860126845993086),(52,477434892520013853),(54,26939511439377),(57,10804690952),(58,69521167272781759583363125),(59,15034138720),(60,2576143350272675349010304511148038),(61,9408979020254092689623),(62,3911007016940120309782),(64,5172640919135090053105982754005052),(65,963875879145414709),(66,9335065932723051700289),(67,164714279949929983360266106509361577869316),(68,7449518127),(71,631425893486005664245200724054),(73,50583239565331),(74,544994935452770372),(78,314470926044023834573554679852),(80,454892702778236933),(82,16980385985),(83,262463237855265752723526705156),(84,477437092348731421),(87,712789),(89,152464114416257645017047235912217445679108),(91,1116958684795822165),(92,57181517570055),(93,968379483135443008),(94,139654956302420),(95,4464575992128224919558),(99,29140413759493),(102,1144053408674095230),(105,2040033),(108,51130847731741),(111,35738087759892),(112,5192928284126045281299337727115476),(113,1013427578131193941),(114,132506252402881),(115,56080931921940),(116,116553870221365),(117,136347495440417),(122,3557031941),(128,139096744730711),(130,1013427576855461974),(131,32040297616812779986280454),(132,1324114368627269638),(133,572019281391788079),(134,216060880781411),(135,1008885485730430984),(136,876631),(139,3984965149814423920645),(141,1315079681447600132),(142,1315106069726666756),(143,117653515968533),(144,139652339761278),(145,3763586197733159378948),(147,69822545518599),(148,32988906004525),(149,21103725760616665366321801553984733228),(150,14351972260597132320786),(151,140203236532439),(152,5839044670),(153,4161183751),(154,96768164659336),(155,132504440307857),(156,712732),(157,11141415048),(158,12953460911),(159,11812503688),(163,262474118224558294381086736423),(164,4132561619849797025836),(165,252559717577876198672423862276),(166,46733808074805),(167,132503634845858),(170,2292184664061653044444680373518352),(173,4169459613796068098093),(174,1567305453124878364),(175,1013427578131193942),(176,553994985197125676),(177,1040455223410819208),(181,9408924968812025708757),(183,3355828239),(184,69827176079407),(186,213859440975876),(189,136353804877944),(190,138552692973661),(191,17614238568163927229129579126329704476),(192,3689713644246086500356),(193,69826370838587),(195,436884902143975441),(198,297255168934805508),(199,77380144799410672119767247),(202,69827176570927),(204,21103989439369757278445521596268003394),(205,139095066730549),(206,1315106069726666773),(207,1153027620096721041),(208,292768064666263573),(209,16174817457),(210,16174686353),(211,16980295780),(214,30226281675577079130800132),(217,1148541064711774304),(218,31435797993673398306627605),(224,477417848747499549),(225,138551350181908),(227,38085258954455229361668140),(228,15032918049),(229,1008911876090404917),(232,9335137992516717559984),(233,14361993244),(234,32039855012066195602448388),(235,4685981958661636407358),(238,32039855012066195602448405),(245,468430992672464943),(246,77077913344507014826090704),(248,262474421304599456974683562005),(249,2150190453584585924434242635489284),(250,1139516821281816738),(251,123709823836305),(252,1744948),(254,1148556456263917743),(257,1153054010859249857),(263,38085074315869460088864812),(264,106115691282594),(265,97926681156481205154250756),(266,1085494518890553480),(269,1116958682648059926),(272,127002116546625),(275,14942277077604128309252),(276,3837386693622905561120),(277,436895897461628957),(278,11207688245),(279,1153061708514205884),(283,2576128493481046672457165233889309),(284,15034130528),(285,534855082268683806469490794558),(286,712771),(287,15033172055),(288,200118431785009),(289,572013784035155975),(290,8486511197329034125408),(292,123158187999285),(293,1139534415010627648),(294,1459212463857246212),(297,1085494518890553540),(301,6912925703),(302,1468229559387799623),(303,4021840609816753848364),(308,17614238570642527759756376763237924892),(310,17047396478),(317,139103657705574),(323,15053020595190753755202),(326,508963938873499696),(331,62126769553425),(343,139103255052384),(344,8412710711890688999622),(348,139103523487844),(349,46733606740021),(351,139103723774005),(356,1135039062928728169),(359,38085074315868360040349718),(363,16913473632),(366,436891497200328721),(377,123159664394325),(378,117661972824128),(379,9335137992517187469517),(381,53332421566486),(382,1744924),(383,1153061706769203362),(387,122060220710935),(389,13503584176538181550126),(392,262473817100029646078455365636),(398,8191322751507100082229),(401,69825095983126),(402,508963939410526255),(403,1876020),(410,1787965340110602244),(412,69826572197905),(417,2576128492272047065866241891893268),(420,688180),(426,1010193228122421062063626649629),(430,16911966261),(433,963886874194616373),(437,140754602909886),(441,954809304853487669),(444,117653516066869),(446,572024230469156911),(449,47832312840221),(450,16980582625),(469,869298643609600052),(479,139101174472756),(488,213861857525859),(496,4685981960860726730799),(500,4686017992406457950253),(503,2072628),(504,4058752127208774164559),(507,15089914069593136472110),(510,9408979020804250976309),(526,16913187028),(527,1148557009375518910),(528,1639370194458083372),(532,1153054009516753069),(535,9408974517204422500559),(545,30225580658762184805892100),(548,14363033628),(551,62126769430560),(553,572014334193319983),(566,131948576833616),(573,1787965339506835479),(581,2039860),(591,1837537925454839866),(599,8523595835),(604,53330676531248),(605,4685968424769251753998),(607,69825900986415),(608,140204713124056),(611,32038895677776175495872534),(617,2435145868011806728196),(626,1751936540138848260),(628,1769950938648330244),(631,1751958533056086060),(632,1823994134176776196),(633,1842008532686258180),(635,2435051291319650533380),(637,69827176546369),(640,3318029),(642,3318043),(644,3318049),(646,3219749),(647,3252517),(649,3350821),(652,3252519),(653,3285287),(655,3350823),(656,1769972931565568044),(658,1783483730447679532),(660,1819512527466643500),(661,1842030525603495980),(671,38085074315869460290191404),(673,2679109),(675,3318085),(677,224307217989731),(679,3252551),(680,508966138500735024),(683,14942340130748496445506),(684,14610298737421724516418),(685,14942268070955837972498),(686,14647120165776485146642),(687,990388907281769675807300927506),(688,127008492937429),(690,3318097),(692,32038969482773466383122454),(693,15052948535398095282194),(694,30830043577577798159638532),(696,3187055),(698,32038895677780574146494492),(699,3318109),(703,3318111),(705,141303419248704),(706,3219821),(711,3285357),(725,138542827675701),(737,17181909207),(738,16979525732),(742,67),(743,981902929958592674),(749,8523287566048020906046),(754,292763116058705949),(755,1139543211977056432),(758,4026966036),(764,1080990369707925609),(769,572019281996062790),(771,18279035134983241956655650267629731884),(815,140202833797313),(820,53332018757661),(822,47830500802579),(823,218257487486980),(825,69825498669118),(829,123314603042287727034376258),(831,69826371133531),(846,5838979091),(867,4685981960860726591535),(874,1819512527936544812),(876,139646433140757),(878,88255274419400942188396548),(886,69825297276990),(888,5704745013),(891,46732801212438),(892,8275537589216073184804686313168962),(893,5838733332),(897,4161183766),(898,262472608211103522349371146244),(899,123709488226454),(901,4362510365),(902,141303955062848),(903,138549270413376),(905,141304358969408),(906,262472306053458114634320543810),(908,4464621033075656753200),(909,4169459613798752854093),(910,15503909030),(911,127008090284182),(914,14905446628856040955950),(916,69827176415297),(918,3557064724),(922,139104864895060),(923,16979525716),(926,262470492037476332793191841836),(928,572019281996005438),(929,131948576833584),(935,32946918338680239438708780),(936,279807395833728110513388732462),(937,4026966052),(939,69823350833184),(941,4161183782),(942,69823350874150),(944,140754603065559),(946,62128917299217),(949,62128917282833),(950,414377898519330836),(952,5704687652),(954,46732801359908),(955,1157564208629399648),(958,32038895677780574146437148),(959,436900846605959197),(960,53332622934045),(962,32038895686789422668619804),(966,3557081110),(974,1153054011731583152),(975,126450682732565),(979,8855464099249048592480),(980,495453140528439334),(983,2150098845719558045365482201071620),(989,8523726907),(990,1148541614534877334),(992,127008694296791),(993,507923),(994,1153045214095073300),(995,53332421550148),(998,2150190453584585937947240675246101),(999,140204712845505),(1000,454892702778163205),(1001,544994935452770340),(1003,8523227183),(1005,136348636741648),(1007,53881573187643),(1010,122060220833942),(1012,18777455061154226417482989511427604516),(1015,1004420927289540672),(1017,123314344747336099095494722),(1018,3837386691975785865248),(1019,138553432137854),(1021,3136252770842604445716),(1022,8523702366),(1026,15973802199),(1030,4501496501875354517541),(1032,127008023158934),(1034,572024229395554366),(1038,127008492937366),(1040,131400163344478),(1043,9371981942711529709673),(1044,122408425186410819356295234),(1045,119688342092277903713206338),(1046,7423673909982550660257605573017646),(1052,549493036985049138),(1054,98531513050719486512644174),(1055,56629211316271),(1057,2150190453584585924434242635448324),(1059,35738154803217),(1067,222855202075917003446466691076),(1070,52232909922324),(1071,5704802357),(1072,29139205857302),(1073,53329870954518),(1074,53330676203540),(1076,508963937866588197),(1077,9445881516150320775343),(1078,9445818456959444811991),(1080,1139534415614607388),(1083,14227628085),(1087,35737684910100),(1091,69823350931504),(1092,130857387614374),(1093,69823350849558),(1094,69823350874134),(1095,1153061708514320560),(1096,436884902144081949),(1099,53332152852509),(1103,30830043577577798159613956),(1108,53330676531260),(1109,4169459613797410512944),(1110,35736074240020),(1114,4094124070),(1115,5838635016),(1120,53332421533776),(1121,508963937866604583),(1122,126450683093025),(1123,14757823148216879308818),(1126,69826370846742),(1129,279806487847978706796485459974),(1130,117662039179350),(1131,262463237744553761983627837444),(1133,14905478176593689182237),(1134,1319590975911280644),(1135,572017631654699070),(1137,1153060609002946765),(1138,508960089374457885),(1140,14227513365),(1141,116552259510322),(1142,1842008535035191302),(1144,46732801130504),(1145,262463238002875734110222065670),(1146,4169459615997977272337),(1147,38387859393796452441759781),(1148,35735470219272),(1162,9445872500154771898583),(1166,572019281593229374),(1171,21441953300487),(1173,69826370871318),(1176,50583239294995)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2720664,get4 s2720664 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2720664 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x1fcc16180150239 0x13cc3b587650a16 0xd4056818d02ea 0x173406580c501ea) (w 0x1bc43b88157013e 0x194403485ca802b 0x31203ac5cd00ea 0x72a0bcc5cd08f6)) (q (w 0x16ac2f6407580ea 0x72e024835c837f 0xd7401cc0390025 0x72c1c984cd10da) (w 0x12432c41cb80ea 0x21b401c86588433 0xe4c0e58219099a 0xdcc323407580ea))) (q (q (w 0x2440a880868397 0x174407b85e51122 0x72c2f687530046 0x1a0c323865d0d12) (w 0x1a42043c0750d0e 0x191c04383370102 0x21c403d408180ea 0x191c04081e90d22)) (q (w 0x1a4203dc08700ea 0x1ec17c81ed0072 0xe603a8087066e 0x1d603b822b03a5) (w 0xe417a803906c5 0x1de42384f68073 0xe403dc0e90c8d 0x1782040c3ef0073)))) (q (q (q (w 0x1a42ec408780d2 0x21a074c6c50123 0x17341f780f78dae 0x5441f786b282a3) (w 0x174a0e5c03902a3 0x74e330869b00d2 0x2ac3de41e9815e 0x2042f080990386)) (q (w 0x10720e1c1cb066e 0xe601c81c307de 0x3de2e680f70d65 0xe601c80810d21) (w 0x15a2040c3ef0d21 0x2e44698141040a 0x5060788405016a 0x11f408e804111b9))) (q (q (w 0xc5c1898931004a 0x1cb40ab848d02fa 0x3420281a90bda 0x27c1e985cd0072) (w 0x1aca0e1c5cd01d2 0x11b20e1c1c3091a 0x5407a818d05c2 0x1f3c2f04015813e)) (q (w 0xe4006801501e6 0x173407485f90b9a 0x3601c81c30366 0x3600682f303d2) (w 0x1241c9833701c1 0x3426880af02be 0x197c006c1510072 0x38c00640158072))))) (q (q (q (q (w 0x1a42006c039002a 0x218c09c40158496 0x1a443e78681016a 0x34024c0390d06) (w 0xe4006821d002a 0x384006808081c3 0x20607988e4801b 0x2a070c0af00b1)) (q (w 0x85c17f836b0852 0x340d184cf111e 0x87407080090072 0x38600684570072) (w 0xe410e80150092 0x133c117404981c2 0x3a61d0800a81c3 0x7f4225886b0f3a))) (q (q (w 0xefc267888f0756 0x3402481a301c2 0x32a006c0090072 0x1cb409180fd003a) (w 0x123404f85cd0d66 0x43a01cc3e307a6 0x1492024c05100be 0x81410f81790e86)) (q (w 0x4fc09281850eb6 0x55c08980490276 0x27c15d86f10e5a 0x101c36786d481c3) (w 0x49427881230eb6 0x4ec05680b1003e 0x55c08980c50196 0x1bc439680fd0092)))) (q (q (q (w 0xe404f80e10f4e 0x196201cc3e30b9a 0x17405d4049891a 0x176133813b0662) (w 0x22d4337853703dd 0x1f4402e81250f1a 0x44c3f780490c9a 0x1bc4396806902ae)) (q (w 0x194432184a30352 0x3401c864b013e 0x1492024c0750073 0x12417a405d82f2) (w 0x4bc1b140398072 0x4bc17a8039001a 0x1d8201cc00d0072 0x2ac40e40498986))) (q (q (w 0x128c024878d0fee 0xe42228889024a 0x9940744049801a 0x130c25b88e307fa) (w 0xe40068445083a 0xc1c26340398092 0x1a437887750fee 0x128c3e781a90dae)) (q (w 0xe413385cd043a 0x12601c81b3001a 0x198434d80690891 0x12602480af0d2a) (w 0xe4024812f01c5 0x3dc024c3ef001a 0x1d4097800c80eb 0x1d4024841c80eb)))))) (q (q (q (q (q (w 0x1a443e7807b0093 0xafc34840758092 0x12400680750d02 0x36024869107de) (w 0x120a024c55105c5 0x108203ac1b1060a 0x2ee231807b85b6 0x123c070c8630bc1)) (q (w 0x1f940558239001a 0x340fc800d0032 0x3a60bf83bc81c7 0x38a087c66f0f19) (w 0x1df42f640e3874e 0x103427d412f8e5a 0x22425841398822 0x60c2ba413b841a))) (q (q (w 0x6ec3c281bc827f 0x177c1ac873682a3 0x1b940bfc48502bf 0x60c244817c8307) (w 0x121416b417f82fe 0x63c005417f82fe 0x60e26b82f7122a 0x1cd20c6c70b0bbd)) (q (w 0x5fc2ef887f0146 0xb5a051c17f0dca 0x62c232417d82fa 0x1214244817c82ff) (w 0x5f40af86b082fb 0x62e3e786e682bf 0x57e0be815f0dc9 0x5f632b80a50dc9)))) (q (q (q (w 0x57c069815f0146 0x5bc46184ba8147 0x8dc2e2415f841a 0x1b4c051818b0e6e) (w 0x1b9435885df0cea 0x62e192860682df 0x5bc2ef870b0cad 0x24108416f82fa)) (q (w 0x67e004819e831f 0x173a0d8c00903e9 0x2401441b38012 0x26004814e8053) (w 0x7420a7c18d02dd 0x135c48a85e70366 0xa4158416f866e 0x1f0c15d88428053))) (q (q (w 0xdb4005418d8352 0x1a4411b85e08017 0x1b5c24384890d82 0x1acc24285cd0dd2) (w 0x28c0a780d3090a 0x28c38985c28147 0x13040df41b3829e 0x13042f080970676)) (q (w 0x53c05181b30676 0x177c44b86b08147 0x1a8432b86e5014a 0x1a8405a821b0146) (w 0x3ec029414f8146 0x8d409e81b080a7 0x7ec0c7413d8462 0xc209ec13d033e))))) (q (q (q (q (w 0x63e44b814f0146 0x53c05784890ba1 0x63e0c780a30ba6 0x192c16b870d0279) (w 0xe0c07680ef0b6a 0x28c1c18694827b 0x1a542ea813d0392 0x28e0a780a3031e)) (q (w 0x28e05180d3029d 0x1b0a09ec269076d 0x42445a414f8926 0x13a40f785170286) (w 0x131c0ba80ad0a6a 0x43a0bac1570b9a 0x43e2e68525020e 0xa3436384190e29))) (q (q (w 0x65409d87d70696 0x6a40ba81e5021e 0x57a0c7c1570b9a 0x13a0afc1a90112) (w 0x6ec34086930046 0x13e0d486f10ea6 0x4e43ab87d7028d 0x67e07e82070eba)) (q (w 0x140a0d0c1a10375 0xdec38180d10cde 0x1274257820b03b6 0x25c3a980230b9a) (w 0x3460d481bb011a 0x234421815911ed 0x6a43a981bb0046 0x56a011c5cd0146)))) (q (q (q (w 0x2304096415982a6 0x47428583d10906 0x25c3fd814c825b 0x56e13d86ca829b) (w 0x1b5c27d80a50ca1 0x6c6208840d0db6 0x6ce35180a50c91 0x1a6205ec09f0179)) (q (w 0x1a920dfc6cd01c6 0x38c351405980b2 0x38c32441c38dd2 0x38c35a41c98cb6) (w 0x215c3ef41cb8d2a 0x60a0e8c7c30ce6 0x1f320c1c33306de 0x1ebc0d041db8352))) (q (q (w 0x114c103888b0266 0x7a6046809b0352 0x7b60d4883f03e5 0x7ce34d80e30db5) (w 0x2f605180e30179 0x70a0fac49b070d 0x1cb20fdc0a3017a 0x221a0abc5ed02ae)) (q (w 0x17b2094c1e70252 0x15d20cec753033a 0x6a40ce80170f02 0x1d940c984670cf6) (w 0x152c294825f1052 0x143c290852f0a56 0x15d40ce40178a4a 0x149428780170102))))))) (q (q (q (q (q (q (w 0xc5c2ad87de802f 0x145c28e83ad021a 0x42407a80250136 0x1f0c3ad8133113e) (w 0x12bc10580d106f6 0x30c060804483cf 0x5e0f3801683fb 0x12612f804908cd)) (q (w 0x120c25288ab02a9 0x1d6c024827f0ad6 0x940c98317020e 0x3bc06c80030002) (w 0x25c3968179023a 0x159c0d4819d0aea 0x1484297852b0a96 0xe00b85250a1e))) (q (q (w 0x120c1c38303118d 0x147428d810d0afe 0x1d6c09981090a2e 0x82c3dd82c30f86) (w 0xc24e81ab095e 0xb6c3a74003802e 0x57c24d838108c6 0x10e40b8813b0fae)) (q (w 0x1c52024c003002f 0x57c231828d0542 0x126c25884390fae 0x12406cc195041a) (w 0x17b2001c0030872 0x25c43180a1014e 0x4cc0ba40498352 0x1cb42f687d102a2)))) (q (q (q (w 0x52c3ad40a78352 0x1d4433d8466821b 0x230440684668297 0xf7423e834c82bf) (w 0x9340af84590762 0x1d940c9814b04fe 0x152421b84a9094a 0x52e290852f0a56)) (q (w 0x1c6c0aa88290df1 0xdc064814b00a6 0x19bc3a980cf0f1a 0x149408785750a0a) (w 0x434105852b0a52 0x29c04f809b011a 0x6ea029c1a90092 0xd520a5c1ab03ca))) (q (q (w 0x52c29585291052 0x55604b80f30102 0x1e32029c0530005 0x17b40c780b1124e) (w 0x6a404b80a10e5a 0x1ac1eb82aa82bf 0x156c16f84670906 0x1ae294873d0ea2)) (q (w 0xf7422c845b00e1 0xd34031824d08fa 0x12a4252806b04fe 0x14042958549086e) (w 0x1d4447a40638a52 0x1bc231406b8e7a 0x15c241406f88c2 0x15e035849b0956))))) (q (q (q (q (w 0x156c16281610905 0xf5402b828305b2 0x18c021806f0832 0xf401b80c901fe) (w 0x1d4c0ae80cf0f1a 0x15e428285090cde 0x14a4292810f0aea 0x234086820b0a56)) (q (w 0x57c053809f0136 0xd4065403d8352 0x18e04b886100af 0x6e202bc0570189) (w 0x11fc0da406b901a 0x1c60d9869480df 0xf2067c0150d05 0x20aa01ec00300a6))) (q (q (w 0x83409387d1066a 0x5fa029c1a90276 0x1c6c02940ff85c2 0xec0bb415f8872) (w 0xcc0bb403b807e 0x90401d80c9006e 0x5a4022403381d2 0x3041d788c308ca)) (q (w 0x153c12e80330186 0x15641ee859111da 0x77423b8557050e 0x24741be86730962) (w 0x25c04f84390e36 0x129c0fe813c8067 0x1bc0f7825d00d6 0x14ec476854f0aba)))) (q (q (q (w 0x155c143855903ba 0x19fc0468097013e 0x59c231846505aa 0x57c019816d02e6) (w 0xce21c81430e36 0xc01e843901b2 0x71c16183548007 0xde079814b0a56)) (q (w 0x47400081090eb5 0x6ac286851f037a 0xc2c0e385970b3e 0x10840c985508003) (w 0x145c28c85850a62 0x1d943ad81330212 0x6000827d0586 0xdc00081a902a1))) (q (q (w 0x14bc17081928003 0x97c290846108c6 0x119201bc0810296 0x64c01dc46300f6) (w 0x146407d85850a62 0x43408480f50a2e 0x2b40a888b50162 0x4bc39685ed098e)) (q (w 0x60d48001006e 0x14c40c984211059 0xb5416d85710b26 0x142c289850f05c2) (w 0x7640ce8753025a 0x234086820f0a7e 0x6a4000809f0136 0x178c17e800c8003)))))) (q (q (q (q (q (w 0x28c0008049006f 0x38c06686b48003 0x13da01ec1c300e2 0x2ea01fc0cb01ea) (w 0xea022c8c302ca 0x163c022875b02ce 0xfc07981ef0a72 0x3fc16780b1015a)) (q (w 0x50c0d480890bda 0xee051803d0002 0x2b40ba80f3007d 0x1f4407f82cf0162) (w 0x6a4044872d0bda 0x28c01e80010076 0x404b80368003 0x4fa000c0a30006))) (q (q (w 0x5542e540038862 0xca201bc0a30392 0xee1338337072a 0x192c01b8033002d) (w 0x193c32481c90076 0x1d72000c0a30002 0x37c00bc207028e 0x234103810c8067)) (q (w 0x172019c0330136 0x38c2e9403781be 0x28c38580458bc6 0x87c0a3875a80bb) (w 0xde06f85ed006e 0x1ae36180e30d2d 0xe618680390bc5 0x662019c03300b9)))) (q (q (q (w 0x1194146837d0972 0xf8421c810b0412 0x3f4227405d8312 0xa0c24f855e80df) (w 0x13cc002856305c6 0x6a43e883d50cde 0xc0c1b040058542 0x19bc18a83170ae6)) (q (w 0x1ac3e883db000a 0x118c23282a1091a 0x4cc3e1872d052e 0x1c2c10280890e06) (w 0x1bc0c481430352 0x112002c0a30386 0xcc02e8005012e 0xfa000c0a30002))) (q (q (w 0x18c015805305ba 0x176446280970092 0x1a1a002c4930d6e 0x1600280338122) (w 0x18c07a802b0885 0x14e39680f30092 0x14c05381e7025d 0xd6c03080dc80a7)) (q (w 0xfc281882b01aa 0x175a02ec0f302f2 0x1f0c02e81750232 0x4ec10681270936) (w 0x1234029814302e2 0x1760d4872d0bda 0x382030c48f11d2 0x1a8c34888110156))))) (q (q (q (q (w 0xcc2030c00500c2 0x99c055806b86ee 0x14c35184c70276 0x17403486f10ee2) (w 0x602029c09f0352 0x1db41de8093004e 0x2a41ac866900c6 0x18202ec09f01e6)) (q (w 0x1aa2002c00500a6 0x16d2029c64f01ca 0x5341238253026e 0x4ea030c26701de) (w 0x31429280ab00d6 0x123c067806102f2 0x18613380970296 0x1ae32680a50d4d))) (q (q (w 0x131c05881750096 0x33c3788771091a 0x14c0d48061091e 0x19642c1820280a7) (w 0x1403880530d66 0x178a002c001005e 0xf4247869300ba 0x1640e181c901c6)) (q (w 0x1600080a3000a 0x1aba029c1c10bb1 0x11a02ec69f0076 0x16fc2d985b509ae) (w 0x1cb40898007034a 0x89407680f90182 0x5c09d87d706ee 0x22340d0812503c2)))) (q (q (q (w 0x1740d482070eba 0x40e0805b0bb2 0x38c3714007800a 0x61c27b40178d3e) (w 0xdc02b802b040a 0x123c349809f0196 0x28c07180fd01ea 0x7fc04188a8806f)) (q (w 0x87401b86a5083e 0x1ca01bc0a3037e 0x7ec10a806700a2 0x70c3bb824901c6) (w 0x23c00840478146 0x1ddc02386a5001a 0x70c00b80370492 0x1410e8007037e))) (q (q (w 0x15b2000c0010146 0x1d43c688f1018e 0x158419886890156 0x6a413384ab06ee) (w 0x103c362869b03e6 0x42088145081a 0xeb404e40018146 0x1f1c18a831706ae)) (q (w 0x27c091802501ea 0xd641a1877e800b 0x176404f80f30102 0x115c2fc84930d0e) (w 0x193c05286a90146 0x4d4106822c800f 0x1440898525002f 0x32c062872d0cde)))))))) (q (q (q (q (q (q (q (w 0x231404b814b0142 0x1aa424986b70bb2 0xcc0d481a3014a 0x2943548007005e) (w 0x1b2c2e680010c9e 0x110a003c5cd00a6 0x1cb407a802b024e 0xae04b80f302aa)) (q (w 0x2ac3c681250e39 0x101c01540339022 0x142e8402b8146 0xcc01580a3080e) (w 0x68c00b40058b9a 0x191c0898051021e 0x1cb407a80cb0162 0x3cc0a5886300d2))) (q (q (w 0x12c2eb4017812e 0x1dc426380b102ea 0x6a400b85d10de2 0xbc2e6848f091a) (w 0x11e41d688208057 0x3d418a8317100a 0x131c0588175004a 0x5c04f86f10ee2)) (q (w 0xac0d480330d22 0x17340008005005e 0x7840684005800e 0x1932002c005033e) (w 0x2c40874017814a 0xc0a580db018a 0xc5c23c8171100a 0x1ac02583d9062a)))) (q (q (q (w 0x123404f86f10ee2 0x1c7a001c48f019e 0x58c02888f10156 0x643e080cf009a) (w 0xe00186b3066e 0xc7409283770bb5 0xc13382070eba 0x17340008007000a)) (q (w 0x31c07d84d28003 0x2ac37b88f10f1a 0x1584344833100ea 0x6a413383770d56) (w 0x103c36287fd0362 0x38c2e680010822 0x1a42f140018146 0xcc002c6930007))) (q (q (w 0x6fc07181f30b9a 0x1702003c0a30002 0x58c028805f11f2 0x2f43e081c9009a) (w 0x70c00386b5019a 0x28c0718001037e 0x12c24686968003 0x1dc426380b102ea)) (q (w 0x123c340804f00d2 0x1a8c34d85cd0352 0x174a003c4a30002 0x1a6c2e680070382) (w 0xde403840078002 0x32003c001000e 0x1c05186a5091e 0xbf2000c0010d46))))) (q (q (q (q (w 0x1e20e80e7012e 0x6000819b0636 0x23a2015c79f02ad 0x401581570066) (w 0x408f81568057 0x6015815b057e 0xac00080070d45 0x5640aa813e8003)) (q (w 0x114c21987bb0046 0x10d407f40078352 0x2b407a84f70a4a 0x52c0ab80cb02f2) (w 0x25c43180f300c6 0x8e05184050b9a 0x2c405680f511ad 0x218c079814b02ae))) (q (q (w 0x742015c5cd012e 0x6a42f6812f02a2 0x342019c02b0b9a 0x46401981db036e) (w 0xf3c02080bf022a 0x6a425f85cd0806 0xac2eb80338146 0xde0d4830d097e)) (q (w 0xf3c0f580490bc5 0xf8c01b8827029e 0x20f201bc5cd0146 0x100c08c824d0a86) (w 0x103c35c87d3012a 0x102c1428281081a 0x28c0718493006e 0xfa01bc001061a)))) (q (q (q (w 0x10404f82e1075e 0x1ff4344846d00ea 0x10140038411081e 0x6a4051887708ae) (w 0x12c3828310807f 0x12341f384830bae 0x127445a8133102a 0x55c0978151027e)) (q (w 0xac2e888e911d6 0xdc00081a9097e 0x100c0e287a88057 0x123407686b90dee) (w 0x68c0ff81df0466 0x194425686f109b2 0xac208840d0d12 0x4051803f005e))) (q (q (w 0x7cc002402b806e 0xdc43b80e30056 0xcc46a40058146 0x174a015c30d0d36) (w 0x1a6c01580590046 0x1a02011c0050002 0x16002802303a6 0x123c00681010241)) (q (w 0x1605180050636 0x4a411181e103d9 0x173409c8207111a 0x1c2c07a85e30047) (w 0x1405180e301fa 0x3d4011402b8002 0x16002800101fa 0x482011c1110d35)))))) (q (q (q (q (q (w 0xfe2478037801a 0x16051802b000a 0x36c01280931085 0x1bc40d48179029a) (w 0xae04f814b0a4a 0x1234274804b0d4d 0x21741c3816f0af6 0x73c257802f0012)) (q (w 0x2c405684330876 0xac263813f0efa 0x1bc43b88157097e 0x33c04f831b0352) (w 0x1b743ba4009891e 0x84a020c09f035a 0x13942a3822700fe 0x27c020850b0a22))) (q (q (w 0x11e0d886aa8083 0x52004c4a30012 0xabc03880af091e 0x2442f80ce802b) (w 0x722004c015091e 0xc6c004803d807a 0x1ca2004c0a3002a 0xaac143849b1072)) (q (w 0x6a421d83e705ce 0x11dc1f840498eba 0x4e427d812b0962 0x3e407a404b840e) (w 0x12c21981490092 0x943e8802102ba 0xfdc27885650aee 0x1f0c09980df0e4a)))) (q (q (q (w 0x7a439685ed08a6 0x4e40d482070252 0x2438580090636 0x15f2010c001000a) (w 0xaf441e83870a9e 0x12c423b849b07da 0x9621e8209095a 0xc5418183870dd9)) (q (w 0x14a4013843b0afe 0x4a43b8818d0096 0x27c0128139040e 0xc6c01080258576) (w 0x8600080050012 0x2424781c10ba1 0x2bc01240238046 0x1400480210046))) (q (q (w 0x21fc00440218002 0x1a0a011c001000a 0x25c0114025848a 0x8c00c85d08047) (w 0x8400283e3004a 0x102011c0010146 0x314065801f006a 0x4c1e6401f813e)) (q (w 0x177426b82f90f8a 0x7c07685d5066e 0x8c04f81390382 0x101420180050012) (w 0x69c00080a30042 0x405180210806 0x198400c865c803f 0x8611e885f0cca))))) (q (q (q (q (w 0x1a4a00fc005003e 0xfc07186b50032 0x70401c40238146 0x28c05781f30042) (w 0x7c004821d0046 0x1a002c001000a 0x1b02003c02f0592 0x436b84930066)) (q (w 0x2600286910636 0x2200fc1c10bc1 0x1a004c00506ba 0x28c36b867907c6) (w 0x178404b8078800f 0x1b5c33c800708ae 0x1400486a30486 0x1b5c33c801f0002))) (q (q (w 0x19e436b8087000a 0x19b427b4007800a 0x2e406b80ef003a 0x1cb42f686fb116e) (w 0x643518679012e 0x28c1f1800f0d66 0x1c00086910bc2 0x12fc0154009800a)) (q (w 0x19e404f81a902ae 0x10cc017400f8dae 0x55c25f813f01ca 0x27c36b81a90de2) (w 0x3c32c830d083a 0x1b5c33c801f0d66 0x1400080070012 0x28c44b81c28003)))) (q (q (q (w 0x1e00280010bc2 0x1964268870f0021 0x7c35980a3001a 0x1ba436b8679000e) (w 0x1a4a000c0050002 0x4143244005801a 0xec32440078d2a 0xd9c00540098c9e)) (q (w 0x2e249816b085e 0x3e3a0831f03ad 0xbf2008c01303ed 0x7636b86790282) (w 0x81c49580ab0475 0x4245401f8866 0x8e03480448043 0xc9a001c6db0005))) (q (q (w 0x2bc01840258002 0xae000811a804f 0x7e2018c00107dd 0x41a440338002) (w 0x6000802c806b 0x16da00fc405003d 0x2ac0c887070022 0x26407880c5044a)) (q (w 0x7c36585d90d0e 0x212008c337040e 0x6140fb810300ca 0xce43ab87db0b7a) (w 0x1b94052865701d6 0xb616b86e4803f 0x1a3a013c02702f5 0x72c3584005800a))))))) (q (q (q (q (q (w 0x1540fb85c08073 0x32c38384f10026 0x2ac05680b111b6 0x1b6402288ad01e2) (w 0x4e0f9803d0386 0x32a013c037004d 0x14b4479819700aa 0x149427780b10cde)) (q (w 0x4e40a981e30ad2 0x81c3ab82230fae 0xd401880f6806f 0x9415c86c0806b) (w 0xbe4014886c807b 0x940c184d7066e 0xde07880368053 0x178201fc3950051))) (q (q (w 0x173401b83950052 0xa432c4041806a 0xd4020839501ca 0xea400c80ce8053) (w 0x198401b84488083 0x192401486a3091e 0x87400340458052 0xa401a83a9008a)) (q (w 0x19c401b85dc800f 0x56a003c007005e 0x73409883eb0442 0xc6c05a8207119a) (w 0x540004029800e 0xa4000c31b0752 0x42003c007006a 0xd400380190076)))) (q (q (q (w 0x1c00f80348023 0x1a8a008c0210022 0x62a008c0110062 0x5c3604015856e) (w 0xaf40fa4017804a 0xd41d48741095a 0x1b200cc0070866 0x14bc0c9804103e2)) (q (w 0x5438c401f8a42 0x180c21981b3003e 0xfa420083cf064a 0xd40088017000e) (w 0x14a42bf8019038a 0xfa41e783250f76 0x180c25183a9008e 0x4400b84010f52))) (q (q (w 0x17340038433006a 0xd40088008802b 0x13bc285802a8013 0x29401d86ca802f) (w 0x4400a81b30012 0xd4008817d006a 0x3a004c03501a6 0x101c004892b040e)) (q (w 0xd400080070866 0x3e004831b007a 0x24003843711bd 0x227c3a881168023) (w 0x10e423f81af020e 0x24ac44581cd0086 0x8f405a81310646 0x4434e800f0222))))) (q (q (q (q (w 0xc6c01e8007080e 0xd400082070012 0x123c01640018012 0x1e00080350752) (w 0x4004831b02f5 0xe140164007800e 0x1c00080350752 0x1e1cd800a8003)) (q (w 0x1afc36180e30079 0x70a004c001004a 0x2ca005c0010062 0x178404588f300ee) (w 0x2d407e801b10ca 0xa740ea400f8402 0x1d4400b809510d2 0x6c100800f0fd2))) (q (q (w 0x8a43fa807d0192 0xc341e780fd05f6 0x100c12d8111091e 0x1c370400f816a) (w 0x1ba4007801d047e 0x17340058001091e 0x8c01c40078012 0x436d85cd0013)) (q (w 0xfc00986e28017 0x9c2e6800b0752 0x343748005015e 0x1b92003c001000e) (w 0x1e003800b8062 0x1a9436d803b0011 0x1400386cd0002 0x1e2e680010066)))) (q (q (w 0x2bc002800104d9 0x32003c001000e 0x8400580070066 0x40198004800f) (w 0x433e8002800b 0x3343744003800a 0x1c32d80030d6a 0x1f3c37240018002)) (q (w 0x14186800d0cae 0x1a82001c001000e 0x343588003016e 0x5f40008005061a) (w 0x4002830d001a 0x21000e 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1.H3 := by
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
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
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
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
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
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
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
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
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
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
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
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
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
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
  intro h12 h20 h27 h28 h44 h58 h59 h62 h64 h76 h78 h79 h91 h92 h100 h116 h122 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u213 := (R u214 Z3337 214)
  have u131 := (R Z3340 u205 205)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2720664 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u27 Z1554 27),Z2648,Z4012⟩,⟨(R Z429 u137 137),(R u37 Z1876 37),(R u57 Z2928 57),Z4114⟩,⟨(R u79 Z811 79),(R u57 Z2067 57),Z3378,(R u79 Z811 79)⟩,⟨(R u85 Z1169 85),Z2390,Z3756,(R u85 Z1169 85)⟩⟩,⟨⟨(R u1 Z41 1),(R (R (R Z1628 u28 28) u64 64) u160 160),(R Z2778 u62 62),(R Z4031 u20 20)⟩,⟨Z476,(R u37 Z1908 37),(R Z3208 u125 125),Z4130⟩,⟨Z923,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3517,Z923⟩,⟨Z1225,(R u79 Z2424 79),Z3854,Z1225⟩⟩,⟨⟨(R u1 Z103 1),(R u37 (R u1 Z1678 1) 37),Z2829,Z4049⟩,⟨(R u12 Z566 12),(R u37 Z1971 37),Z3291,(R Z4146 u62 62)⟩,⟨(R u21 Z1044 21),(R u100 Z2266 100),Z3613,(R u21 Z1044 21)⟩,⟨(R (R Z1335 u89 89) u92 92),Z2470,Z3917,(R (R Z1335 u89 89) u92 92)⟩⟩,⟨⟨Z262,(R Z1788 u36 36),(R (R Z2880 u64 64) u184 184),Z4083⟩,⟨(R u79 Z756 79),Z2031,Z3310,(R Z4163 u62 62)⟩,⟨(R u85 Z1107 85),(R Z2353 u62 62),Z3689,(R u85 Z1107 85)⟩,⟨Z1501,(R (R Z2565 u58 58) u178 178),(R (R Z3959 u62 62) u78 78),Z1501⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1562,Z2700,(R Z4017 u20 20)⟩,⟨Z459,(R u101 Z1889 101),(R u122 (R u121 Z2975 121) 122),Z4118⟩,⟨(R u21 (R u1 Z842 1) 21),(R u57 Z2080 57),Z3473,(R u21 (R u1 Z842 1) 21)⟩,⟨Z1191,(R Z2406 u15 15),Z3774,Z1191⟩⟩,⟨⟨(R u65 Z63 65),Z1634,Z2795,Z4036⟩,⟨(R (R Z507 u76 76) u78 78),(R u37 Z1913 37),Z3231,Z4134⟩,⟨(R u27 Z954 27),(R (R Z2217 u105 105) u123 123),Z3524,(R u27 Z954 27)⟩,⟨(R u57 (R u27 Z1239 27) 57),Z2435,Z3872,(R u57 (R u27 Z1239 27) 57)⟩⟩,⟨⟨(R u65 Z117 65),Z1729,Z2840,Z4069⟩,⟨(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),(R u101 Z1986 101),Z3296,Z4150⟩,⟨(R u85 Z1060 85),(R u37 Z2287 37),Z3641,(R u85 Z1060 85)⟩,⟨(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),Z2485,(R Z3944 u78 78),(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155)⟩⟩,⟨⟨Z353,(R u100 Z1800 100),Z2893,Z4088⟩,⟨(R u79 Z774 79),(R u100 Z2042 100),Z3319,(R Z4167 u62 62)⟩,⟨(R u21 Z1132 21),Z2358,Z3697,(R u21 Z1132 21)⟩,⟨Z1512,Z2610,Z3984,Z1512⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u79 Z1582 79),(R u37 (R u21 Z2720 21) 37),(R Z4023 u20 20)⟩,⟨Z465,(R u101 Z1895 101),(R u122 (R u121 Z2979 121) 122),(R Z4122 u62 62)⟩,⟨(R u85 (R u65 Z868 65) 85),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3495,(R u85 (R u65 Z868 65) 85)⟩,⟨Z1202,Z2413,Z3816,Z1202⟩⟩,⟨⟨(R u65 Z71 65),(R Z1655 u92 92),Z2806,Z4041⟩,⟨(R u27 (R u12 Z520 12) 27),(R u101 Z1936 101),(R (R (R Z3236 u59 59) u64 64) u191 191),Z4138⟩,⟨(R Z983 u91 91),(R (R Z2222 u105 105) u123 123),Z3547,(R Z983 u91 91)⟩,⟨(R u57 (R u27 Z1251 27) 57),Z2450,Z3907,(R u57 (R u27 Z1251 27) 57)⟩⟩,⟨⟨Z141,(R u100 Z1749 100),Z2855,Z4073⟩,⟨(R (R Z640 u5 5) u15 15),Z2009,Z3300,Z4155⟩,⟨(R u21 Z1077 21),Z2329,Z3649,(R u21 Z1077 21)⟩,⟨(R u21 Z1449 21),Z2511,(R Z3950 u78 78),(R u21 Z1449 21)⟩⟩,⟨⟨(R Z376 u136 136),(R (R u100 Z1865 100) u116 116),Z2909,Z4095⟩,⟨(R u12 Z789 12),(R u100 Z2048 100),Z3325,(R u12 Z789 12)⟩,⟨(R u21 Z1142 21),Z2369,Z3706,(R u21 Z1142 21)⟩,⟨(R Z1525 u62 62),(R (R Z2618 u59 59) u179 179),Z3996,(R Z1525 u62 62)⟩⟩⟩,⟨⟨⟨Z35,(R u79 Z1595 79),Z2765,(R Z4027 u20 20)⟩,⟨(R u12 Z472 12),(R u101 (R Z1904 u69 69) 101),(R (R (R Z3103 u92 92) u116 116) u123 123),Z4126⟩,⟨Z903,(R Z2165 u105 105),Z3501,Z903⟩,⟨Z1213,(R u79 Z2417 79),Z3821,Z1213⟩⟩,⟨⟨(R u1 Z92 1),Z1659,Z2815,Z4045⟩,⟨(R u27 Z532 27),(R u37 Z1960 37),(R (R Z3259 u123 123) u125 125),Z4142⟩,⟨(R Z1038 u116 116),Z2255,Z3602,(R Z1038 u116 116)⟩,⟨(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R Z2459 u64 64) u176 176),Z3913,(R (R (R Z1310 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R u100 Z177 100),Z1765,Z2862,(R Z4077 u62 62)⟩,⟨Z684,Z2021,Z3305,(R Z4159 u62 62)⟩,⟨(R u21 Z1083 21),Z2342,Z3665,(R u21 Z1083 21)⟩,⟨(R u21 Z1462 21),Z2557,(R Z3954 u78 78),(R u21 Z1462 21)⟩⟩,⟨⟨(R u1 Z408 1),(R (R u100 Z1869 100) u116 116),(R u57 Z2924 57),(R Z4099 u62 62)⟩,⟨(R u12 Z794 12),(R u100 Z2054 100),Z3352,(R u12 Z794 12)⟩,⟨(R u85 Z1156 85),Z2383,Z3749,(R u85 Z1156 85)⟩,⟨Z1539,(R (R Z2643 u113 113) u116 116),Z4004,Z1539⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),Z1557,Z2649,(R Z4013 u62 62)⟩,⟨(R u65 Z434 65),(R u37 Z1879 37),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4115⟩,⟨(R u79 Z812 79),(R u57 Z2070 57),Z3445,(R u79 Z812 79)⟩,⟨(R u85 Z1170 85),Z2394,Z3757,(R u85 Z1170 85)⟩⟩,⟨⟨(R u1 Z43 1),(R (R (R Z1629 u28 28) u64 64) u160 160),Z2790,(R (R Z4032 u20 20) u62 62)⟩,⟨Z478,(R u37 Z1910 37),Z3211,(R Z4131 u62 62)⟩,⟨Z934,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3519,Z934⟩,⟨Z1226,Z2425,Z3866,Z1226⟩⟩,⟨⟨(R u1 Z104 1),(R u101 (R u65 Z1692 65) 101),Z2832,Z4065⟩,⟨(R u12 Z576 12),(R u37 Z1972 37),Z3292,Z4147⟩,⟨(R u21 Z1050 21),(R u37 Z2278 37),Z3632,(R u21 Z1050 21)⟩,⟨(R u27 Z1352 27),Z2482,(R Z3941 u78 78),(R u27 Z1352 27)⟩⟩,⟨⟨(R Z272 u5 5),(R u100 Z1796 100),(R (R Z2881 u64 64) u184 184),Z4084⟩,⟨(R u79 Z762 79),(R Z2033 u36 36),Z3312,Z4164⟩,⟨(R u85 Z1111 85),(R Z2354 u62 62),Z3691,(R u85 Z1111 85)⟩,⟨Z1503,Z2594,(R Z3960 u78 78),Z1503⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u27 Z1566 27),(R u37 (R u21 Z2710 21) 37),(R Z4019 u20 20)⟩,⟨(R u12 Z460 12),(R u101 Z1890 101),(R u122 (R u121 Z2976 121) 122),Z4119⟩,⟨(R u21 (R u1 Z847 1) 21),Z2086,Z3488,(R u21 (R u1 Z847 1) 21)⟩,⟨Z1192,Z2409,Z3810,Z1192⟩⟩,⟨⟨(R u65 Z64 65),Z1641,Z2799,Z4037⟩,⟨Z512,(R Z1931 u166 166),(R (R (R Z3232 u59 59) u64 64) u191 191),Z4135⟩,⟨(R u27 Z956 27),(R Z2218 u105 105),Z3525,(R u27 Z956 27)⟩,⟨(R u57 Z1242 57),Z2437,Z3899,(R u57 Z1242 57)⟩⟩,⟨⟨(R u65 Z118 65),Z1732,Z2841,Z4070⟩,⟨(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140),(R u101 Z1987 101),Z3297,(R Z4152 u62 62)⟩,⟨(R u85 Z1065 85),(R u37 Z2290 37),Z3642,(R u85 Z1065 85)⟩,⟨(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),Z2486,(R Z3946 u78 78),(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155)⟩⟩,⟨⟨Z367,(R u100 Z1801 100),(R Z2906 u116 116),Z4090⟩,⟨(R u79 Z775 79),(R u100 Z2043 100),Z3321,(R u79 Z775 79)⟩,⟨(R u21 Z1133 21),Z2361,Z3701,(R u21 Z1133 21)⟩,⟨Z1514,Z2613,Z3988,Z1514⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u79 Z1587 79),(R u101 (R u85 Z2736 85) 101),(R Z4024 u20 20)⟩,⟨Z469,(R u101 Z1896 101),(R u122 (R u121 Z2980 121) 122),Z4123⟩,⟨Z883,(R (R (R Z2140 u44 44) u58 58) u170 170),Z3496,Z883⟩,⟨(R Z1203 u20 20),Z2414,Z3817,(R Z1203 u20 20)⟩⟩,⟨⟨(R u1 Z89 1),Z1656,Z2811,Z4042⟩,⟨(R u12 Z521 12),(R u101 Z1937 101),(R (R Z3237 u59 59) u191 191),(R Z4139 u62 62)⟩,⟨(R Z988 u91 91),Z2250,Z3550,(R Z988 u91 91)⟩,⟨Z1288,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3908,Z1288⟩⟩,⟨⟨(R u12 Z146 12),(R u100 Z1751 100),Z2856,Z4074⟩,⟨(R (R Z642 u5 5) u15 15),Z2011,Z3302,Z4156⟩,⟨(R u21 Z1078 21),Z2330,Z3651,(R u21 Z1078 21)⟩,⟨(R u21 Z1452 21),Z2541,(R Z3951 u78 78),(R u21 Z1452 21)⟩⟩,⟨⟨(R Z378 u136 136),(R u100 Z1866 100),(R Z2910 u116 116),Z4096⟩,⟨(R u12 Z790 12),(R u100 Z2049 100),Z3327,(R u12 Z790 12)⟩,⟨(R u21 Z1143 21),Z2372,Z3745,(R u21 Z1143 21)⟩,⟨Z1527,Z2639,Z3998,Z1527⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u79 Z1599 79),Z2766,(R Z4028 u20 20)⟩,⟨(R u12 Z473 12),Z1905,(R u57 Z3117 57),Z4127⟩,⟨(R Z904 u20 20),Z2170,Z3503,(R Z904 u20 20)⟩,⟨Z1215,(R u79 Z2418 79),Z3823,Z1215⟩⟩,⟨⟨(R u1 Z99 1),(R u37 (R u1 Z1666 1) 37),Z2823,Z4046⟩,⟨(R u79 Z551 79),(R u37 Z1961 37),(R (R Z3260 u123 123) u125 125),Z4143⟩,⟨(R (R Z1039 u92 92) u116 116),(R u100 Z2257 100),Z3603,(R (R Z1039 u92 92) u116 116)⟩,⟨(R (R (R Z1311 u28 28) u58 58) u154 154),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3914,(R (R (R Z1311 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R u100 Z180 100),Z1785,Z2863,Z4078⟩,⟨Z687,Z2025,Z3306,Z4160⟩,⟨(R u21 Z1085 21),Z2344,Z3666,(R u21 Z1085 21)⟩,⟨(R Z1470 u157 157),Z2560,(R Z3956 u78 78),(R Z1470 u157 157)⟩⟩,⟨⟨(R u1 Z414 1),(R (R u100 Z1870 100) u116 116),(R u57 Z2925 57),(R Z4100 u62 62)⟩,⟨(R u12 Z795 12),(R u100 Z2055 100),Z3353,(R u12 Z795 12)⟩,⟨(R u85 Z1157 85),Z2385,Z3752,(R u85 Z1157 85)⟩,⟨Z1541,(R (R (R Z2644 u113 113) u116 116) u123 123),Z4007,Z1541⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u27 Z1558 27),Z2652,(R Z4014 u62 62)⟩,⟨(R u65 Z437 65),(R u37 Z1880 37),(R u122 (R u121 Z2973 121) 122),Z4116⟩,⟨(R u79 Z813 79),(R u57 Z2074 57),Z3447,(R u79 Z813 79)⟩,⟨Z1182,Z2399,Z3765,Z1182⟩⟩,⟨⟨(R u1 Z44 1),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2793,(R Z4033 u20 20)⟩,⟨Z479,(R u37 Z1911 37),Z3226,Z4132⟩,⟨Z936,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3521,Z936⟩,⟨Z1227,(R u79 Z2426 79),Z3868,Z1227⟩⟩,⟨⟨(R Z113 u131 131),(R u101 (R u65 Z1698 65) 101),Z2837,Z4066⟩,⟨(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140),(R Z1983 u167 167),Z3293,Z4148⟩,⟨(R u21 Z1052 21),(R u37 Z2281 37),Z3635,(R u21 Z1052 21)⟩,⟨(R u27 Z1358 27),Z2483,(R Z3942 u78 78),(R u27 Z1358 27)⟩⟩,⟨⟨(R u79 Z335 79),(R u100 Z1797 100),(R (R Z2884 u64 64) u184 184),Z4085⟩,⟨(R u79 Z772 79),(R Z2034 u36 36),Z3317,(R Z4165 u62 62)⟩,⟨(R u21 Z1130 21),(R Z2355 u62 62),Z3694,(R u21 Z1130 21)⟩,⟨Z1506,Z2601,(R Z3982 u20 20),Z1506⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u27 Z1571 27),(R u37 (R u21 Z2716 21) 37),(R Z4020 u20 20)⟩,⟨(R u12 Z462 12),(R u101 Z1892 101),(R u122 (R u121 Z2977 121) 122),Z4120⟩,⟨(R u21 (R u1 Z849 1) 21),Z2117,Z3489,(R u21 (R u1 Z849 1) 21)⟩,⟨Z1196,Z2411,Z3811,Z1196⟩⟩,⟨⟨(R u65 Z65 65),Z1652,Z2802,Z4039⟩,⟨(R u27 (R u12 Z515 12) 27),(R u101 Z1932 101),(R (R (R Z3233 u59 59) u64 64) u191 191),Z4136⟩,⟨(R Z959 u20 20),(R (R Z2219 u105 105) u123 123),Z3545,(R Z959 u20 20)⟩,⟨(R u57 Z1245 57),Z2439,Z3901,(R u57 Z1245 57)⟩⟩,⟨⟨(R u65 Z126 65),(R Z1734 u36 36),Z2849,Z4071⟩,⟨Z618,(R u101 Z1996 101),Z3298,Z4153⟩,⟨(R u85 Z1068 85),(R Z2299 u173 173),Z3644,(R u85 Z1068 85)⟩,⟨(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),Z2487,(R Z3947 u78 78),(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155)⟩⟩,⟨⟨Z370,Z1808,(R Z2907 u116 116),Z4092⟩,⟨Z777,(R u100 Z2044 100),Z3322,Z777⟩,⟨(R u21 Z1140 21),Z2366,Z3703,(R u21 Z1140 21)⟩,⟨Z1517,(R (R Z2615 u59 59) u179 179),Z3991,Z1517⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1588,(R u101 (R u85 Z2742 85) 101),(R Z4025 u20 20)⟩,⟨(R u12 Z470 12),(R u101 Z1898 101),(R u122 (R u121 Z2981 121) 122),Z4124⟩,⟨Z901,(R (R (R Z2141 u44 44) u58 58) u170 170),Z3498,Z901⟩,⟨(R Z1204 u20 20),(R u79 Z2415 79),Z3818,(R Z1204 u20 20)⟩⟩,⟨⟨(R u1 Z90 1),(R Z1657 u92 92),Z2813,Z4043⟩,⟨(R u27 (R u12 Z522 12) 27),Z1958,Z3245,Z4140⟩,⟨(R Z1036 u92 92),(R u100 Z2251 100),Z3598,(R Z1036 u92 92)⟩,⟨Z1296,(R (R Z2457 u44 44) u176 176),Z3909,Z1296⟩⟩,⟨⟨(R u12 Z152 12),(R u100 Z1753 100),Z2858,Z4075⟩,⟨(R (R Z644 u5 5) u15 15),Z2019,Z3303,Z4157⟩,⟨(R u21 Z1080 21),Z2333,Z3661,(R u21 Z1080 21)⟩,⟨(R u21 Z1456 21),Z2548,(R Z3952 u78 78),(R u21 Z1456 21)⟩⟩,⟨⟨Z404,(R (R u100 Z1867 100) u116 116),(R Z2911 u116 116),Z4097⟩,⟨Z792,(R u100 Z2050 100),Z3328,Z792⟩,⟨(R u21 Z1144 21),(R Z2380 u78 78),Z3746,(R u21 Z1144 21)⟩,⟨Z1530,(R (R (R Z2641 u113 113) u116 116) u123 123),Z4000,Z1530⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1606,(R Z2775 u62 62),(R Z4029 u20 20)⟩,⟨(R u12 Z474 12),(R u37 Z1906 37),(R u57 Z3118 57),Z4128⟩,⟨(R Z906 u20 20),Z2181,Z3505,(R Z906 u20 20)⟩,⟨Z1221,Z2420,Z3824,Z1221⟩⟩,⟨⟨(R u1 Z100 1),(R u37 (R u1 Z1672 1) 37),Z2824,Z4047⟩,⟨(R u79 Z556 79),(R u37 Z1969 37),(R Z3261 u125 125),Z4144⟩,⟨(R (R Z1040 u92 92) u116 116),(R u100 Z2260 100),Z3608,(R (R Z1040 u92 92) u116 116)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3915,(R (R (R Z1312 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R u100 Z183 100),(R Z1786 u36 36),Z2869,Z4081⟩,⟨(R Z693 u142 142),Z2026,Z3308,Z4161⟩,⟨(R u85 Z1104 85),Z2347,Z3668,(R u85 Z1104 85)⟩,⟨(R u85 Z1475 85),(R (R Z2562 u58 58) u178 178),(R Z3957 u78 78),(R u85 Z1475 85)⟩⟩,⟨⟨(R u1 Z415 1),(R u37 Z1873 37),(R u57 Z2926 57),Z4101⟩,⟨(R u12 Z796 12),(R u100 Z2056 100),Z3359,(R u12 Z796 12)⟩,⟨(R u85 Z1159 85),Z2387,Z3753,(R u85 Z1159 85)⟩,⟨(R Z1550 u78 78),(R (R Z2645 u116 116) u123 123),Z4008,(R Z1550 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u27 Z1560 27),Z2658,Z4016⟩,⟨(R u65 Z443 65),(R u37 (R Z1888 u5 5) 37),(R u122 (R u121 Z2974 121) 122),Z4117⟩,⟨(R u21 (R u1 Z836 1) 21),(R u57 Z2076 57),Z3449,(R u21 (R u1 Z836 1) 21)⟩,⟨Z1190,(R Z2404 u15 15),Z3767,Z1190⟩⟩,⟨⟨(R u1 Z45 1),(R (R (R Z1632 u28 28) u64 64) u160 160),Z2794,Z4035⟩,⟨(R (R Z506 u76 76) u78 78),(R u37 Z1912 37),Z3227,Z4133⟩,⟨(R u27 Z953 27),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3522,(R u27 Z953 27)⟩,⟨Z1228,(R u79 Z2427 79),Z3870,Z1228⟩⟩,⟨⟨(R u65 Z116 65),Z1712,Z2838,Z4068⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),(R u101 Z1985 101),Z3294,Z4149⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u37 Z2284 37),Z3639,(R u21 (R Z1059 u5 5) 21)⟩,⟨(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),Z2484,(R (R Z3943 u20 20) u78 78),(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155)⟩⟩,⟨⟨(R Z349 u69 69),(R u100 Z1799 100),(R (R Z2885 u64 64) u184 184),Z4086⟩,⟨(R u79 Z773 79),(R Z2036 u36 36),Z3318,Z4166⟩,⟨(R u21 Z1131 21),Z2356,Z3696,(R u21 Z1131 21)⟩,⟨Z1511,Z2607,Z3983,Z1511⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z1577 u15 15),(R u37 (R u21 Z2719 21) 37),(R Z4021 u20 20)⟩,⟨(R u12 Z463 12),(R u101 Z1894 101),(R u122 (R u121 Z2978 121) 122),Z4121⟩,⟨(R u85 (R u65 Z862 65) 85),Z2135,Z3491,(R u85 (R u65 Z862 65) 85)⟩,⟨Z1197,(R u79 Z2412 79),Z3814,Z1197⟩⟩,⟨⟨(R u65 Z69 65),(R Z1654 u92 92),Z2804,Z4040⟩,⟨(R u12 Z516 12),(R u101 Z1934 101),(R (R (R Z3234 u59 59) u64 64) u191 191),Z4137⟩,⟨Z972,(R (R Z2220 u105 105) u123 123),Z3546,Z972⟩,⟨(R u57 (R u27 Z1248 27) 57),Z2444,Z3905,(R u57 (R u27 Z1248 27) 57)⟩⟩,⟨⟨(R u65 Z128 65),(R Z1735 u36 36),Z2850,Z4072⟩,⟨(R (R Z639 u5 5) u15 15),(R u101 Z1998 101),Z3299,Z4154⟩,⟨(R u85 (R Z1075 u69 69) 85),(R (R Z2325 u105 105) u125 125),Z3645,(R u85 (R Z1075 u69 69) 85)⟩,⟨Z1447,(R u57 Z2490 57),(R Z3948 u78 78),Z1447⟩⟩,⟨⟨Z373,(R u100 Z1862 100),(R Z2908 u116 116),Z4093⟩,⟨(R u12 Z788 12),Z2045,Z3323,(R u12 Z788 12)⟩,⟨(R u21 Z1141 21),Z2367,Z3704,(R u21 Z1141 21)⟩,⟨(R Z1524 u62 62),(R (R Z2616 u59 59) u179 179),Z3992,(R Z1524 u62 62)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u79 Z1589 79),Z2753,(R Z4026 u20 20)⟩,⟨(R u12 Z471 12),(R u101 Z1901 101),(R u122 (R u121 Z2982 121) 122),Z4125⟩,⟨Z902,(R (R (R Z2143 u44 44) u58 58) u170 170),Z3500,Z902⟩,⟨(R Z1205 u20 20),Z2416,Z3820,(R Z1205 u20 20)⟩⟩,⟨⟨(R u1 Z91 1),(R Z1658 u92 92),Z2814,Z4044⟩,⟨(R u27 Z528 27),(R u37 Z1959 37),(R (R Z3258 u123 123) u125 125),Z4141⟩,⟨(R (R Z1037 u92 92) u116 116),(R u100 Z2254 100),Z3601,(R (R Z1037 u92 92) u116 116)⟩,⟨Z1305,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3911,Z1305⟩⟩,⟨⟨(R (R Z164 u20 20) u36 36),Z1763,Z2859,Z4076⟩,⟨Z674,Z2020,Z3304,(R Z4158 u62 62)⟩,⟨(R u21 Z1081 21),Z2340,Z3663,(R u21 Z1081 21)⟩,⟨(R u21 Z1461 21),Z2551,(R Z3953 u78 78),(R u21 Z1461 21)⟩⟩,⟨⟨Z406,(R (R u100 Z1868 100) u116 116),(R u57 Z2923 57),Z4098⟩,⟨Z793,Z2051,Z3351,Z793⟩,⟨(R Z1154 u151 151),Z2382,Z3747,(R Z1154 u151 151)⟩,⟨Z1537,(R (R (R Z2642 u113 113) u116 116) u123 123),Z4002,Z1537⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1609,(R Z2777 u62 62),(R Z4030 u20 20)⟩,⟨(R u12 Z475 12),(R u37 Z1907 37),(R Z3129 u62 62),Z4129⟩,⟨Z921,Z2188,Z3506,Z921⟩,⟨Z1222,(R u79 Z2421 79),Z3825,Z1222⟩⟩,⟨⟨(R u1 Z102 1),(R u37 (R u1 Z1677 1) 37),Z2826,(R Z4048 u62 62)⟩,⟨(R (R Z562 u76 76) u91 91),(R u37 Z1970 37),(R (R Z3263 u123 123) u125 125),Z4145⟩,⟨(R (R Z1041 u92 92) u116 116),(R u100 Z2263 100),Z3610,(R (R Z1041 u92 92) u116 116)⟩,⟨(R (R (R Z1314 u28 28) u58 58) u154 154),Z2465,(R Z3916 u62 62),(R (R (R Z1314 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R u100 Z186 100),(R Z1787 u36 36),Z2875,Z4082⟩,⟨(R u79 Z751 79),Z2027,Z3309,Z4162⟩,⟨(R u85 Z1106 85),(R Z2352 u62 62),Z3670,(R u85 Z1106 85)⟩,⟨Z1500,(R (R Z2563 u58 58) u178 178),(R Z3958 u78 78),Z1500⟩⟩,⟨⟨(R u1 Z421 1),(R u37 Z1875 37),(R u57 Z2927 57),Z4102⟩,⟨(R Z801 u15 15),Z2061,Z3375,(R Z801 u15 15)⟩,⟨(R u85 Z1168 85),Z2388,Z3755,(R u85 Z1168 85)⟩,⟨Z1553,(R (R Z2646 u113 113) u123 123),Z4010,Z1553⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
