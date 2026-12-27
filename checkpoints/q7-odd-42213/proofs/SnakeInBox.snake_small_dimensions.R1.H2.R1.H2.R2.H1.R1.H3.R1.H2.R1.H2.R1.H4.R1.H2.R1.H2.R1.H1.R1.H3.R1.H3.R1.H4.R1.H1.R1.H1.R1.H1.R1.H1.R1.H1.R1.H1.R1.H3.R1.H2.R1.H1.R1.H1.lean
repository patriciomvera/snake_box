import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s2713192 : Store4 := (node (node (node (node (node (lf 57349) (lf 14027432133) (lf 57349) (lf 57349)) (node (lf 29139809902597) (lf 9076843046387410583718) (lf 29139809902597) (lf 29139809902597)) (node (lf 8781505959783715618958) (lf 2089087) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 139100906021045) (lf 3195211) (lf 139100906021045) (lf 139100906021045))) (node (node (lf 11208302727) (lf 745555) (lf 11208302727) (lf 11208302727)) (node (lf 30239321546759) (lf 69826438291535) (lf 30239321546759) (lf 30239321546759)) (node (lf 3959873587) (lf 3252619) (lf 3959873587) (lf 3959873587)) (node (lf 69823350956087) (lf 3490145) (lf 69823350956087) (lf 69823350956087))) (node (node (lf 95118293082253) (lf 6241755165) (lf 95118293082253) (lf 95118293082253)) (node (lf 10920688686960707141640) (lf 2023603) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 846776247694688404) (lf 3490073) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 175926223028272) (lf 3187075) (lf 175926223028272) (lf 175926223028272))) (node (node (lf 99516339626131) (lf 1603336999258325028) (lf 99516339626131) (lf 99516339626131)) (node (lf 11879686309) (lf 8523833435) (lf 11879686309) (lf 11879686309)) (node (lf 12819341499) (lf 3326257) (lf 12819341499) (lf 12819341499)) (node (lf 843847) (lf 105565330604086) (lf 843847) (lf 843847)))) (node (node (node (lf 1204359) (lf 15906480269) (lf 1204359) (lf 1204359)) (node (lf 125905692598437) (lf 15638257833) (lf 125905692598437) (lf 125905692598437)) (node (lf 35737416572945) (lf 141304358887615) (lf 35737416572945) (lf 35737416572945)) (node (lf 139101174472885) (lf 3342667) (lf 139101174472885) (lf 139101174472885))) (node (node (lf 13355901063) (lf 14161584277) (lf 13355901063) (lf 13355901063)) (node (lf 10847144907794660253702) (lf 140203773452495) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 12148170899) (lf 3350935) (lf 12148170899) (lf 12148170899)) (node (lf 69823216672815) (lf 3506533) (lf 69823216672815) (lf 69823216672815))) (node (node (lf 7674638247921714299016) (lf 16980353229) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 1044931881915957412) (lf 1859763) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 1396149973036711974) (lf 3227943) (lf 1396149973036711974) (lf 1396149973036711974)) (node (lf 869299194305052832) (lf 3416479) (lf 869299194305052832) (lf 869299194305052832))) (node (node (lf 12147925125) (lf 1062977070778040484) (lf 12147925125) (lf 12147925125)) (node (lf 11611185293) (lf 17114816731) (lf 11611185293) (lf 11611185293)) (node (lf 35738222026781) (lf 3408183) (lf 35738222026781) (lf 35738222026781)) (node (lf 5436399685) (lf 1572928) (lf 5436399685) (lf 5436399685)))) (node (node (node (lf 13221568645) (lf 16040714439) (lf 13221568645) (lf 13221568645)) (node (lf 125906229502117) (lf 68726792429613) (lf 125906229502117) (lf 125906229502117)) (node (lf 106114751766697) (lf 9445881521099734106302) (lf 106114751766697) (lf 106114751766697)) (node (lf 139100905971885) (lf 3473751) (lf 139100905971885) (lf 139100905971885))) (node (node (lf 2751537159) (lf 22951903302) (lf 2751537159) (lf 2751537159)) (node (lf 100616656707719) (lf 1007699) (lf 100616656707719) (lf 100616656707719)) (node (lf 1482805) (lf 3547567) (lf 1482805) (lf 1482805)) (node (lf 140200686117047) (lf 3211631) (lf 140200686117047) (lf 140200686117047))) (node (node (lf 10134659219) (lf 23623073872) (lf 10134659219) (lf 10134659219)) (node (lf 163831125229612) (lf 2023655) (lf 163831125229612) (lf 163831125229612)) (node (lf 855784546461073558) (lf 3457321) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 6778626117) (lf 3506559) (lf 6778626117) (lf 6778626117))) (node (node (lf 18790645768) (lf 61029808136231) (lf 18790645768) (lf 18790645768)) (node (lf 4228259887) (lf 1711436586065690684) (lf 4228259887) (lf 4228259887)) (node (lf 68723839311925) (lf 3350935) (lf 68723839311925) (lf 68723839311925)) (node (lf 180325276221448) (lf 2080894) (lf 180325276221448) (lf 180325276221448)))) (node (node (node (lf 2617319431) (lf 663631) (lf 2617319431) (lf 2617319431)) (node (lf 1026915284316102788) (lf 130307497500845) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 864788446912544936) (lf 17249067201) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 35738356244535) (lf 3318163) (lf 35738356244535) (lf 35738356244535))) (node (node (lf 139273) (lf 1810525) (lf 139273) (lf 139273)) (node (lf 127005875364007) (lf 679987) (lf 127005875364007) (lf 127005875364007)) (node (lf 1387141674136010772) (lf 3375385) (lf 1387141674136010772) (lf 1387141674136010772)) (node (lf 1144019871287689390) (lf 3391859) (lf 1144019871287689390) (lf 1144019871287689390))) (node (node (lf 1946329093) (lf 6913040483) (lf 1946329093) (lf 1946329093)) (node (lf 12483674284) (lf 16577781943) (lf 12483674284) (lf 12483674284)) (node (lf 1107989974220062870) (lf 3309867) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 15369543813) (lf 1277980) (lf 15369543813) (lf 15369543813))) (node (node (lf 19193643022) (lf 127008828350631) (lf 19193643022) (lf 19193643022)) (node (lf 12819243183) (lf 1153060609606910140) (lf 12819243183) (lf 12819243183)) (node (lf 68723570810925) (lf 3522881) (lf 68723570810925) (lf 68723570810925)) (lf 1794255)))) (node (node (node (node (lf 141838207991812) (lf 15906513101) (lf 141838207991812) (lf 141838207991812)) (node (lf 55528894308389) (lf 9076870068535266164902) (lf 55528894308389) (lf 55528894308389)) (node (lf 1450033) (lf 210015244730478) (lf 1450033) (lf 1450033)) (node (lf 139100906021021) (lf 3244363) (lf 139100906021021) (lf 139100906021021))) (node (node (lf 13355786375) (lf 679955) (lf 13355786375) (lf 13355786375)) (node (lf 56628540153895) (lf 69826438291503) (lf 56628540153895) (lf 56628540153895)) (node (lf 3691405331) (lf 3260675) (lf 3691405331) (lf 3691405331)) (node (lf 69823350956079) (lf 3514795) (lf 69823350956079) (lf 69823350956079))) (node (node (lf 9961593105863934074886) (lf 8389369885) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 1333088032240467976) (lf 2056419) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 103366241058964) (lf 3522841) (lf 103366241058964) (lf 103366241058964)) (node (lf 175926223011888) (lf 3219847) (lf 175926223011888) (lf 175926223011888))) (node (node (lf 12147925139) (lf 128108474179749) (lf 12147925139) (lf 12147925139)) (node (lf 12685025453) (lf 8523833403) (lf 12685025453) (lf 12685025453)) (node (lf 16845873339) (lf 3391797) (lf 16845873339) (lf 16845873339)) (node (lf 581639) (lf 1490998) (lf 581639) (lf 581639)))) (node (node (node (lf 9798992004) (lf 7449747535) (lf 9798992004) (lf 9798992004)) (node (lf 99517145063557) (lf 15638241449) (lf 99517145063557) (lf 99517145063557)) (node (lf 11215841098488869093392) (lf 141304358756543) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 106115557073053) (lf 3359063) (lf 106115557073053) (lf 106115557073053))) (node (node (lf 13356032135) (lf 1810581) (lf 13356032135) (lf 13356032135)) (node (lf 10847144912193109417990) (lf 140203773452463) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 12550856883) (lf 3449251) (lf 12550856883) (lf 12550856883)) (node (lf 8523341879) (lf 3359079) (lf 8523341879) (lf 8523341879))) (node (node (lf 7674638256168252850316) (lf 16980353181) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 1044928033423917192) (lf 1728691) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 170428463505458) (lf 3309863) (lf 170428463505458) (lf 170428463505458)) (node (lf 1153027620231151792) (lf 3359103) (lf 1153027620231151792) (lf 1153027620231151792))) (node (node (lf 10134634630) (lf 1044961022799544484) (lf 10134634630) (lf 10134634630)) (node (lf 15906218149) (lf 1144052860663316666) (lf 15906218149) (lf 15906218149)) (node (lf 68723839311931) (lf 3424567) (lf 68723839311931) (lf 68723839311931)) (node (lf 5436399625) (lf 1867876) (lf 5436399625) (lf 5436399625)))) (node (node (node (lf 11074183301) (lf 16040845519) (lf 11074183301) (lf 11074183301)) (node (lf 125905692565637) (lf 68726792233005) (lf 125905692565637) (lf 125905692565637)) (node (lf 97318390276241) (lf 9445881521099733975230) (lf 97318390276241) (lf 97318390276241)) (node (lf 139100905971869) (lf 3490135) (lf 139100905971869) (lf 139100905971869))) (node (node (lf 73735) (lf 2801746) (lf 73735) (lf 73735)) (node (lf 127005875314855) (lf 1007667) (lf 127005875314855) (lf 127005875314855)) (node (lf 1387141674136125476) (lf 3383707) (lf 1387141674136125476) (lf 1387141674136125476)) (node (lf 140200551866551) (lf 3244399) (lf 140200551866551) (lf 140200551866551))) (node (node (lf 1220629) (lf 2883676) (lf 1220629) (lf 1220629)) (node (lf 1433773) (lf 2023607) (lf 1433773) (lf 1433773)) (node (lf 1107989974220161190) (lf 3162411) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 6778560517) (lf 3539327) (lf 6778560517) (lf 6778560517))) (node (node (lf 1286173) (lf 1612349146651181126) (lf 1286173) (lf 1286173)) (node (lf 4228243495) (lf 1711436586065559612) (lf 4228243495) (lf 4228243495)) (node (lf 35738221912093) (lf 3375425) (lf 35738221912093) (lf 35738221912093)) (lf 181425459019852))) (node (node (node (lf 2617368583) (lf 663629) (lf 2617368583) (lf 2617368583)) (node (lf 1026919682631049348) (lf 130307430383788) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 1466419) (lf 17249050817) (lf 1466419) (lf 1466419)) (node (lf 69823350956091) (lf 3375457) (lf 69823350956091) (lf 69823350956091))) (node (node (lf 335881) (lf 8389369947) (lf 335881) (lf 335881)) (node (lf 127005875298439) (lf 1666398938913718322) (lf 127005875298439) (lf 127005875298439)) (node (lf 103366241173668) (lf 3408153) (lf 103366241173668) (lf 103366241173668)) (node (lf 1581121) (lf 3506547) (lf 1581121) (lf 1581121))) (node (node (lf 3557007381) (lf 15504023779) (lf 3557007381) (lf 3557007381)) (node (lf 3288703013) (lf 2105577) (lf 3288703013) (lf 3288703013)) (node (lf 9076653868811560468630) (lf 3326251) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 125358017388676) (lf 1376296) (lf 125358017388676) (lf 125358017388676))) (node (node (lf 106113677893777) (lf 9076870068535266394310) (lf 106113677893777) (lf 106113677893777)) (node (lf 11745419407) (lf 1153060609606779068) (lf 11745419407) (lf 11745419407)) (node (lf 106115557187765) (lf 3547567) (lf 106115557187765) (lf 106115557187765)) (lf 14631420108)))) (node (node (node (node (lf 1106053) (lf 15906480325) (lf 1106053) (lf 1106053)) (node (lf 55528088969221) (lf 15638257893) (lf 55528088969221) (lf 55528088969221)) (node (lf 35737416622121) (lf 210015244730430) (lf 35737416622121) (lf 35737416622121)) (node (lf 106115557138605) (lf 3260747) (lf 106115557138605) (lf 106115557138605))) (node (node (lf 11208351879) (lf 1794259) (lf 11208351879) (lf 11208351879)) (node (lf 56628540137479) (lf 1648378493358686254) (lf 56628540137479) (lf 56628540137479)) (node (lf 12282405043) (lf 3293443) (lf 12282405043) (lf 12282405043)) (node (lf 8523358271) (lf 3539297) (lf 8523358271) (lf 8523358271))) (node (node (lf 96216999387271) (lf 12839492372788972978204) (lf 96216999387271) (lf 96216999387271)) (node (lf 1333091880732491784) (lf 2056371) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 1499191) (lf 3490079) (lf 1499191) (lf 1499191)) (node (lf 141300197744817) (lf 3375485) (lf 141300197744817) (lf 141300197744817))) (node (node (lf 99516339626117) (lf 130307497435301) (lf 99516339626117) (lf 99516339626117)) (node (lf 15906250925) (lf 17114833147) (lf 15906250925) (lf 15906250925)) (node (lf 1548349) (lf 3506485) (lf 1548349) (lf 1548349)) (node (lf 6912860231) (lf 125357211287616) (lf 6912860231) (lf 6912860231)))) (node (node (node (lf 1409359877) (lf 7449731143) (lf 1409359877) (lf 1409359877)) (node (lf 125906229469349) (lf 128108541542568) (lf 125906229469349) (lf 125906229469349)) (node (lf 106114751783081) (lf 140204578824383) (lf 106114751783081) (lf 106114751783081)) (node (lf 139101174472861) (lf 3408215) (lf 139101174472861) (lf 139101174472861))) (node (node (lf 1122313) (lf 1613973) (lf 1122313) (lf 1122313)) (node (lf 100617059377319) (lf 131407143362735) (lf 100617059377319) (lf 100617059377319)) (node (lf 12282388627) (lf 3482023) (lf 12282388627) (lf 12282388627)) (node (lf 106115691405495) (lf 3457383) (lf 106115691405495) (lf 106115691405495))) (node (node (lf 7674638256168252833928) (lf 1135028616763637916) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1044931881915957384) (lf 1126035161941164210) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 170427993702438) (lf 3326247) (lf 170427993702438) (lf 170427993702438)) (node (lf 1153027620231151776) (lf 3383707) (lf 1153027620231151776) (lf 1153027620231151776))) (node (node (lf 2293780) (lf 1062977070777794724) (lf 2293780) (lf 2293780)) (node (lf 15906349229) (lf 2072701) (lf 15906349229) (lf 15906349229)) (node (lf 68723570860085) (lf 3506487) (lf 68723570860085) (lf 68723570860085)) (node (lf 180324605132808) (lf 1884262) (lf 180324605132808) (lf 180324605132808)))) (node (node (node (lf 13221798021) (lf 16040714383) (lf 13221798021) (lf 13221798021)) (node (lf 125906229436549) (lf 1639378441399271468) (lf 125906229436549) (lf 125906229436549)) (node (lf 106114751766673) (lf 17249067261) (lf 106114751766673) (lf 106114751766673)) (node (lf 139100905906333) (lf 3539287) (lf 139100905906333) (lf 139100905906333))) (node (node (lf 2751537157) (lf 22951903302) (lf 2751537157) (lf 2751537157)) (node (lf 127004935774343) (lf 811091) (lf 127004935774343) (lf 127004935774343)) (node (lf 1387141674136125460) (lf 3326223) (lf 1387141674136125460) (lf 1387141674136125460)) (node (lf 140200551833775) (lf 3285391) (lf 140200551833775) (lf 140200551833775))) (node (node (lf 1946329107) (lf 2883664) (lf 1946329107) (lf 1946329107)) (node (lf 1532077) (lf 17114783975) (lf 1532077) (lf 1532077)) (node (lf 1107989974220161174) (lf 3195179) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 15369609413) (lf 92368640737296) (lf 15369609413) (lf 15369609413))) (node (node (lf 51131384569877) (lf 1612345298024710182) (lf 51131384569877) (lf 51131384569877)) (node (lf 7449468967) (lf 1711436585126035516) (lf 7449468967) (lf 7449468967)) (node (lf 68723839311917) (lf 3440961) (lf 68723839311917) (lf 68723839311917)) (lf 1695949))) (node (node (node (lf 4765048839) (lf 663569) (lf 4765048839) (lf 4765048839)) (node (lf 1368103) (lf 138554371571884) (lf 1368103) (lf 1368103)) (node (lf 3691421747) (lf 141304291885248) (lf 3691421747) (lf 3691421747)) (node (lf 35738356211759) (lf 3408225) (lf 35738356211759) (lf 35738356211759))) (node (node (lf 92918464454789) (lf 6241869853) (lf 92918464454789) (lf 92918464454789)) (node (lf 819750800968704134) (lf 2023651) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 103366241173652) (lf 3424537) (lf 103366241173652) (lf 103366241173652)) (node (lf 175926223028284) (lf 3252619) (lf 175926223028284) (lf 175926223028284))) (node (node (lf 3556941829) (lf 1603340847750594628) (lf 3556941829) (lf 3556941829)) (node (lf 4094042157) (lf 17181884648) (lf 4094042157) (lf 4094042157)) (node (lf 1531963) (lf 3178801) (lf 1531963) (lf 1531963)) (node (lf 1630279) (lf 105565196386356) (lf 1630279) (lf 1630279))) (node (node (lf 1351717) (lf 9076870068535266394278) (lf 1351717) (lf 1351717)) (node (lf 16040452263) (lf 1139548160517701820) (lf 16040452263) (lf 16040452263)) (node (lf 106115557187741) (lf 3424585) (lf 106115557187741) (lf 106115557187741)) (lf 6241787981)))) (node (node (node (node (lf 1204357) (lf 13758931085) (lf 1204357) (lf 1204357)) (node (lf 99517413531813) (lf 128108608659625) (lf 99517413531813) (lf 99517413531813)) (node (lf 35737416605737) (lf 210015244632126) (lf 35737416605737) (lf 35737416605737)) (node (lf 106115557138589) (lf 3293515) (lf 106115557138589) (lf 106115557138589))) (node (node (lf 11208417415) (lf 1728659) (lf 11208417415) (lf 11208417415)) (node (lf 10846928735012546469894) (lf 1648386740299874350) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 12550840499) (lf 3326211) (lf 12550840499) (lf 12550840499)) (node (lf 8523341883) (lf 3391845) (lf 8523341883) (lf 8523341883))) (node (node (lf 113261375774854) (lf 16980353243) (lf 113261375774854) (lf 113261375774854)) (node (lf 792726454291169416) (lf 1859795) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 34638307680295) (lf 3522847) (lf 34638307680295) (lf 34638307680295)) (node (lf 141300197744801) (lf 3391869) (lf 141300197744801) (lf 141300197744801))) (node (node (lf 12147990677) (lf 1062977070778040516) (lf 12147990677) (lf 12147990677)) (node (lf 12684992677) (lf 16980598971) (lf 12684992677) (lf 12684992677)) (node (lf 35738222026805) (lf 3359031) (lf 35738222026805) (lf 35738222026805)) (node (lf 13826056326) (lf 126456722931776) (lf 13826056326) (lf 13826056326)))) (node (node (node (lf 11074084997) (lf 16040730831) (lf 11074084997) (lf 11074084997)) (node (lf 125905424130181) (lf 68726792429645) (lf 125905424130181) (lf 125905424130181)) (node (lf 106114751783057) (lf 9445881521099734106334) (lf 106114751783057) (lf 106114751783057)) (node (lf 103915996946589) (lf 3424599) (lf 103915996946589) (lf 103915996946589))) (node (node (lf 1140924423) (lf 120960373522580) (lf 1140924423) (lf 1140924423)) (node (lf 127005338443943) (lf 139654017433774) (lf 127005338443943) (lf 127005338443943)) (node (lf 837769598330101906) (lf 3514795) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 106115691372719) (lf 3342701) (lf 106115691372719) (lf 106115691372719))) (node (node (lf 1812111379) (lf 14967062734) (lf 1812111379) (lf 1812111379)) (node (lf 1044931881915941000) (lf 2089207) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 170428463505446) (lf 3424553) (lf 170428463505446) (lf 170428463505446)) (node (lf 1153027620096835744) (lf 3441023) (lf 1153027620096835744) (lf 1153027620096835744))) (node (node (lf 2293768) (lf 1892455) (lf 2293768) (lf 2293768)) (node (lf 3288719399) (lf 1711436586065690716) (lf 3288719399) (lf 3288719399)) (node (lf 35738221977645) (lf 3522871) (lf 35738221977645) (lf 35738221977645)) (node (lf 180325276237832) (lf 2064508) (lf 180325276237832) (lf 180325276237832)))) (node (node (node (lf 1006706695) (lf 1712209) (lf 1006706695) (lf 1006706695)) (node (lf 810742502202318980) (lf 139104127590573) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 106114751733905) (lf 141304359002305) (lf 106114751733905) (lf 106114751733905)) (node (lf 1564735) (lf 3277149) (lf 1564735) (lf 1564735))) (node (node (lf 73733) (lf 2801734) (lf 73733) (lf 73733)) (node (lf 100617059360903) (lf 811059) (lf 100617059360903) (lf 100617059360903)) (node (lf 1387137825643986964) (lf 3277077) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 864796144299327662) (lf 3482023) (lf 864796144299327662) (lf 864796144299327662))) (node (node (lf 3556941843) (lf 23623073872) (lf 3556941843) (lf 3556941843)) (node (lf 1532079) (lf 17114783927) (lf 1532079) (lf 1532079)) (node (lf 1107986125593821334) (lf 3244331) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 125907840311429) (lf 1179664) (lf 125907840311429) (lf 125907840311429))) (node (node (lf 19193643034) (lf 128108608413863) (lf 19193643034) (lf 19193643034)) (node (lf 7449600047) (lf 1153060609606910172) (lf 7449600047) (lf 7449600047)) (node (lf 68723839311901) (lf 3506497) (lf 68723839311901) (lf 68723839311901)) (lf 1794253))) (node (node (node (lf 10134560903) (lf 14027440332) (lf 10134560903) (lf 10134560903)) (node (lf 30239724216359) (lf 1957999) (lf 30239724216359) (lf 30239724216359)) (node (lf 3959857203) (lf 3227907) (lf 3959857203) (lf 3959857203)) (node (lf 4362592311) (lf 3440993) (lf 4362592311) (lf 4362592311))) (node (node (lf 79174032212100) (lf 8389369933) (lf 79174032212100) (lf 79174032212100)) (node (lf 1384489) (lf 2023635) (lf 1384489) (lf 1384489)) (node (lf 99517749035156) (lf 3473689) (lf 99517749035156) (lf 99517749035156)) (node (lf 1441187619047702576) (lf 3449251) (lf 1441187619047702576) (lf 1441187619047702576))) (node (node (lf 10182836931262867980292) (lf 1603340847750594596) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 7315267629) (lf 8523849851) (lf 7315267629) (lf 7315267629)) (node (lf 4228358203) (lf 3211569) (lf 4228358203) (lf 4228358203)) (node (lf 647239) (lf 1474612) (lf 647239) (lf 647239))) (node (node (lf 29140078370853) (lf 8781695141208057757862) (lf 29140078370853) (lf 29140078370853)) (node (lf 16040583343) (lf 1153060608667254972) (lf 16040583343) (lf 16040583343)) (node (lf 103916399665309) (lf 3457353) (lf 103916399665309) (lf 103916399665309)) (lf 6241755205)))))
set_option maxRecDepth 65536 in
private def p2713192 : Prog := (q (q (q (q (q (q (q (q (w 0x5621f9c1e10461 0xe7a0a8c1510582 0x94c0acc33d077e 0x556092815487eb) (w 0xfde032808b0285 0x6ac1fcc2df0609 0xff6158830487f7 0x8da1d3c3c9074d)) (q (w 0xce41ffc3330716 0xe2a201c06f0803 0xadc0a64405879a 0xcbc1d6836d04ea) (w 0x8dc1c88393065a 0xd9a051c1e10146 0x101e19c832d879a 0xe741e3c3c9078d))) (q (q (w 0x8fc12982ef073b 0xb2413e42ef851e 0x101419c42c18582 0xacc0a544098466) (w 0xcbc1e7836d060a 0x102e1c783930656 0x52a206c2b90465 0xb9417b440f823a)) (q (w 0x104e1e683ca8823 0xbea20ac3150821 0xe0218bc2e5062e 0xb9417d44178786) (w 0x106e1e6839a8833 0x107e12a841d8796 0xeb61d683b70721 0x8c41c5c41b0715)))) (q (q (q (w 0xe861d183a08837 0xc12210c2b10605 0xf341b944238342 0x109e1968372884b) (w 0x362214c08701b1 0xe641c3442b8222 0x10b606881f306b2 0x18c217c1290279)) (q (w 0x10ce031800a8863 0xd6e068832906b5 0xd8a21ac3fd0461 0xb6414144378792) (w 0x6cc06c44398166 0xf2e21283ca8367 0x1096167831505b9 0x3421d5c3cd0755))) (q (q (w 0x21c067435986b2 0xff411941118222 0x109e21381bc879b 0xcce19983670299) (w 0xdd21b3c0690865 0xec21a7c34f077e 0x105e15281f3082e 0xe4c21a44338346)) (q (w 0xdb4195832f079e 0xcae0d0814906d6 0xf3c197c3bf071d 0xacc15c84230462) (w 0xefc1be42318656 0x7be12a81ef073e 0xdaa159c2e5061d 0x524187c3cf077e))))) (q (q (q (q (w 0x3ac14e4149860a 0x362195c26704d6 0x8e4117436b8322 0x6060c0836a86fb) (w 0xe74179436b827a 0xe3e214813e85e7 0x4fa195c1d90655 0x49c06c439f824a)) (q (w 0x60c0ca80d8886b 0x10ee20e8304832b 0xe4a193c329064d 0xe4e1b683298746) (w 0x94a217c061085d 0xbcc129441b8836 0x8dc1c5825285e7 0x10fe16882dc887b))) (q (q (w 0xe4c0a6444184ee 0xfa21c9c11d046e 0x100a221c3e30462 0x111e1ed84458076) (w 0xa1a1c3310685 0x4ea18fc321063e 0xcc41b74321824a 0xdbe094800a8663)) (q (w 0x3621fbc13d07ee 0xd5c0684449815e 0xe0e1c181f286af 0x3620bdc17b01b1) (w 0xfdc0bfc18f02fe 0x4f4045836e831f 0x58c1c7436f8286 0xec1ed438f858a)))) (q (q (q (w 0xfc418a83ee87ef 0xd8c1e4833a8897 0x1136009813c86c7 0xdfa227c0e70279) (w 0xe41ea437f876e 0xa5c13440398076 0x101e203806e87ab 0xcfc228c3b706a1)) (q (w 0x63e0c780bc88a7 0xdd419ec3bf0679 0x53e0cf814e877f 0x4da22ac2e50621) (w 0xe6a1b1c07106c6 0x111a1ffc25507fe 0x115e059844783ba 0x8c60ee823107c5))) (q (q (w 0x8c41f0839307b9 0xc6c04e81dd08ae 0x1104176844b0882 0x2bc0c0836e8463) (w 0xf86176844a87bb 0x2740ee80b90885 0x2f4092836a8887 0xac1b3831b0886)) (q (w 0x2fc220823107c2 0xdac1ee83da86d7 0x8c6015823106ce 0x4a411780110015) (w 0x38c09f80cf0596 0x33e1b3836f010e 0xb3404582270015 0x33c21a8367027e)))))) (q (q (q (q (q (w 0x7d40fc818f049a 0x2bc1b7838f03ce 0x9e413b82d10166 0x94a015c02b06ce) (w 0xac1ed40cf8736 0x764135402b8462 0xac0ee8444831f 0x76601d806e8057)) (q (w 0x8bc11c81dd0879 0x3061a780c08463 0xe4a061c0830185 0x9361f181dd013a) (w 0x11a13bc1dd046d 0x115c126404781f6 0x9361fb806e81f7 0x1c213cc1a507f1))) (q (q (w 0x4b4166434f8076 0x3ec1ef436b844e 0x4240e1402b8056 0x5ee0c2817a81f7) (w 0xd441db833f00dd 0xd460d28304830b 0x97e09b82b704bd 0x6e215bc1e1046d)) (q (w 0xa020dcc0d301aa 0xdbe168828504b6 0x1e003800500d5 0xe3e092844d0641) (w 0x5f60be818b01b1 0x35409380990275 0xe4e10882ae8317 0xede15082a30859)))) (q (q (q (w 0x54a1eec25b04f9 0x6b406c43e18172 0xb5c0d8815287ef 0x11060118280886b) (w 0x4fa221c2c90275 0xc9c00144458592 0x6ce0da81b2864f 0x6d418880fd02a5)) (q (w 0xf82226c2d705ca 0x113c09f43e185b2 0x42608483d6827f 0xf4c0df837b06f1) (w 0x78412c8274837f 0x466070811886f3 0x113e0d882d702a9 0x1136092844d0301))) (q (q (w 0xc4222bc02702a5 0xdec1a34459858a 0x960128046868f 0xb72023c2d302a9) (w 0xc94001415585a6 0xe1918002864b 0x342191c35301a1 0xe040f940d186aa)) (q (w 0xd561c281f286a7 0x7ca1bdc38703e5 0xee415d41f38712 0xaee1dd82ba8703) (w 0xd021c0c3c90701 0xe8c1a243418746 0xc8e1e08322868b 0xd4a068c3c301a1))))) (q (q (q (q (w 0xef41a443538786 0xe1da80028693 0xc921aac3b506a9 0xe641bd43258732) (w 0xcd61b8833486f7 0xd821a6c3710699 0x20c12f436186e2 0xdc60cf814a84bf)) (q (w 0x2cc1c2c2d90501 0xf4c198814a870f 0xe6607682fa8713 0x3fc0db43a38536) (w 0x6de17282b30626 0x8dc11181e3063d 0xe8c17b43b58466 0x43c08a83f68747))) (q (q (w 0x4ea0e6c1cf039a 0x62e0c581270026 0xc4a1dcc0eb0535 0x3ac04c43bb85ca) (w 0xb1409d813d0026 0x4f2009c2ff05f6 0x3620c5c1270316 0xc0a087c115021e)) (q (w 0xc19b411585c2 0xcde11e82528007 0xa520d3c1a70609 0x49409e429581be) (w 0x37606e82f4860b 0xe0a001c00300bd 0xd6c1d7405f8432 0x82c1814295852a)))) (q (q (q (w 0x54005420b84aa 0x37606f80dc875f 0xef603884530189 0x1ba152c3b30549) (w 0xd621d9c25302b2 0x6f2083c105020e 0x1c21e0c33d06ea 0x74c0f643bf877e)) (q (w 0x61c033830483a7 0xc3e18783fa83db 0xe3e190838f0131 0x566038815904a9) (w 0x52a1e1c1870285 0x2f21e4c373065a 0x2f6140827b01fa 0x3f6129841d0605))) (q (q (w 0xe3a1fbc2df0605 0x5fc09e43fb889a 0xc8220ec06702ff 0x11341fd82f901d6) (w 0xaba1fdc31505ca 0xa3c12e420f841e 0x8140ed41d183a2 0xa3e0cf807884bb)) (q (w 0x9f2153c3b1054d 0xb3c015c27b0056 0xec610e825484f7 0x1102226c2d708a9) (w 0xac411940218042 0x94c1c582328883 0x114e15882f28717 0x5600a82630131))))))) (q (q (q (q (q (q (w 0x99a04cc4050465 0xdba131c28504b6 0x115c02344558176 0x10d2023c12505a6) (w 0x115e05c82ab08b2 0xc5e0c6824b062d 0xaa22cc43b04a5 0x116e168828504b6)) (q (w 0x1176168828505b9 0x117e11b83ad04e5 0x43e03d810f039d 0x8ec0e7c2210715) (w 0x37606e81c288c3 0x50c09e8129075d 0x6842054129845e 0x118e0c682fa875f))) (q (q (w 0x108a1e4c3c90379 0x6ac207442385be 0x119e102829a88cb 0x1dc1a2c34506d9) (w 0x25a03bc371033e 0x6840a542998532 0x3b414e4469823a 0x11b620f830688d7)) (q (w 0x55a065c0b30195 0x8b4135446f8166 0x11c60b881bc845b 0x10aa239c40d0299) (w 0xb640a9442b821a 0x9d407a80a688eb 0x96c1c340a784e6 0x11360d9844c84eb)))) (q (q (q (w 0x1014196840d0295 0x3b40b080d888ef 0x9d217bc2fb05ee 0xeb411b4275850e) (w 0xbca23cc1e106f2 0x1b2179c24302ee 0x78420143c18782 0xf7223ec03b08f7)) (q (w 0x108411943dd8172 0x11fe18c82dc8843 0x120613e821103cd 0x6f2241c12b02a5) (w 0x7f412241a5834a 0xf7616c83dc848b 0xaa23fc2cf08fd 0xb6422b402b85a2))) (q (q (w 0x9fc15e828288af 0xa0e0da845684ff 0xaf6196840508e5 0x8d60f082230469) (w 0x9ce12c81e104e5 0x94a22bc3a704bd 0x10b2239c25503fa 0x6e404d44858432)) (q (w 0xc941a580a8890f 0x9141aa83968913 0xd561608156848b 0x96c059828704f9) (w 0x122e19381f2872f 0x6f40e18199020d 0x33400780c8820f 0x24e049826c891b))))) (q (q (q (q (w 0xe5a136c2d908dd 0x8c0f3446f85b2 0xc6416783108047 0x123e1d782368623) (w 0x101420983fd07e5 0x109e213840e87e7 0xfdc1e7832f056d 0x10341c48306856f)) (q (w 0xd2a197c1a1075e 0x522053c0a7064a 0xebc247840d04e2 0x1b20a4c1a1065e) (w 0x70a138c3650682 0x10341c4432f877e 0x684211840b0697 0xe26041813286cb))) (q (q (w 0xc0a1dfc11f0265 0x7fc12b43cf8542 0xc7a0f8c21b03e2 0xd62050c3570142) (w 0xdc20cdc1a30336 0xa4417841a3881a 0x362148c17503ff 0x4e20d6c1ad035e)) (q (w 0x69a178c07f02de 0x5b41df41a785c6 0x7cc1a680aa85c7 0x6f2055c1df03c2) (w 0xbc037407580ea 0xd360468320805f 0xe5a073c0e705fd 0xdc616c82750726)))) (q (q (q (w 0xe5e14484810501 0xbda1dfc39304f9 0xc5420c4423836a 0xe1c07f83928833) (w 0xb240a882890582 0x10fa0abc2d302ae 0xa5c06c443f8512 0x124603d81c8891f)) (q (w 0x81613482050539 0x4f40a181270851 0xa7614f827e824f 0xe5a0f2c1e508bd) (w 0xc2416043978166 0xa24059826d02a2 0x124e14380ca8853 0x71621581c50905))) (q (q (w 0xa721cbc2d3072d 0x65417d41dd83ba 0x84e10983ba853b 0x9f21ddc42b0199) (w 0xefc140442b8556 0xa6e14d82fc877f 0xb5406c84490855 0xd5616c835485ab)) (q (w 0x11320eec09d03b9 0xb9c247442b8556 0x66e1bd819a8907 0xbfa0acc03b02b1) (w 0x6560ca82fb0906 0xf5217fc03b065d 0xce2073c29701ce 0xaac1ee429788ee)))))) (q (q (q (q (q (w 0xcbe03f81328557 0x8ca06fc0df0529 0x78c05542958442 0x4a4002825c8157) (w 0xbf4165822f04ca 0x50c125813d058a 0xfc2094c19300ce 0xccc19c419387f6)) (q (w 0xa14154827a84bb 0x604093426584b6 0xb2409582d484f7 0xb5605981b308ea) (w 0x1b2199c0ff06e1 0x59c06f43718812 0xe9409c825f03e2 0x41421b83a706fe))) (q (q (w 0xef419d833f0686 0x59e01d808300e2 0xff4181820b0865 0xac41d283d308e6) (w 0x97e04183628417 0x88c1b843638076 0xf56200806c87a7 0xfaa200c43708ad)) (q (w 0xf7c1ed82ed02ce 0x11cc10c819a82cf 0x104c08a8159060e 0x1c41a183a50672) (w 0x41421641158076 0x36411e82ff02ba 0xbec07383d902ca 0x11cc10c8239032a)))) (q (q (q (w 0xb94155815904a6 0xbc408a844b07e2 0xcec1a18437074a 0xbb41f1803b00e2) (w 0x116c14f828504b6 0xed41ab40e782ce 0xf7c07383da822b 0x56618d82dc81cf)) (q (w 0x7c408f80ef01bd 0xdfc1d281370186 0xd0c21b840108a2 0x1c41de833b067e) (w 0xbb41f580830076 0x5641f4407187be 0x39c1ed8071050a 0xe64208407185a2))) (q (q (w 0xa240aa40df85ca 0x2cc214815681cf 0x8e41fa806c823f 0xe5c014838682af) (w 0x3ac04d41598512 0xfa2075c0c9091a 0x1b41a083770382 0x54c0cb80eb0206)) (q (w 0xb0c164825b05fa 0xb64144811f02b2 0x88410540eb8166 0x3ac07341038466) (w 0xdc2073c07102ae 0x362075c1350572 0x59407540f981f2 0x39e1ef827101ce))))) (q (q (q (q (w 0xce41a184050205 0x39e07383e282af 0x1b419d843701d5 0x57618d843e81d7) (w 0x7ea038c07101ce 0x63a073c2470492 0x9fa0b3c25b011e 0xac4181829f04ee)) (q (w 0x26620984050132 0xd620cac33308dd 0x10820b4c16902e6 0x5ce11b82bd03ba) (w 0x5bc09c80db0385 0x2a400083b48273 0x9bc09c83570692 0x6740cc811d029a))) (q (q (w 0xcb42028377081e 0xcec19c8341086e 0xfa403880bf00da 0x101420981728003) (w 0x60ae80008153 0xf7a09cc19f084d 0x20408a40018002 0x4d409b815f00fe)) (q (w 0x1014207814d01e6 0xcec19c8437065a 0x47400083db069e 0xa72000c3df00e2) (w 0x61406240718496 0x2060ea81fa80ff 0xa9204cc0b30131 0x8dc21083b5041a)))) (q (q (q (w 0x3ce0148150818b 0x108411980f707f9 0x2641f140c5818a 0x47c0aa40998512) (w 0x1c24340f78512 0x96c01684750196 0x3dc0ac806f0592 0x57414483010166)) (q (w 0xb604c833907c6 0x8840ec83430415 0xf6c1f484050466 0xce4126409984de) (w 0x312016c02d0132 0x9bc04cc4050826 0x1ec0e640c580ba 0xf8c1ec83d7031a))) (q (q (w 0x3141cd831b0762 0xb6000802d00b6 0x11a41d783310205 0x3160ae826f07d2) (w 0xec04c833900dd 0x31402e826f07b6 0xb61ef802d0002 0x92c06f842b00e1)) (q (w 0xb41f8409985ca 0x16c04c83d8805b 0x7dc1274099862a 0xc5422e40c583ea) (w 0x60c0db80c50746 0xf64125831705f6 0xb417283150132 0x6168800100b6)))))))) (q (q (q (q (q (q (q (w 0x88c119402d87be 0x95419b805e8133 0x4741c4405f88e6 0xafc1658152818b) (w 0xcb420281a28197 0x45611282cc8207 0x13e091804f00ed 0x1de0a9809d08f1)) (q (w 0xbe208fc24b08c5 0x4f40a182c50772 0x62400982490456 0x48e110848a8027) (w 0x1b209ac1e107a9 0x117a09bc19f052e 0x5a40834151853e 0x86c1208256820f))) (q (q (w 0x67408281c082bf 0xd2c1e64105820e 0x10ea083c1ab0816 0x7ca0b4c253032e) (w 0x3d4153416f8436 0x5ce139837906a6 0x60e02e8057064d 0x1bc12a81eb046d)) (q (w 0x80c10082668313 0xdc0e9419b843e 0x78411a80a6833f 0x68e18d83e8814f) (w 0xe6c20283ab014d 0x7bc12a8033006e 0x11f41ed40a783c2 0xebc22041ab87da)))) (q (q (q (w 0x55c03741498292 0x40c19c41578076 0x64c1f1803b00de 0x64e0d583db005a) (w 0x6ac137815707b5 0x64e0d181578326 0x55c016801307d1 0x282009c1ab0326)) (q (w 0x34036409f813e 0xd140a7400d80de 0xc00b8019051e 0xce4027800d00de) (w 0xcba00bc103026e 0xa14135404f82f2 0x1ae028806a8143 0x8c2081c17b024d))) (q (q (w 0x65c238414f83b6 0x4940bd813c82af 0x45617481148327 0x49422780270869) (w 0x68e0ef8402804f 0x6ae10d823f04ad 0x1ba0dbc21907fd 0x70601980a504ba)) (q (w 0x30e01d81850185 0x42a04fc16d013d 0x344192835f005e 0x70c0de80f106b2) (w 0x28612d80a0805f 0x214068c2230245 0x2161d382610702 0xfe2078c3a10751))))) (q (q (q (q (w 0xcc18f4123837e 0x5f40e44033806e 0xbdc07f82b2806f 0xaba0b6c2e50626) (w 0x38c07c418581fe 0x3fc0ad40e382c2 0x3e616c80b907ba 0xb340b180630609)) (q (w 0x49412d82d9044e 0x3b4031814082c7 0x2e406c809104d2 0x58e0b1812504b6) (w 0x24413480ed0281 0x58c240838481db 0x50612d82d90012 0x2c04a818f0015))) (q (q (w 0x96c13e80bb012b 0x9aa0b1c2d90282 0xb3404880ed0452 0x56c1c9830d0366) (w 0x2ec1c2802901f2 0x504092825b012a 0x246142816305b2 0x25617581f9055d)) (q (w 0x3b6154811503f5 0x18603080650015 0x282032c08104cd 0x96c04080650532) (w 0x81c1314065850a 0x8ec24240818412 0x3e6239825304aa 0x79208ac28702cd)))) (q (q (q (w 0x77c0db41418542 0x58e0fe824482b7 0x59e13c83cb0349 0x11220c7c1ad02a5) (w 0x8a088c0cd0222 0xb041c383bb0422 0x8e05982c90256 0xf2205ec1e70179)) (q (w 0x106a090c16b0242 0x44049412b8442 0x124c08980e5007e 0xa416a80890192) (w 0x460598275050e 0x226221822d0285 0x11d413680110329 0x5a402340118166))) (q (q (w 0x1a41ec800b0486 0x24e1f882df00ce 0x1162072c30f08c9 0xf7a089c38b0562) (w 0x114080416983da 0xc641574045816e 0x96c10280a0816f 0x115204bc097050a)) (q (w 0x3da05dc0bb01e6 0x1940fd40f382b2 0xdac04a82e904ca 0x354069825b05a2) (w 0x115204ac091012e 0x3cc04a800b088e 0x3de142825b0056 0xec08480c101f5)))))) (q (q (q (q (q (w 0xfbc1ed83d702e2 0xf7c050808f00fa 0xa040eb809d0122 0xb4400281f503ce) (w 0x1f607b825b050a 0x46403e80250091 0x3c0f382810172 0x75c0cd80a1011e)) (q (w 0x96c16881f50102 0x3dc00281bb050a 0x3dc142825b0656 0xfa41f18091005a) (w 0xcac04a800a801f 0x2dc1c981f508aa 0xc6418d828504b6 0x2ec0f3402588ba))) (q (q (w 0x2e415680ff06de 0x8c0084025804a 0xac0078025050a 0x3e1f1828504b6) (w 0x460a982c901e5 0x55405982d10612 0xb4400840238512 0xb418e40118166)) (q (w 0x8ac070829a804b 0xc74012827b0276 0x2cc16881c501c6 0xb0c0c281f502aa) (w 0x3fc1c983870592 0xa2400780230022 0x3a40e3804a804b 0x584093402b8372)))) (q (q (q (w 0x14401580d90136 0x33400f803f0016 0x2cc012848d0192 0x61410a820f02aa) (w 0xe4c1c382c904da 0x3c011801101fe 0x7d40a740118512 0x1c005805103ce)) (q (w 0x9f41aa8029058e 0xb4405980110872 0x10fa003c289001e 0x1c1f140118632) (w 0x7e0ba835a800f 0x9c141806b0325 0xa011c44f0632 0x3403682b105e6))) (q (q (w 0x2641d283430716 0xc4129839b080a 0xe1f483ef0766 0xf62006c1b507c1) (w 0xf040bb8025883a 0x65c0d9813f00a6 0x90c0014027824a 0x1840bf400387de)) (q (w 0x9c023800307b2 0xfa400683ef0262 0xf6c1fd81250046 0x360d783e08007) (w 0x4c031809307dd 0xc092800d0326 0xb7c1798024801b 0x8e1f483f1024a))))) (q (q (q (q (w 0x34c1c7816502cd 0xfa400983ef0046 0xe00183f1001a 0x2741bb815702a5) (w 0xb440ec80c30682 0x30a006c3ef07d6 0x2aa011c435013a 0x100c23082ef01de)) (q (w 0xfc416f80c300fe 0x341f4803b0046 0xf8c00183df0106 0x4c1f783db07d6) (w 0x3e2006c00f000e 0x10dc1d282e3009e 0x1fc19d834301de 0xec04181d90186))) (q (q (w 0x4c1f783eb07b6 0xc1ef800d0236 0xe007800707c6 0x15c019815b0705) (w 0x2bc08680c8800f 0x3e03383c2801b 0x2840ea846b0111 0xba011c25b04d2)) (q (w 0xdcc09981c301b6 0xdb419684370682 0x5c402e805706d2 0x6400e8402804b) (w 0x664012814d0912 0x4740b88427033a 0xfa41f7805d00ae 0x41378003017e)))) (q (q (q (w 0x4dc00140198262 0x661f48019003b 0x9541ae821d0215 0x6741a183a50646) (w 0xd041bb81bd0332 0x8e0468022804b 0x9605f80250005 0xd041e3837701b9)) (q (w 0x57a013c1750676 0xe0c14982f5073a 0x154013806f0066 0x56c00b81750486) (w 0x482013c00308c2 0x9401740298332 0xc01480bf0386 0xcf41d08188804b))) (q (q (w 0xdcc1ba8377080a 0x5dc02c8055004a 0xc00e8027002e 0xfa400c842507de) (w 0xfc400883f10512 0x4e14280128033 0x19200ec179013d 0x35409780ed03ee)) (q (w 0x9e18a816c804b 0xf7a014c0a9019d 0x2d400540238046 0x40c1df806900c6) (w 0x36006817b0886 0x43416480210221 0x40c09e800b01ae 0x22c0c38067085e))))))) (q (q (q (q (q (q (w 0xb441448011001a 0x3f40d48416801b 0x11840ad82ef0226 0x9bc16f83d90486) (w 0xf7c00c800d0006 0x57401183ef07d6 0x41c1f8400d8512 0x212008c00308fe)) (q (w 0xac415a821b03d2 0xe94206823304a2 0xce41a181e3080a 0x76420181a30676) (w 0xa141ed83eb0076 0xf62010c00d0022 0x4c1f780210486 0x52a009c00d0022))) (q (q (w 0xdf2011c197080e 0x72c0708021002a 0xb2c08780390046 0x3c09e818b0236) (w 0xb6c009818700ce 0xc0068011050a 0x8741eb400d87be 0x5c00683e8801f)) (q (w 0xf7a008c00300e6 0x19c1ef40138252 0x57c14a837a802b 0xe941f483d9020a) (w 0xd041a1840506ee 0xec0ec81a30672 0x5e001800d0022 0xf6a010c23d039d)))) (q (q (q (w 0x1d40364017802e 0x2a401483730672 0xc1f483d90342 0x5c1448011001a) (w 0xc0400c400d87e2 0x2006c017001a 0x2f2000c00d0262 0x1612d8005022a)) (q (w 0x4602e803504bd 0xd8c06180570039 0x10dc0624017823a 0x440ec833b002e) (w 0x240124011823a 0x99400280bd012e 0x2600083ee800b 0x3200bc28907b5))) (q (q (w 0x241f8800301ca 0x5c00883ea803b 0x24001800d050a 0x6400883da802f) (w 0xc006801d0602 0x1422d40098012 0xb4400483eb04b6 0x5c0008131028a)) (q (w 0xc0400c8003001a 0x78421e4001803a 0x1611d812a8007 0x3aa004c4530835) (w 0x2411f8403000e 0x21c1ef4007800a 0x360a183de8013 0xf7a008c06907bd))))) (q (q (q (q (w 0x4941ef40178116 0x7604683de8033 0xf7a011c19107bd 0xe7c1ef40258642) (w 0xae0c083de8053 0xf7a016c44507bd 0x10c41ef402f869a 0xd604483de8063)) (q (w 0x9aa01cc36707bd 0x5ac00f403b805a 0xfe02a83d2803f 0x11e172830b0845) (w 0x84a013c2cf004d 0x12622682d70366 0xf6a017c02f07b5 0x39c117401d803a))) (q (q (w 0x640c7404b80a6 0x2600483da809f 0xf6a028c11707b5 0xf41ed40538516) (w 0x5e00b83da807b 0xf6a02ac0ad07b5 0x2c41ed4057811e 0x17606483da80b3)) (q (w 0xa32030c0c707b5 0x6b401b4063817e 0x6e00d8042806f 0xda021c12d0015) (w 0x18402680550082 0x74014403780a2 0x54c071805c8053 0x13611a80328083)))) (q (q (q (w 0x2601180090049 0x11b2011c0510921 0xb72012c2190542 0x107c1e7405d80a6) (w 0xf401b40618432 0xc6402e403780ae 0xedc0bc81fe807b 0x15e16f83f7034e)) (q (w 0x16c09a800107d9 0x544188405b87b2 0xb3c12c8077058a 0xffa032c1b103c2) (w 0xc6c0c6810f001e 0x78418d811f05ce 0x41f683e907de 0x59409c406780b6))) (q (q (w 0xfb40a483f10832 0xd42034c3ef0002 0x58c19482e107a2 0x1cc21e83ff046e) (w 0x32c025406b82b6 0x124233805501d6 0x1740388165008e 0x1064013841501be)) (q (w 0x1ac1f8844b05ca 0x92c03483e305a6 0x41f681e107de 0xfb2013c06700b6) (w 0x9c023c00108fa 0xffc0c1816e804f 0x4741ea81c102b6 0x11402181528093)))))) (q (q (q (q (q (w 0x8c01b817d00aa 0x15c14f819707d6 0xf1c1e883f707f2 0xe34194807b00a2) (w 0xffc11b8217001e 0x1241f1823f000a 0x1941f5400f800a 0xb4c00083ed007a)) (q (w 0xfc4007843c8047 0x1241f182d30046 0xfa400083ed000a 0x3c0b88006801f) (w 0xfb4013805b03c2 0x17a003c0470002 0x16401c400f8066 0x6401780290082))) (q (q (w 0x1c029801d05a6 0x100c1cd800e8047 0xfc0f08237080a 0x4c007c3d907da) (w 0x9e00383ef0002 0x9a2001c2430005 0xec01681d508d6 0xa6003802705da)) (q (w 0xa400a8001001d 0x1c00e8053006a 0xf8c00083ed0146 0x3c0238022801f) (w 0x36003800c801f 0x62008c0070021 0x1c0154015800e 0x4e00380128033)))) (q (q (q (w 0x13a00ec0070061 0x1c0b44023800e 0x5e00380168053 0x32003c0070011) (w 0x740058011002e 0x74407881aa8013 0x16400c80088017 0x5241f4400980aa)) (q (w 0x1e2006c00107da 0x7cc1a383350036 0x87410d80f5072a 0x11e422f82370042) (w 0x54c0cb80a7004a 0xb4c00483d903c2 0xf8c0098259002a 0x41f583ed07de))) (q (q (w 0xaea006c00f001a 0x67c1fc814701a2 0xe9c1bf83d103a2 0x2941c683910652) (w 0x78423c8141046e 0xd941f283e704b2 0x3c00682df0002 0x48c148810a8023)) (q (w 0xfcc1b0801f078a 0x65c151821d03e6 0x29c0058061000a 0xb4c0f08077056e) (w 0xfa41f18259002a 0xb7c00083eb07da 0x11c0078011001a 0x1c1698022801b))))) (q (q (w 0x1e1f783e30012 0x18c1f1831b02a9 0x3c000800707de 0xf62003c107001a) (w 0xf8c1f680290006 0x3408380070002 0x5cc1d6804c8007 0x140ad847b0706)) (w 0xfb412c800b03c2 0x3c001800107d6 0x4e 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2713192 : (runProg 5 (evenMask 217) (s2713192,get4 s2713192 0) p2713192).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h11 h16 h28 h36 h44 h47 h52 h56 h58 h59 h64 h79 h92 h106 h108 h120 h122 h188
  have u11 := negOk (f:=f) (i:=11) (fun eq => h11 ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have u15 := (R (R (R Z3977 u56 56) u79 79) u120 120)
  have u17 := (R (R Z4009 u56 56) u120 120)
  have u81 := (R (R Z4010 u56 56) u120 120)
  have u33 := (R (R Z4095 u56 56) u120 120)
  have u97 := (R (R Z4096 u56 56) u120 120)
  have u53 := (R (R Z4154 u56 56) u120 120)
  have u117 := (R (R Z4155 u56 56) u120 120)
  have u124 := (R (R (R Z4162 u56 56) u60 60) u120 120)
  have u107 := (R u124 (R u108 (R u106 Z2252 106) 108) 124)
  have u112 := (R u124 (R u108 (R u106 Z2261 106) 108) 124)
  have u76 := (R u124 (R u108 (R u106 Z2265 106) 108) 124)
  have u12 := (R (R (R Z3936 u56 56) u76 76) u120 120)
  have u43 := (R (R (R Z4129 u56 56) u107 107) u120 120)
  have u48 := (R (R (R Z4137 u56 56) u112 112) u120 120)
  have good : Claims4 f s2713192 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u101 Z1932 101),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z897,Z2644,Z897,Z897⟩,⟨Z1180,Z3211,Z1180,Z1180⟩,⟨Z1533,Z3663,Z1533,Z1533⟩⟩,⟨⟨(R u65 Z117 65),(R u57 (R u43 Z2076 43) 57),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z944,Z2823,Z944,Z944⟩,⟨(R u57 Z1248 57),Z3322,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z1560,Z3762,Z1560,Z1560⟩⟩,⟨⟨Z287,(R u48 Z2344 48),Z287,Z287⟩,⟨(R Z1010 u28 28),(R u121 Z2938 121),(R Z1010 u28 28),(R Z1010 u28 28)⟩,⟨(R Z1339 u122 122),Z3437,(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),Z3866,(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩⟩,⟨⟨Z491,(R (R Z2565 u52 52) u58 58),Z491,Z491⟩,⟨(R u85 Z1103 85),(R u57 Z3117 57),(R u85 Z1103 85),(R u85 Z1103 85)⟩,⟨(R u85 Z1475 85),Z3551,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨(R u43 (R u36 Z1773 36) 43),Z4050,(R u43 (R u36 Z1773 36) 43),(R u43 (R u36 Z1773 36) 43)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u101 Z1941 101),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z922,(R u124 Z2682 124),Z922,Z922⟩,⟨Z1199,Z3246,Z1199,Z1199⟩,⟨Z1539,Z3670,Z1539,Z1539⟩⟩,⟨⟨(R u65 Z129 65),(R u106 Z2152 106),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z959 u17 17),Z2849,(R Z959 u17 17),(R Z959 u17 17)⟩,⟨(R u121 Z1271 121),Z3328,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z1571,Z3782,Z1571,Z1571⟩⟩,⟨⟨Z402,(R u106 Z2372 106),Z402,Z402⟩,⟨(R Z1037 u92 92),(R u121 Z2943 121),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨(R (R Z1363 u28 28) u59 59),Z3501,(R (R Z1363 u28 28) u59 59),(R (R Z1363 u28 28) u59 59)⟩,⟨(R Z1653 u92 92),Z3875,(R Z1653 u92 92),(R Z1653 u92 92)⟩⟩,⟨⟨(R u106 Z505 106),(R Z2589 u122 122),(R u106 Z505 106),(R u106 Z505 106)⟩,⟨(R u85 Z1108 85),(R u121 Z3143 121),(R u85 Z1108 85),(R u85 Z1108 85)⟩,⟨Z1503,Z3574,Z1503,Z1503⟩,⟨(R u36 Z1819 36),(R (R Z4075 u56 56) u120 120),(R u36 Z1819 36),(R u36 Z1819 36)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u101 Z1996 101),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z927,Z2771,Z927,Z927⟩,⟨Z1219,Z3259,Z1219,Z1219⟩,⟨Z1544,Z3721,Z1544,Z1544⟩⟩,⟨⟨(R u12 Z149 12),(R (R (R (R u43 Z2191 43) u44 44) u47 47) u59 59),(R u12 Z149 12),(R u12 Z149 12)⟩,⟨Z970,(R u57 Z2924 57),Z970,Z970⟩,⟨Z1288,Z3339,Z1288,Z1288⟩,⟨Z1586,Z3820,Z1586,Z1586⟩⟩,⟨⟨(R u65 Z434 65),(R u48 (R (R (R Z2457 u16 16) u44 44) u47 47) 48),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u124 (R u121 Z3027 121) 124),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨(R Z1388 u92 92),Z3512,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u36 Z1724 36),Z3885,(R u36 Z1724 36),(R u36 Z1724 36)⟩⟩,⟨⟨(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),Z2613,(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44)⟩,⟨(R u21 Z1131 21),(R (R Z3180 u58 58) u64 64),(R u21 Z1131 21),(R u21 Z1131 21)⟩,⟨Z1513,Z3613,Z1513,Z1513⟩,⟨(R (R (R u36 Z1844 36) u44 44) u52 52),(R (R Z4164 u56 56) u120 120),(R (R (R u36 Z1844 36) u44 44) u52 52),(R (R (R u36 Z1844 36) u44 44) u52 52)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u48 (R u36 Z2016 36) 48),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z932 u81 81),Z2798,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R Z1230 u120 120),(R u124 Z3297 124),(R Z1230 u120 120),(R Z1230 u120 120)⟩,⟨Z1554,Z3756,Z1554,Z1554⟩⟩,⟨⟨(R u36 (R u12 Z159 12) 36),Z2329,(R u36 (R u12 Z159 12) 36),(R u36 (R u12 Z159 12) 36)⟩,⟨Z980,(R u57 Z2928 57),Z980,Z980⟩,⟨(R (R Z1314 u28 28) u58 58),Z3432,(R (R Z1314 u28 28) u58 58),(R (R Z1314 u28 28) u58 58)⟩,⟨(R Z1603 u79 79),Z3835,(R Z1603 u79 79),(R Z1603 u79 79)⟩⟩,⟨⟨(R u12 Z470 12),(R u57 Z2490 57),(R u12 Z470 12),(R u12 Z470 12)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u121 Z3040 121),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨(R Z1392 u92 92),Z3524,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u106 Z1758 106),(R (R Z3957 u56 56) u120 120),(R u106 Z1758 106),(R u106 Z1758 106)⟩⟩,⟨⟨(R (R (R u15 (R Z749 u11 11) 15) u16 16) u47 47),Z2636,(R (R (R u15 (R Z749 u11 11) 15) u16 16) u47 47),(R (R (R u15 (R Z749 u11 11) 15) u16 16) u47 47)⟩,⟨(R u85 Z1157 85),(R Z3206 u122 122),(R u85 Z1157 85),(R u85 Z1157 85)⟩,⟨Z1518,Z3619,Z1518,Z1518⟩,(R u101 Z1895 101)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u101 Z1934 101),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨Z898,Z2645,Z898,Z898⟩,⟨Z1182,(R (R (R Z3232 u47 47) u59 59) u64 64),Z1182,Z1182⟩,⟨Z1536,Z3665,Z1536,Z1536⟩⟩,⟨⟨(R u65 Z118 65),(R u57 (R u43 Z2080 43) 57),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z945,Z2824,Z945,Z945⟩,⟨(R u57 Z1251 57),Z3323,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z1562,Z3763,Z1562,Z1562⟩⟩,⟨⟨(R Z323 u5 5),(R u48 Z2345 48),(R Z323 u5 5),(R Z323 u5 5)⟩,⟨(R (R Z1013 u28 28) u52 52),(R u121 Z2939 121),(R (R Z1013 u28 28) u52 52),(R (R Z1013 u28 28) u52 52)⟩,⟨(R (R Z1340 u92 92) u122 122),Z3439,(R (R Z1340 u92 92) u122 122),(R (R Z1340 u92 92) u122 122)⟩,⟨(R (R (R Z1632 u16 16) u28 28) u64 64),Z3868,(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R (R Z1632 u16 16) u28 28) u64 64)⟩⟩,⟨⟨(R u106 Z495 106),Z2583,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨(R u85 Z1104 85),(R u57 Z3118 57),(R u85 Z1104 85),(R u85 Z1104 85)⟩,⟨(R u85 Z1482 85),Z3564,(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨(R u43 (R u36 Z1774 36) 43),(R (R Z4061 u56 56) u120 120),(R u43 (R u36 Z1774 36) 43),(R u43 (R u36 Z1774 36) 43)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u37 Z1961 37),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨Z923,(R u124 Z2688 124),Z923,Z923⟩,⟨(R Z1205 u56 56),Z3247,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z1540,Z3716,Z1540,Z1540⟩⟩,⟨⟨(R u65 Z130 65),(R u108 (R u106 Z2156 106) 108),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z962 u17 17),Z2850,(R Z962 u17 17),(R Z962 u17 17)⟩,⟨(R u121 Z1274 121),Z3333,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u15 Z1572 15),Z3784,(R u15 Z1572 15),(R u15 Z1572 15)⟩⟩,⟨⟨Z403,(R u106 Z2374 106),Z403,Z403⟩,⟨(R Z1039 u92 92),(R u121 Z2944 121),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨(R (R (R Z1364 u11 11) u28 28) u59 59),Z3505,(R (R (R Z1364 u11 11) u28 28) u59 59),(R (R (R Z1364 u11 11) u28 28) u59 59)⟩,⟨(R Z1654 u92 92),Z3880,(R Z1654 u92 92),(R Z1654 u92 92)⟩⟩,⟨⟨(R (R (R Z560 u76 76) u79 79) u107 107),(R Z2591 u122 122),(R (R (R Z560 u76 76) u79 79) u107 107),(R (R (R Z560 u76 76) u79 79) u107 107)⟩,⟨(R u85 Z1109 85),(R Z3155 u117 117),(R u85 Z1109 85),(R u85 Z1109 85)⟩,⟨Z1504,Z3575,Z1504,Z1504⟩,⟨(R u36 Z1825 36),(R (R Z4144 u56 56) u120 120),(R u36 Z1825 36),(R u36 Z1825 36)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u101 Z1998 101),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z928,Z2773,Z928,Z928⟩,⟨Z1220,Z3260,Z1220,Z1220⟩,⟨Z1545,Z3722,Z1545,Z1545⟩⟩,⟨⟨(R u36 (R u12 Z150 12) 36),(R (R (R (R u43 (R Z2193 u11 11) 43) u44 44) u47 47) u59 59),(R u36 (R u12 Z150 12) 36),(R u36 (R u12 Z150 12) 36)⟩,⟨Z971,(R u57 Z2925 57),Z971,Z971⟩,⟨(R (R Z1310 u28 28) u58 58),Z3341,(R (R Z1310 u28 28) u58 58),(R (R Z1310 u28 28) u58 58)⟩,⟨Z1592,Z3821,Z1592,Z1592⟩⟩,⟨⟨Z459,(R (R u48 (R (R (R Z2458 u16 16) u44 44) u47 47) 48) u64 64),Z459,Z459⟩,⟨(R u85 Z1060 85),(R u124 (R u121 Z3029 121) 124),(R u85 Z1060 85),(R u85 Z1060 85)⟩,⟨(R Z1389 u92 92),Z3517,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u36 Z1728 36),Z3886,(R u36 Z1728 36),(R u36 Z1728 36)⟩⟩,⟨⟨Z671,(R (R Z2615 u52 52) u59 59),Z671,Z671⟩,⟨(R u21 Z1140 21),(R (R Z3181 u58 58) u64 64),(R u21 Z1140 21),(R u21 Z1140 21)⟩,⟨Z1514,Z3614,Z1514,Z1514⟩,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u48 (R u36 Z2022 36) 48),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z934 u81 81),(R (R Z2802 u117 117) u120 120),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1235,(R u124 Z3303 124),Z1235,Z1235⟩,⟨Z1557,Z3758,Z1557,Z1557⟩⟩,⟨⟨(R u36 (R u12 Z161 12) 36),(R u48 Z2332 48),(R u36 (R u12 Z161 12) 36),(R u36 (R u12 Z161 12) 36)⟩,⟨Z982,(R (R (R u57 Z2929 57) u58 58) u59 59),Z982,Z982⟩,⟨(R (R Z1336 u92 92) u122 122),Z3433,(R (R Z1336 u92 92) u122 122),(R (R Z1336 u92 92) u122 122)⟩,⟨Z1606,Z3840,Z1606,Z1606⟩⟩,⟨⟨(R u12 Z471 12),(R u121 Z2516 121),(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R u21 Z1077 21),(R u124 (R u108 Z3095 108) 124),(R u21 Z1077 21),(R u21 Z1077 21)⟩,⟨Z1393,Z3525,Z1393,Z1393⟩,⟨(R (R Z1761 u97 97) u100 100),(R (R Z4030 u56 56) u120 120),(R (R Z1761 u97 97) u100 100),(R (R Z1761 u97 97) u100 100)⟩⟩,⟨⟨Z817,Z2641,Z817,Z817⟩,⟨(R u85 Z1167 85),(R Z3207 u122 122),(R u85 Z1167 85),(R u85 Z1167 85)⟩,⟨Z1527,Z3620,Z1527,Z1527⟩,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u101 Z1937 101),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z899,(R u124 Z2675 124),Z899,Z899⟩,⟨Z1187,(R (R (R Z3234 u47 47) u59 59) u64 64),Z1187,Z1187⟩,⟨Z1537,Z3666,Z1537,Z1537⟩⟩,⟨⟨(R u65 Z126 65),(R u121 (R u106 Z2096 106) 121),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z956,(R (R Z2829 u53 53) u56 56),Z956,Z956⟩,⟨(R u121 Z1265 121),Z3325,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u15 Z1563 15),Z3764,(R u15 Z1563 15),(R u15 Z1563 15)⟩⟩,⟨⟨Z332,(R Z2354 u42 42),Z332,Z332⟩,⟨(R (R Z1015 u28 28) u52 52),(R u121 Z2941 121),(R (R Z1015 u28 28) u52 52),(R (R Z1015 u28 28) u52 52)⟩,⟨Z1341,Z3465,Z1341,Z1341⟩,⟨Z1641,Z3873,Z1641,Z1641⟩⟩,⟨⟨Z502,Z2586,Z502,Z502⟩,⟨(R u85 Z1106 85),(R u121 Z3132 121),(R u85 Z1106 85),(R u85 Z1106 85)⟩,⟨Z1500,Z3569,Z1500,Z1500⟩,⟨(R u43 Z1782 43),Z4071,(R u43 Z1782 43),(R u43 Z1782 43)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u37 Z1970 37),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z924,(R (R Z2696 u100 100) u120 120),Z924,Z924⟩,⟨Z1213,Z3252,Z1213,Z1213⟩,⟨Z1542,Z3718,Z1542,Z1542⟩⟩,⟨⟨Z141,(R u108 (R u106 Z2158 106) 108),Z141,Z141⟩,⟨Z967,Z2851,Z967,Z967⟩,⟨(R u121 Z1277 121),Z3335,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z1580,Z3789,Z1580,Z1580⟩⟩,⟨⟨Z405,(R Z2379 u112 112),Z405,Z405⟩,⟨(R Z1040 u92 92),(R (R u121 Z2945 121) u122 122),(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨(R (R (R Z1365 u11 11) u28 28) u59 59),Z3506,(R (R (R Z1365 u11 11) u28 28) u59 59),(R (R (R Z1365 u11 11) u28 28) u59 59)⟩,⟨(R Z1655 u92 92),Z3881,(R Z1655 u92 92),(R Z1655 u92 92)⟩⟩,⟨⟨(R (R (R (R u12 (R Z588 u11 11) 12) u16 16) u28 28) u44 44),(R Z2593 u122 122),(R (R (R (R u12 (R Z588 u11 11) 12) u16 16) u28 28) u44 44),(R (R (R (R u12 (R Z588 u11 11) 12) u16 16) u28 28) u44 44)⟩,⟨(R u85 Z1111 85),Z3158,(R u85 Z1111 85),(R u85 Z1111 85)⟩,⟨Z1507,Z3578,Z1507,Z1507⟩,⟨(R (R (R u36 Z1842 36) u44 44) u52 52),(R (R Z4150 u56 56) u120 120),(R (R (R u36 Z1842 36) u44 44) u52 52),(R (R (R u36 Z1842 36) u44 44) u52 52)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u101 Z2000 101),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z929,(R (R Z2777 u53 53) u56 56),Z929,Z929⟩,⟨Z1222,(R u124 Z3291 124),Z1222,Z1222⟩,⟨Z1546,Z3724,Z1546,Z1546⟩⟩,⟨⟨(R u12 Z155 12),(R (R (R u43 (R Z2194 u11 11) 43) u44 44) u59 59),(R u12 Z155 12),(R u12 Z155 12)⟩,⟨Z972,(R u57 Z2926 57),Z972,Z972⟩,⟨(R (R Z1311 u28 28) u58 58),Z3390,(R (R Z1311 u28 28) u58 58),(R (R Z1311 u28 28) u58 58)⟩,⟨Z1597,Z3823,Z1597,Z1597⟩⟩,⟨⟨(R u12 Z460 12),(R (R u48 (R (R (R Z2460 u16 16) u44 44) u47 47) 48) u64 64),(R u12 Z460 12),(R u12 Z460 12)⟩,⟨(R u85 Z1062 85),(R u121 Z3036 121),(R u85 Z1062 85),(R u85 Z1062 85)⟩,⟨(R Z1390 u92 92),Z3519,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u106 Z1755 106),Z3900,(R u106 Z1755 106),(R u106 Z1755 106)⟩⟩,⟨⟨Z690,(R (R Z2618 u52 52) u59 59),Z690,Z690⟩,⟨(R u21 Z1142 21),(R (R Z3184 u58 58) u64 64),(R u21 Z1142 21),(R u21 Z1142 21)⟩,⟨Z1515,Z3616,Z1515,Z1515⟩,(R u101 Z1889 101)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u48 (R u36 Z2029 36) 48),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z936,(R (R Z2803 u117 117) u120 120),Z936,Z936⟩,⟨(R u57 Z1239 57),(R (R Z3314 u112 112) u120 120),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z1558,Z3759,Z1558,Z1558⟩⟩,⟨⟨Z179,(R u48 Z2333 48),Z179,Z179⟩,⟨(R Z983 u81 81),(R u121 Z2936 121),(R Z983 u81 81),(R Z983 u81 81)⟩,⟨(R (R Z1337 u92 92) u122 122),Z3434,(R (R Z1337 u92 92) u122 122),(R (R Z1337 u92 92) u122 122)⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),Z3854,(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩⟩,⟨⟨(R u12 Z473 12),(R (R Z2562 u52 52) u58 58),(R u12 Z473 12),(R u12 Z473 12)⟩,⟨(R u21 Z1078 21),(R u124 (R (R Z3100 u92 92) u122 122) 124),(R u21 Z1078 21),(R u21 Z1078 21)⟩,⟨Z1447,Z3545,Z1447,Z1447⟩,⟨Z1765,Z4035,Z1765,Z1765⟩⟩,⟨⟨Z883,Z2642,Z883,Z883⟩,⟨(R u85 Z1168 85),(R Z3209 u122 122),(R u85 Z1168 85),(R u85 Z1168 85)⟩,⟨Z1529,Z3654,Z1529,Z1529⟩,(R u37 Z1907 37)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u101 Z1938 101),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z920,Z2677,Z920,Z920⟩,⟨Z1193,(R (R (R Z3236 u47 47) u59 59) u64 64),Z1193,Z1193⟩,⟨Z1538,Z3668,Z1538,Z1538⟩⟩,⟨⟨(R u65 Z128 65),(R u121 (R u106 Z2100 106) 121),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z957 u17 17),(R (R Z2830 u53 53) u56 56),(R Z957 u17 17),(R Z957 u17 17)⟩,⟨(R u121 Z1268 121),Z3327,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u15 Z1569 15),Z3776,(R u15 Z1569 15),(R u15 Z1569 15)⟩⟩,⟨⟨(R (R Z352 u69 69) u79 79),(R u106 Z2361 106),(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,⟨(R Z1036 u92 92),(R u121 Z2942 121),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z1352,Z3467,Z1352,Z1352⟩,⟨Z1642,Z3874,Z1642,Z1642⟩⟩,⟨⟨(R u106 Z504 106),(R Z2588 u122 122),(R u106 Z504 106),(R u106 Z504 106)⟩,⟨(R u85 Z1107 85),(R u121 Z3138 121),(R u85 Z1107 85),(R u85 Z1107 85)⟩,⟨Z1501,Z3572,Z1501,Z1501⟩,⟨(R (R (R Z1813 u97 97) u100 100) u107 107),Z4072,(R (R (R Z1813 u97 97) u100 100) u107 107),(R (R (R Z1813 u97 97) u100 100) u107 107)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u101 Z1987 101),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z925,Z2770,Z925,Z925⟩,⟨Z1216,Z3258,Z1216,Z1216⟩,⟨Z1543,Z3719,Z1543,Z1543⟩⟩,⟨⟨(R u12 Z146 12),(R (R u106 Z2168 106) u122 122),(R u12 Z146 12),(R u12 Z146 12)⟩,⟨Z969,(R (R Z2856 u117 117) u120 120),Z969,Z969⟩,⟨(R Z1282 u81 81),Z3337,(R Z1282 u81 81),(R Z1282 u81 81)⟩,⟨Z1584,Z3817,Z1584,Z1584⟩⟩,⟨⟨(R u1 Z411 1),(R (R (R Z2430 u79 79) u107 107) u112 112),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R Z1041 u92 92),(R u124 (R u121 Z3026 121) 124),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨(R (R (R Z1366 u11 11) u28 28) u59 59),Z3510,(R (R (R Z1366 u11 11) u28 28) u59 59),(R (R (R Z1366 u11 11) u28 28) u59 59)⟩,⟨(R Z1658 u92 92),Z3883,(R Z1658 u92 92),(R Z1658 u92 92)⟩⟩,⟨⟨(R (R (R (R u12 (R Z590 u11 11) 12) u16 16) u28 28) u44 44),Z2594,(R (R (R (R u12 (R Z590 u11 11) 12) u16 16) u28 28) u44 44),(R (R (R (R u12 (R Z590 u11 11) 12) u16 16) u28 28) u44 44)⟩,⟨(R u21 Z1130 21),(R (R Z3179 u58 58) u64 64),(R u21 Z1130 21),(R u21 Z1130 21)⟩,⟨Z1511,Z3579,Z1511,Z1511⟩,⟨(R (R (R u36 Z1843 36) u44 44) u52 52),(R (R Z4163 u56 56) u120 120),(R (R (R u36 Z1843 36) u44 44) u52 52),(R (R (R u36 Z1843 36) u44 44) u52 52)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z2011,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z930 u81 81),Z2797,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z1225,Z3294,Z1225,Z1225⟩,⟨Z1553,Z3746,Z1553,Z1553⟩⟩,⟨⟨(R u36 (R u12 Z156 12) 36),(R (R (R (R u43 (R Z2195 u11 11) 43) u44 44) u47 47) u59 59),(R u36 (R u12 Z156 12) 36),(R u36 (R u12 Z156 12) 36)⟩,⟨Z979,(R u57 Z2927 57),Z979,Z979⟩,⟨(R (R Z1312 u28 28) u58 58),Z3417,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R Z1600 u79 79),Z3830,(R Z1600 u79 79),(R Z1600 u79 79)⟩⟩,⟨⟨(R u12 Z462 12),(R (R u48 (R (R Z2461 u16 16) u44 44) 48) u64 64),(R u12 Z462 12),(R u12 Z462 12)⟩,⟨(R u85 Z1066 85),(R u121 Z3038 121),(R u85 Z1066 85),(R u85 Z1066 85)⟩,⟨(R Z1391 u92 92),Z3521,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z1757,(R (R Z3914 u56 56) u120 120),Z1757,Z1757⟩⟩,⟨⟨(R (R (R u15 (R Z747 u11 11) 15) u16 16) u47 47),Z2630,(R (R (R u15 (R Z747 u11 11) 15) u16 16) u47 47),(R (R (R u15 (R Z747 u11 11) 15) u16 16) u47 47)⟩,⟨(R u21 Z1144 21),(R Z3205 u122 122),(R u21 Z1144 21),(R u21 Z1144 21)⟩,⟨Z1516,Z3618,Z1516,Z1516⟩,(R u101 Z1891 101)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R (R Z2058 u100 100) u112 112) u120 120),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z941,Z2806,Z941,Z941⟩,⟨(R u57 Z1242 57),Z3321,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u15 Z1559 15),Z3760,(R u15 Z1559 15),(R u15 Z1559 15)⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),(R u48 Z2343 48),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z989,(R u121 Z2937 121),Z989,Z989⟩,⟨(R (R Z1338 u92 92) u122 122),Z3436,(R (R Z1338 u92 92) u122 122),(R (R Z1338 u92 92) u122 122)⟩,⟨(R (R Z1630 u16 16) u64 64),Z3861,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩⟩,⟨⟨(R Z484 u42 42),(R (R Z2563 u52 52) u58 58),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨(R u21 Z1080 21),(R u57 Z3106 57),(R u21 Z1080 21),(R u21 Z1080 21)⟩,⟨(R u21 Z1449 21),Z3546,(R u21 Z1449 21),(R u21 Z1449 21)⟩,⟨(R u43 (R u36 Z1770 36) 43),(R (R Z4046 u56 56) u120 120),(R u43 (R u36 Z1770 36) 43),(R u43 (R u36 Z1770 36) 43)⟩⟩,⟨⟨Z894,Z2643,Z894,Z894⟩,⟨(R u85 Z1170 85),(R Z3210 u122 122),(R u85 Z1170 85),(R u85 Z1170 85)⟩,⟨Z1532,Z3656,Z1532,Z1532⟩,(R u37 Z1910 37)⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2713192 ok2713192)
