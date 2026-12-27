import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1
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
private def s2507701 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 15033171998) (lf 57349) (lf 57349)) (lf 1384489) (lf 1794253) (lf 139104396091597)) (node (node (lf 40134926016521) (lf 15301640259) (lf 40134926016521) (lf 40134926016521)) (lf 12819226767) (lf 123709085556881) (lf 2023639)) (node (lf 86321931657349) (lf 16711622825) (lf 123709890977949) (lf 3244303)) (node (lf 6509813789) (lf 1728707) (lf 1892455) (lf 3252619))) (node (node (node (lf 1335443) (lf 13422362659) (lf 1335443) (lf 1335443)) (lf 8560118005452542083208) (lf 14832738501) (lf 7449927727)) (node (node (lf 110511187435657) (lf 13422649416) (lf 110511187435657) (lf 110511187435657)) (lf 97318524493969) (lf 14698569875) (lf 16846119099)) (node (lf 47830836371463) (lf 12550824091) (lf 6510338139) (lf 3227943)) (node (lf 10625756948515482959888) (lf 8412634141899923931268) (lf 132506789404901) (lf 126453501706256))) (node (node (node (lf 13221601413) (lf 16644333688) (lf 13221601413) (lf 13221601413)) (lf 3288703013) (lf 4058707078566841466894) (lf 132507191877809)) (node (node (lf 44533509398537) (lf 15772418144) (lf 44533509398537) (lf 44533509398537)) (lf 1532083) (lf 51682885550102) (lf 1153060609606910140)) (node (lf 13745371906056) (lf 68723570745373) (lf 122610177982670) (lf 3211591)) (node (lf 55528088969221) (lf 118210990497927) (lf 136905372803273) (lf 125354526933016))) (node (node (node (lf 10134610055) (lf 13087703092) (lf 10134610055) (lf 10134610055)) (lf 15906218125) (lf 62128917192777) (lf 2056439)) (node (node (lf 12013723795) (lf 16108052592) (lf 12013723795) (lf 12013723795)) (lf 846776247694688404) (lf 16846151899) (lf 141304157569248)) (node (lf 6241361941) (lf 516127) (lf 8634112179769926238370) (lf 3342685)) (node (lf 1368103) (lf 128107132035271) (lf 2056427) (lf 123155772080156)))) (node (node (node (node (lf 155655) (lf 1925150) (lf 155655) (lf 155655)) (lf 26940786647049) (lf 1053962173398220994) (lf 139104127590573)) (node (node (lf 84122371432583) (lf 1925187) (lf 84122371432583) (lf 84122371432583)) (lf 1450033) (lf 132506252353681) (lf 1153058410315186360)) (node (lf 10268876933) (lf 136901614280857) (lf 15101305037) (lf 3211543)) (node (lf 6509813777) (lf 55530236715013) (lf 56631426072614) (lf 85771570872336))) (node (node (node (lf 1409359877) (lf 15033172003) (lf 1409359877) (lf 1409359877)) (lf 483373) (lf 14832738445) (lf 132507191861423)) (node (node (lf 7379382255801213173892) (lf 138551887888456) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 132503030833321) (lf 14765670596) (lf 68726792364093)) (node (lf 118207768879251) (lf 4094124085) (lf 6510338127) (lf 3195179)) (node (lf 417827) (lf 56630687899719) (lf 136905372803303) (lf 138548129792016))) (node (node (node (lf 7231862348606289805445) (lf 13087604776) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 7315234853) (lf 14966972615) (lf 9445818464107210014896)) (node (node (lf 936845489248256140) (lf 126459138850916) (lf 936845489248256140) (lf 936845489248256140)) (lf 29140480991253) (lf 1108007568553951382) (lf 8255168575)) (node (lf 101165338640532) (lf 103915996946589) (lf 53332622934096) (lf 3162443)) (node (lf 88255274378863047984037892) (lf 127007486173319) (lf 9150666052579048063144) (lf 131951596797976))) (node (node (node (lf 13355901063) (lf 125356405981236) (lf 13355901063) (lf 13355901063)) (lf 7449485359) (lf 101553310987325458780586000) (lf 2056419)) (node (node (lf 29138736029715) (lf 16913358972) (lf 29138736029715) (lf 29138736029715)) (lf 12416508055) (lf 1810525) (lf 3187075)) (node (lf 990878240020267148) (lf 4228358193) (lf 59380406698020) (lf 3318163)) (node (lf 10847144904496058220550) (lf 936859236700815496) (lf 62129722662957) (lf 15771861020)))) (node (node (node (node (lf 9518817198302440767492) (lf 11274616867) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 26391030824968) (lf 7315529805) (lf 9298226494919463764140)) (node (node (lf 110511187370119) (lf 16107724912) (lf 110511187370119) (lf 110511187370119)) (lf 3288703017) (lf 1728595) (lf 2056315)) (node (lf 12147990677) (lf 4094124083) (lf 139103322218653) (lf 3162395)) (node (lf 6509797401) (lf 125907840344261) (lf 127008828350631) (lf 92368640737296))) (node (node (node (lf 4630683653) (lf 15435874339) (lf 4630683653) (lf 4630683653)) (lf 1417379) (lf 5436465223) (lf 1974385)) (node (node (lf 112710479126669) (lf 14362173526) (lf 112710479126669) (lf 112710479126669)) (lf 1080961229026328744) (lf 14765555860) (lf 68726725247036)) (node (lf 14429642899) (lf 4094074925) (lf 6376087583) (lf 3309873)) (node (lf 1466531) (lf 47834057990151) (lf 136904835915945) (lf 10939990040))) (node (node (node (lf 4764803079) (lf 125355600674856) (lf 4764803079) (lf 4764803079)) (lf 12685025453) (lf 14966972559) (lf 9445818463007429755056)) (node (node (lf 1543675923) (lf 136354743648356) (lf 1543675923) (lf 1543675923)) (lf 29140413874196) (lf 6376104027) (lf 8188051518)) (node (lf 10404224882845128286226) (lf 851282596235411612) (lf 123709958095056) (lf 3293515)) (node (lf 125906229469349) (lf 8486466157489704943750) (lf 9150666052578913616040) (lf 10469269532))) (node (node (node (lf 22541666164743) (lf 136351522422836) (lf 22541666164743) (lf 22541666164743)) (lf 4058562945784431820814) (lf 132505178595529) (lf 1859763)) (node (lf 29139004465157) (lf 1107989974287270038) (lf 68725987057693) (lf 3260675)) (node (lf 990895282651824268) (lf 4161241136) (lf 130307766132901) (lf 3260781)) (node (lf 127005338443943) (lf 1044949476249731208) (lf 68726792429645) (lf 286750)))) (node (node (node (node (lf 1597573) (lf 548899) (lf 1597573) (lf 1597573)) (lf 128105521225897) (lf 14027432133) (lf 62129856897071)) (node (node (lf 92919001325701) (lf 117661166649416) (lf 92919001325701) (lf 92919001325701)) (lf 7583703081) (lf 1794259) (lf 1007707)) (node (lf 47830433718291) (lf 12685107355) (lf 139103053652125) (lf 3178789)) (node (lf 204817) (lf 15369609413) (lf 8781695141208057757862) (lf 109960827043856))) (node (node (node (lf 11074084997) (lf 1335403) (lf 11074084997) (lf 11074084997)) (lf 1925295) (lf 7449731143) (lf 62129789829168)) (node (node (lf 113809185431687) (lf 138552827412566) (lf 113809185431687) (lf 113809185431687)) (lf 11289668610479358230546) (lf 52232641372183) (lf 141304224653533)) (node (lf 1677910037) (lf 8389107741) (lf 105784551419033653416149022) (lf 3227973)) (node (lf 24741763391493) (lf 118211393167559) (lf 132506789388457) (lf 13087473688))) (node (node (node (lf 2582715319200744800263) (lf 131952670539816) (lf 2582715319200744800263) (lf 2582715319200744800263)) (lf 11611185293) (lf 62127843434569) (lf 811091)) (node (node (lf 10134659219) (lf 131956831289446) (lf 10134659219) (lf 10134659219)) (lf 101716973625493) (lf 4501428942933745877018) (lf 141304224686305)) (node (lf 119859250954395) (lf 4228341791) (lf 140752589652176) (lf 3293521)) (node (lf 125906229436549) (lf 43985364631620) (lf 1007723) (lf 10469531676))) (node (node (node (lf 40133852209157) (lf 14362001475) (lf 40133852209157) (lf 40133852209157)) (lf 16040468655) (lf 132505178595473) (lf 16712130775)) (node (lf 10268876947) (lf 12416622761) (lf 12839492372788972978204) (lf 3350935)) (node (lf 6375596047) (lf 680003) (lf 1062977070778040484) (lf 3244399)) (node (lf 15503581351) (lf 876635) (lf 110016824868412175078228012) (lf 548894))))) (node (node (node (node (node (lf 155653) (lf 15301640222) (lf 155653) (lf 155653)) (lf 26940786663461) (lf 1695939) (lf 139104396091565)) (node (node (lf 40134926082057) (lf 15302418532) (lf 40134926082057) (lf 40134926082057)) (lf 16040583343) (lf 132506252353737) (lf 2039929)) (node (lf 99516339658901) (lf 16711622809) (lf 16980353243) (lf 3178773)) (node (lf 253977) (lf 1859779) (lf 61029808136231) (lf 3187075))) (node (node (node (lf 1597587) (lf 13423108168) (lf 1597587) (lf 1597587)) (lf 8560118009301034123400) (lf 15906480325) (lf 110620845065368920025317422)) (node (node (lf 110512261177481) (lf 15772221512) (lf 110512261177481) (lf 110512261177481)) (lf 132503030849705) (lf 14832787605) (lf 1135045110511911098)) (node (lf 10256524826167014998022) (lf 16845856923) (lf 53332690001999) (lf 3309863)) (node (lf 1335331) (lf 1630279) (lf 136904835916005) (lf 15771762704))) (node (node (node (lf 11074183301) (lf 16912449571) (lf 11074183301) (lf 11074183301)) (lf 4094042157) (lf 14027448519) (lf 141303419347153)) (node (node (lf 792713258540826760) (lf 131956428636256) (lf 792713258540826760) (lf 792713258540826760)) (lf 1466515) (lf 135804653068487) (lf 1153060609606779068)) (node (lf 84122774184073) (lf 103916399665309) (lf 1843297) (lf 3227975)) (node (lf 29140078338053) (lf 127007083520135) (lf 136905372803241) (lf 126454038577176))) (node (node (node (lf 11208351879) (lf 109963242962996) (lf 11208351879) (lf 11208351879)) (lf 1433647) (lf 53331750363153) (lf 2023651)) (node (node (lf 14161207443) (lf 16643981419) (lf 14161207443) (lf 14161207443)) (lf 846777897163456660) (lf 14967070875) (lf 141303889133792)) (node (lf 3394471141484863324172) (lf 4228341791) (lf 1876069) (lf 3211615)) (node (lf 56628003282983) (lf 114912455614601) (lf 1941613) (lf 125354795368476)))) (node (node (node (node (lf 286727) (lf 16107044894) (lf 286727) (lf 286727)) (lf 26391030841380) (lf 1679437) (lf 130307497500845)) (node (node (lf 92918464454791) (lf 1597547) (lf 92918464454791) (lf 92918464454791)) (lf 3288719401) (lf 8265082710607389065360) (lf 140754200477880)) (node (lf 12147957909) (lf 136901614182553) (lf 16980386013) (lf 3277079)) (node (lf 794655) (lf 11953832472922519257092) (lf 60480052314150) (lf 9663922192))) (node (node (node (lf 2483101701) (lf 15033720928) (lf 2483101701) (lf 2483101701)) (lf 876591) (lf 15906480269) (lf 131407143362735)) (node (node (lf 7379454317793297612932) (lf 123159664394326) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 132503030833297) (lf 14765670548) (lf 68727664902236)) (node (lf 10268893319) (lf 8389107771) (lf 6510338079) (lf 3244331)) (node (lf 811043) (lf 47833655336967) (lf 132506789404873) (lf 85772107743256))) (node (node (node (lf 1105927) (lf 109962437656616) (lf 1105927) (lf 1105927)) (lf 7315365933) (lf 16040714439) (lf 8892402629997261095088)) (node (node (lf 936845489248256136) (lf 15301697636) (lf 936845489248256136) (lf 936845489248256136)) (lf 33538661720085) (lf 1108003719927611542) (lf 7449862207)) (node (lf 828746454143238280) (lf 139100905971885) (lf 141302345490653) (lf 3195211)) (node (lf 99517413531813) (lf 127008023044231) (lf 8855486620552901755048) (lf 136349643374616))) (node (node (node (lf 13356032135) (lf 126455917625396) (lf 13356032135) (lf 13356032135)) (lf 4228243495) (lf 101553901283135817486237712) (lf 2056403)) (node (node (lf 29139004465171) (lf 136355548954736) (lf 29139004465171) (lf 29139004465171)) (lf 12819161239) (lf 68725987057755) (lf 3195139)) (node (lf 990895282651873428) (lf 516157) (lf 55531914428452) (lf 3228003)) (node (lf 10847144907794593103878) (lf 8560226109437932765320) (lf 68727060930637) (lf 131951865233436)))) (node (node (node (node (lf 1106053) (lf 11275624488) (lf 1106053) (lf 1106053)) (lf 92919941079177) (lf 6241755205) (lf 1957999)) (node (node (lf 110512261111943) (lf 16644595832) (lf 110512261111943) (lf 110512261111943)) (lf 62125695672361) (lf 6107619411) (lf 1024123)) (node (lf 12147925125) (lf 4094124059) (lf 16980353229) (lf 3195163)) (node (lf 237585) (lf 15369576645) (lf 131407143297191) (lf 98965710602256))) (node (node (node (lf 4630814725) (lf 15436374118) (lf 4630814725) (lf 4630814725)) (lf 1532077) (lf 6376005711) (lf 62129856946257)) (node (node (lf 918828891648401540) (lf 15772336214) (lf 918828891648401540) (lf 918828891648401540)) (lf 1466419) (lf 1761367) (lf 141304224768221)) (node (lf 14429642887) (lf 4094074909) (lf 6376054863) (lf 3309875)) (node (lf 1859747) (lf 56630687883271) (lf 128108608430249) (lf 92369177608216))) (node (node (node (lf 2617434119) (lf 126455112319016) (lf 2617434119) (lf 2617434119)) (lf 11879686285) (lf 16040714383) (lf 1007715)) (node (node (lf 1812127763) (lf 138553766936676) (lf 1812127763) (lf 1812127763)) (lf 32988905898004) (lf 6241869907) (lf 7382745150)) (node (lf 10404368998033204142098) (lf 1135011022429913260) (lf 140752589668572) (lf 3342667)) (node (lf 125905424130181) (lf 1646665) (lf 893035) (lf 10940022812))) (node (node (node (lf 40133852209159) (lf 138550545711156) (lf 40133852209159) (lf 40133852209159)) (lf 11879702695) (lf 114912858284177) (lf 1728691)) (node (lf 10182728842672787832836) (lf 1107986675349635222) (lf 68725718491165) (lf 3293443)) (node (lf 6375596059) (lf 1597507) (lf 128108474179749) (lf 3309933)) (node (lf 11342766215) (lf 647245) (lf 68726792429613) (lf 1335326)))) (node (node (node (node (lf 1204359) (lf 1597475) (lf 1204359) (lf 1204359)) (lf 128105521160329) (lf 14832771277) (lf 7584211023)) (node (node (lf 110511187370117) (lf 123158724870216) (lf 110511187370117) (lf 110511187370117)) (lf 62125695639569) (lf 1728659) (lf 1007675)) (node (lf 47830836387863) (lf 16845873339) (lf 9298167940976811278492) (lf 3309861)) (node (lf 6509764625) (lf 13758931077) (lf 9076843046387410583718) (lf 117657408552976))) (node (node (node (lf 13221568645) (lf 1925283) (lf 13221568645) (lf 13221568645)) (lf 1532067) (lf 5302181903) (lf 62129789599792)) (node (node (lf 113261375774854) (lf 125359358771296) (lf 113261375774854) (lf 113261375774854)) (lf 1482931) (lf 51682885648454) (lf 141304224522429)) (node (lf 13745439023113) (lf 33538661785629) (lf 123710025195735) (lf 3293509)) (node (lf 55528357437477) (lf 127007486189767) (lf 136904835899593) (lf 109961363914776))) (node (node (node (lf 10134560903) (lf 136350717116456) (lf 10134560903) (lf 10134560903)) (lf 15906218149) (lf 62128917192783) (lf 811059)) (node (node (lf 12013707411) (lf 136354877866086) (lf 12013707411) (lf 12013707411)) (lf 846777897163571364) (lf 14967087323) (lf 141303956250849)) (node (lf 119859250946194) (lf 516155) (lf 6913040483) (lf 3178845)) (node (lf 6641602578041397330052) (lf 40136872591368) (lf 1941739) (lf 13087506460))) (node (node (node (lf 40134925950981) (lf 14362894422) (lf 40134925950981) (lf 40134925950981)) (lf 12819226791) (lf 123709085556937) (lf 2040055)) (node (lf 99516339626131) (lf 12416622745) (lf 12839492374438441746460) (lf 3178761)) (node (lf 6375858207) (lf 811075) (lf 1044961022799544484) (lf 3285391)) (node (lf 127005338427527) (lf 12175328519692063703106) (lf 139104396091621) (lf 1597470))))) (node (node (node (node (node (lf 286725) (lf 15435874334) (lf 286725) (lf 286725)) (lf 22542605918217) (lf 1794255) (lf 132507057627309)) (node (node (lf 79790579942186610048679940) (lf 15435874371) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 16040452239) (lf 123709085524113) (lf 141303956185273)) (node (lf 10537345173) (lf 101716973658265) (lf 14832853149) (lf 3326229)) (node (lf 6509813785) (lf 1613893) (lf 60480052543558) (lf 3219847))) (node (node (node (lf 873787397950718084) (lf 14362001443) (lf 873787397950718084) (lf 873787397950718084)) (lf 8560118009301034107016) (lf 13758931085) (lf 132507192058063)) (node (node (lf 110512261243017) (lf 131954818023496) (lf 110512261243017) (lf 110512261243017)) (lf 132503030849681) (lf 14161584277) (lf 2072701)) (node (lf 10256777031044682629126) (lf 9224227824150620029082) (lf 6510338135) (lf 3326247)) (node (lf 303139) (lf 47834058006599) (lf 128108608659657) (lf 131951059927056))) (node (node (node (lf 13221666949) (lf 16912769148) (lf 13221666949) (lf 13221666949)) (lf 7315267629) (lf 14966989007) (lf 141303419347121)) (node (node (lf 936828446616682632) (lf 136354475212896) (lf 936828446616682632) (lf 936828446616682632)) (lf 1482805) (lf 1108007568553951430) (lf 1139548160517701820)) (node (lf 828746454143238280) (lf 139100906021045) (lf 53332690051153) (lf 3293511)) (node (lf 55528894341157) (lf 127008023109831) (lf 132506789159081) (lf 10201423896))) (node (node (node (lf 13355835527) (lf 117659824472116) (lf 13355835527) (lf 13355835527)) (lf 3288719399) (lf 62127843385361) (lf 2023635)) (node (node (lf 7748434236364146507923) (lf 16644923512) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12416606375) (lf 14698569883) (lf 1157563659344281824)) (node (lf 86322065875085) (lf 4228243487) (lf 59930162274341) (lf 3244383)) (node (lf 56627600613383) (lf 128106595131529) (lf 68727060930661) (lf 126454307012636)))) (node (node (node (node (lf 548871) (lf 16643981342) (lf 548871) (lf 548871)) (lf 22542538801160) (lf 5436448837) (lf 8855504637150434525356)) (node (node (lf 110510650499207) (lf 1925315) (lf 110510650499207) (lf 110510650499207)) (lf 62125695688745) (lf 8855378520966094717072) (lf 136905708339384)) (node (lf 99516339626117) (lf 1116994424494424216) (lf 15101304989) (lf 3293463)) (node (lf 1946361873) (lf 11953940561512599404548) (lf 131407277777095) (lf 9663963152))) (node (node (node (lf 4630585349) (lf 15301640227) (lf 4630585349) (lf 4630585349)) (lf 10994736881380318609442) (lf 8707854109071898083468) (lf 1080995317913600174)) (node (node (lf 86321394720901) (lf 125358687682646) (lf 86321394720901) (lf 86321394720901)) (lf 132503030800529) (lf 14094467220) (lf 68727664902204)) (node (lf 118207768879239) (lf 68723570860085) (lf 6376087639) (lf 3309867)) (node (lf 1351843) (lf 56629748359175) (lf 132506789404841) (lf 10200793112))) (node (node (node (lf 1543577607) (lf 117659019165736) (lf 1543577607) (lf 1543577607)) (lf 7315234829) (lf 13893165199) (lf 9445818464107209818288)) (node (node (lf 936845489248239752) (lf 15772450916) (lf 936845489248239752) (lf 936845489248239752)) (lf 32988906012708) (lf 1108007568553853078) (lf 8188182622)) (node (lf 101165338640520) (lf 139100905971869) (lf 141302345490641) (lf 3244363)) (node (lf 125905692598437) (lf 7896134315035445444742) (lf 9150634525732254580904) (lf 138548666662936))) (node (node (node (lf 7305658333200028598407) (lf 15772057652) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 7449468967) (lf 101553901350691461298487312) (lf 2056371)) (node (node (lf 29139004497941) (lf 138554572243056) (lf 29139004497941) (lf 29139004497941)) (lf 855785096216887446) (lf 68725718605853) (lf 3227907)) (node (lf 990895282651873420) (lf 516145) (lf 59380406452260) (lf 3309923)) (node (lf 11745435815) (lf 1044945627757707400) (lf 68727060930605) (lf 136349911810076)))) (node (node (node (node (lf 1204357) (lf 12080021539) (lf 1204357) (lf 1204357)) (lf 97318121808009) (lf 7315497029) (lf 7584211047)) (node (node (lf 84122371432581) (lf 16912449603) (lf 84122371432581) (lf 84122371432581)) (lf 7583703085) (lf 5839151123) (lf 8389615707)) (node (lf 6641530511650192507012) (lf 4501284810151336230938) (lf 14832738461) (lf 3293467)) (node (lf 6509797393) (lf 13490495621) (lf 9076870068535266394310) (lf 9664225296))) (node (node (node (lf 9463472261) (lf 876579) (lf 9463472261) (lf 9463472261)) (lf 1433763) (lf 7449747535) (lf 62129856946225)) (node (node (lf 918828892453707908) (lf 131955757547606) (lf 918828892453707908) (lf 918828892453707908)) (lf 3959857203) (lf 52232641470535) (lf 139105067180253)) (node (lf 963853893275631750) (lf 8389107765) (lf 6376054815) (lf 3350935)) (node (lf 1351717) (lf 98530627489893313900199942) (lf 136905372803301) (lf 98966247473176))) (node (node (node (lf 4764917767) (lf 11275165736) (lf 4764917767) (lf 4764917767)) (lf 15906250925) (lf 1712209) (lf 1007699)) (node (node (lf 3422740499) (lf 15435915366) (lf 3422740499) (lf 3422740499)) (lf 103916265447589) (lf 8255152219) (lf 141304224751857)) (node (lf 10404369013426501156891) (lf 1135011022429847708) (lf 1153045214564942032) (lf 3178833)) (node (lf 125906229502117) (lf 44535120453641) (lf 909419) (lf 92369446043676))) (node (node (node (lf 40134925950983) (lf 13422362691) (lf 40134925950983) (lf 40134925950983)) (lf 12819243183) (lf 132506252353743) (lf 1126035161941164210)) (node (lf 10182836931262867980292) (lf 1107989974287171734) (lf 12839492374438441861196) (lf 3318163)) (node (lf 4228112407) (lf 565315) (lf 130307497435301) (lf 3342701)) (node (lf 15503532199) (lf 745551) (lf 110016382146554406048989228) (lf 11274616862)))) (node (node (node (node (lf 1335431) (lf 1335363) (lf 1335431) (lf 1335431)) (lf 8560118009301034123428) (lf 15906513101) (lf 7584210991)) (node (node (lf 110512261111941) (lf 125357748158536) (lf 110512261111941) (lf 110512261111941)) (lf 7583703057) (lf 14698602707) (lf 16980599003)) (node (lf 47830433718279) (lf 12819325083) (lf 1826911) (lf 3162407)) (node (lf 794649) (lf 125907840311429) (lf 9076870068535266164902) (lf 123154966773776))) (node (node (node (lf 10000375941) (lf 16107044899) (lf 10000375941) (lf 10000375941)) (lf 1925307) (lf 7449862223) (lf 62129655382064)) (node (node (lf 1187857) (lf 126458870415456) (lf 1187857) (lf 1187857)) (lf 12550840499) (lf 51682885648406) (lf 139104127525053)) (node (lf 1677910025) (lf 68723570810925) (lf 123710025162959) (lf 3342661)) (node (lf 29139809902597) (lf 113812943986823) (lf 136904835899561) (lf 117657945423896))) (node (node (node (lf 11208302727) (lf 138549740404776) (lf 11208302727) (lf 11208302727)) (lf 12684992653) (lf 53331750395977) (lf 679987)) (node (node (lf 14161191059) (lf 138553901154406) (lf 14161191059) (lf 14161191059)) (lf 846777897163571348) (lf 16846135515) (lf 141304157634800)) (node (lf 1286173) (lf 4228243487) (lf 106993846205060452603936802) (lf 3277149)) (node (lf 8412490009117514285188) (lf 43985364631560) (lf 1958123) (lf 109961632350236))) (node (node (node (lf 22541666230281) (lf 15033172035) (lf 22541666230281) (lf 22541666230281)) (lf 11745419407) (lf 132505178579145) (lf 16577781975)) (node (lf 10537312403) (lf 16711622837) (lf 15101305051) (lf 3293449)) (node (lf 2080612377) (lf 1614019) (lf 1062975421309026468) (lf 3309935)) (node (lf 15503515783) (lf 1695949) (lf 132507057823949) (lf 13422362654))))) (node (node (node (node (node (lf 548869) (lf 876574) (lf 548869) (lf 548869)) (lf 26940786663433) (lf 1794243) (lf 139104127590605)) (node (node (lf 79791760605864921497911300) (lf 15436636262) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 8781505959783715618958) (lf 132505178546321) (lf 140754200477928)) (node (lf 99516071190661) (lf 136901614280873) (lf 139103053766813) (lf 3162391)) (node (lf 253969) (lf 55530505183301) (lf 60480052543526) (lf 83572547584016))) (node (node (node (lf 1089541) (lf 14362632278) (lf 1089541) (lf 1089541)) (lf 385069) (lf 15906611405) (lf 132507192058031)) (node (node (lf 6198790635083801870468) (lf 136352864600136) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 97318390276241) (lf 14832672917) (lf 68727731888189)) (node (lf 10268893331) (lf 1548349) (lf 53332690001951) (lf 3162411)) (node (lf 319523) (lf 56630151028807) (lf 128108608659625) (lf 136349106503696))) (node (node (node (lf 13221798021) (lf 11274838056) (lf 13221798021) (lf 13221798021)) (lf 4094009381) (lf 16040730831) (lf 9445818464107210014928)) (node (node (lf 7674638247921714299016) (lf 138553498501216) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 33538661834789) (lf 999917328870719638) (lf 1153060608667254972)) (node (lf 84122707067016) (lf 139100906021021) (lf 6510338141) (lf 3342663)) (node (lf 55528894275589) (lf 118211393151111) (lf 136904835670185) (lf 15771828248))) (node (node (node (lf 11208417415) (lf 123157382692916) (lf 11208417415) (lf 11208417415)) (lf 4228259887) (lf 62128917192721) (lf 2023603)) (node (node (lf 1220629) (lf 16912449643) (lf 1220629) (lf 1220629)) (lf 12819308695) (lf 16846119067) (lf 3162371)) (node (lf 121506572181645) (lf 12819316910) (lf 59380406698052) (lf 3293535)) (node (lf 10846892702916925472774) (lf 1044949476249747652) (lf 62129722662989) (lf 10469859356)))) (node (node (node (node (lf 286739) (lf 16912449566) (lf 286739) (lf 286739)) (lf 26391030841352) (lf 6241787981) (lf 9298240007368015970476)) (node (node (lf 92919001325703) (lf 16107044931) (lf 92919001325703) (lf 92919001325703)) (lf 7583703087) (lf 8855446076609906966672) (lf 140754200363192)) (node (lf 10537312389) (lf 4228358203) (lf 139103322218701) (lf 3326231)) (node (lf 237593) (lf 13758963909) (lf 128108608413863) (lf 10939924496))) (node (node (node (lf 2483200005) (lf 15302156388) (lf 2483200005) (lf 2483200005)) (lf 1433773) (lf 1695823) (lf 1076488969238724782)) (node (node (lf 95118293082253) (lf 126458199326806) (lf 95118293082253) (lf 95118293082253)) (lf 797232803100295312) (lf 120960373522580) (lf 68727664771132)) (node (lf 14429659287) (lf 68723570860061) (lf 52232909938719) (lf 3326251)) (node (lf 1368227) (lf 56630687948871) (lf 136904835915977) (lf 10200834072))) (node (node (node (lf 2617319431) (lf 123156577386536) (lf 2617319431) (lf 2617319431)) (lf 11879686309) (lf 16040845519) (lf 9445818464106941382832)) (node (node (lf 1204243) (lf 131956697071716) (lf 1204243) (lf 1204243)) (lf 32988906012692) (lf 9076798001593970114710) (lf 8188182590)) (node (lf 101165338624136) (lf 139100905906333) (lf 1153045214564942032) (lf 3260747)) (node (lf 99517145063557) (lf 8486430125394151096454) (lf 9150666052579047833768) (lf 10469228572))) (node (node (node (lf 1122313) (lf 131953475846196) (lf 1122313) (lf 1122313)) (lf 7449600047) (lf 123709085573321) (lf 1859795)) (node (node (lf 29138736029701) (lf 138555109113976) (lf 29138736029701) (lf 29138736029701)) (lf 1107989974287270054) (lf 68725987057741) (lf 3252619)) (node (lf 8117414155484147122316) (lf 499761) (lf 130307766132933) (lf 3178861)) (node (lf 96218610196615) (lf 1044949476249747592) (lf 62129722466349) (lf 138548935098396)))) (node (node (node (node (lf 1335429) (lf 12080930868) (lf 1335429) (lf 1335429)) (lf 101716168319113) (lf 7315628109) (lf 62129856897103)) (node (node (lf 92918464454789) (lf 16913031292) (lf 92918464454789) (lf 92918464454789)) (lf 3288670225) (lf 1761491) (lf 8389615675)) (node (lf 1237015) (lf 12819341499) (lf 16980353181) (lf 3326241)) (node (lf 794653) (lf 125907571875973) (lf 9076870068535266394278) (lf 13087408144))) (node (node (node (lf 10000343173) (lf 1925155) (lf 10000343173) (lf 10000343173)) (lf 1532079) (lf 6375989319) (lf 62129789829200)) (node (node (lf 9961593097067841052678) (lf 136353804124246) (lf 9961593097067841052678) (lf 9961593097067841052678)) (lf 3557187603) (lf 47834326425623) (lf 139105067180221)) (node (lf 1253401) (lf 8389107757) (lf 6375989279) (lf 3178821)) (node (lf 29140078370853) (lf 98531217785703672605851654) (lf 132506789388489) (lf 10201096216))) (node (node (node (lf 4765048839) (lf 15771959336) (lf 4765048839) (lf 4765048839)) (lf 12684992677) (lf 53331750412361) (lf 1007667)) (node (node (lf 3025491222364862709779) (lf 15772467302) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 103916265447573) (lf 6376087579) (lf 141304224751841)) (node (lf 120407060603027) (lf 1564735) (lf 140752589668560) (lf 3211601)) (node (lf 125905692565637) (lf 44535120437257) (lf 876643) (lf 98966515908636))) (node (node (node (lf 22541666164741) (lf 13423370312) (lf 22541666164741) (lf 22541666164741)) (lf 11879702671) (lf 123709085573265) (lf 16712130791)) (node (lf 99516071190675) (lf 1107989973884518550) (lf 12839366271999406604316) (lf 3326211)) (node (lf 6375596055) (lf 581699) (lf 1062977070778040516) (lf 3211631)) (node (lf 127004935774343) (lf 745539) (lf 110016824881924623630434348) (lf 12080021534)))) (node (node (node (node (lf 1597575) (lf 1597603) (lf 1597575) (lf 1597575)) (lf 8560081976655523119240) (lf 14027432077) (lf 7449927759)) (node (node (lf 92919001391241) (lf 126457259802696) (lf 92919001391241) (lf 92919001391241)) (lf 91882494582086001678942224) (lf 14430134419) (lf 16980598971)) (node (lf 47830836371475) (lf 16845889723) (lf 53332690034775) (lf 3211559)) (node (lf 794641) (lf 15369543813) (lf 9076870067985174806694) (lf 125353990062096))) (node (node (node (lf 11074117765) (lf 16107462768) (lf 11074117765) (lf 11074117765)) (lf 1053944579064430754) (lf 7449731087) (lf 132507192107217)) (node (node (lf 5435957257) (lf 15033262176) (lf 5435957257) (lf 5435957257)) (lf 12148170899) (lf 47834259308566) (lf 1153060609606910172)) (node (lf 1677893641) (lf 68723570810909) (lf 123160269373646) (lf 3162439)) (node (lf 55528894308389) (lf 127008023060679) (lf 128108474212521) (lf 123155503644696))) (node (node (node (lf 13355786375) (lf 12080144436) (lf 13355786375) (lf 13355786375)) (lf 15906349229) (lf 62127843418185) (lf 67076786634802)) (node (node (lf 10403111059) (lf 16107044971) (lf 10403111059) (lf 10403111059)) (lf 828761849185206420) (lf 14832853147) (lf 141304157634784)) (node (lf 4093878293) (lf 516143) (lf 15504023779) (lf 3293533)) (node (lf 8412526040113556504708) (lf 43985364615176) (lf 1925347) (lf 117658213859356))) (node (node (node (lf 40133852274697) (lf 15033983072) (lf 40133852274697) (lf 40133852274697)) (lf 16040452263) (lf 132506252353741) (lf 2023655)) (node (lf 12147925139) (lf 12416524441) (lf 139103322218715) (lf 3326217)) (node (lf 253981) (lf 1630403) (lf 1062977070777794724) (lf 3342703)) (node (lf 8486285992611741450374) (lf 1679555) (lf 132507057823917) (lf 14362001438))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x12ea478c3a90975 0xbd2479c3af0a46 0xbc2176c2ed0cce 0x1a4c36842f58576) (w 0x23de32a86d091eb 0x2ca47cc23702b5 0xea426048fb884a 0x199c338859691fb)) (q (w 0x240630a86ce91ff 0x12ac2fd80450741 0x126434e86bf0952 0x5c418c815a9207) (w 0x197425e490582d2 0x11407e8024920f 0x12aa484c4a90956 0x243635f890b8cd6))) (q (q (w 0x1332487c6930d5d 0x12b2263c4c70cca 0x244608984cd872a 0x1612489c6610d7d) (w 0x42c25549158ab6 0x24663c2874a922f 0x15da3b8c77b0ee1 0xefc265491b8b7e)) (q (w 0x247e32a86cc923b 0xe3c25449218976 0x1d8c3c287129247 0x249638481228e27) (w 0x8fa493c5c10d1d 0x42c3eb41cb8396 0x24ae33382dc9253 0x1562496c38f0961)))) (q (q (q (w 0x19ec346492f8906 0x1b1a499c5c71263 0x1bd438649358bf6 0x1c3608588728deb) (w 0x1d4249bc10b10dd 0x8b41fd872d0ed2 0x24ee33c868a9273 0x1a2a49ec1f305e5)) (q (w 0xafc16e493f8cf6 0x3fc012494181fe 0x10ec21f89209287 0x10fe2e3868c8877) (w 0x1cba4a2c3c10049 0x12aa397c22d0df2 0x196c2b54947892e 0x252e1a686c29293))) (q (q (w 0x12aa494c1051251 0xaec16e494d8a2e 0x1c3e37c870e929f 0x224c01249518246) (w 0xb0c01248939082 0x25561a682dc92a7 0xdfc4a249578222 0x6b40d78220928b)) (q (w 0x256e2f186c692b3 0xbca4aec6990da1 0x8b24afc6650ce6 0x1854369472d8e5a) (w 0x16cc0fb822292c3 0xf0c4a982f292c7 0x10224a9c1f50cfe 0x156422484db0842))))) (q (q (q (q (w 0x23dc25e49658aae 0x1fcc3fd802492cf 0x1ffc09681290ff7 0x6c434082f292d3) (w 0xaec4aa496b835e 0x13c419f86ae92ab 0x25be0df82d292db 0x24b24a1c1131285)) (q (w 0x62c3ff492d8a2a 0x25ce24b84c892e3 0x25d618182fd0f69 0x53a4bbc1bf0599) (w 0xe4c2bd49798202 0x25f6350867492f7 0x1aba4bfc0e705a5 0xbf434649818cae))) (q (q (w 0x261632e82ce9307 0x1aba4c3c5250975 0x62c3d64989866a 0x145c4c487cc9317) (w 0x19ac348890909d2 0x1ed403581af06fe 0x1dda484c1970f56 0x188c3bbc3fb1232)) (q (w 0x125c4c387bc9313 0xe8c17286750922 0x263e0da820a931b 0x19dc34685911319) (w 0x1a3417e89090b1e 0x1eb22c8c58f0cee 0x2043c3490986c2 0x1cac3c086ec931b)))) (q (q (q (w 0x96c30749918022 0x8fa4c9c5770af6 0x6fc10549958696 0x26662f1863c932f) (w 0x26524cdc4e9095d 0x72c16f4995868a 0x26761cf89928397 0x15a24cfc46107b1)) (q (w 0xaec16f49a18ca6 0x269614c863c9347 0x8fa4d3c6070aed 0x15aa4d4c347069e) (w 0x1be437b49ab837e 0x1be615f80e48def 0x8fa4d6c6910da1 0x1a7433a49af8582))) (q (q (w 0x193c12a86469363 0x26ce33b868684ab 0x95632382550c21 0xf724dac299041d) (w 0xf724dbc08308c2 0xe8c4db49b98106 0x26ee2f686ac936f 0x1bb637786ed0021)) (q (w 0x1bbe44e85e51149 0xf6a4bec49d12f9 0x1cbc3bf49bd8106 0x270620a86aa937f) (w 0x6bc0fc89af05e1 0x270e15d82da935f 0x26bc160831f0ce9 0x26be0fc81af047e)))))) (q (q (q (q (q (w 0x8b24e2c1f1047d 0xbf44d149919322 0x1cae395822c938f 0xfea4e4c6530acd) (w 0xd0c11f474d8e9a 0xc6c0e543438692 0xb820e5c5e10cda 0xa644cb49cb8cda)) (q (w 0x273e02182dc939b 0x270a4e8c25705b9 0x1fc3c849d385fa 0xbf417a407f8106) (w 0x275e304857893ab 0x424ecc6570da1 0x1302373c6e90dce 0xd6c4df46e9822e))) (q (q (w 0x1b34368826f0c46 0x14ac29287fe937f 0x16460ce859093b7 0x15ea4c1c6771305) (w 0x6fc10649dd873e 0x27864c082ce93bf 0xb3a4f1c2b3059d 0x1c424f2c0ed066a)) (q (w 0x26044f247118f06 0x27a619a84f113cf 0x25b24f5c5250a91 0xacc178496d8d26) (w 0x27be1cf84b093db 0x19d24efc08313bd 0xb3a4f8c49b0586 0xc0c34649f38cae)))) (q (q (q (w 0x16442c7867713eb 0x27de04a80c48b23 0x25324fcc30b0d19 0x179435549fb8936) (w 0xc8c190867493fb 0xc8e1b086d08643 0xcf435649ff8d26 0x24643b14a018bda)) (q (w 0x2b44fb476387f6 0xc6618c83529233 0x1a321a9c117097d 0x18743664a038612) (w 0x281e041820e940b 0x2002504c3850961 0x46c4004a0b8306 0x283e01c83f0941b))) (q (q (w 0xc8a508c4970959 0x196c2b44a138a6a 0x130250bc2d1142b 0x161250cc3a90a6a) (w 0x1b3250dc4bf0cb2 0x8cc1584a1d8c2a 0xd9a50fc27506ce 0x166a510c22f0466)) (q (w 0x288e33b85a30abe 0x289600a80130269 0x274a513c31706a9 0x132a4e7c2bb139e) (w 0x1a040988a29893e 0x28b624b84ca9457 0x1e62517c1311125 0x161a518c08300fa))))) (q (q (q (q (w 0x16ec3464a338ab6 0xaf40ee82da946b 0x1ac1794a378466 0x112c3164a3980d2) (w 0x28f612c81709477 0x28fe30f86211271 0x250a520c6590b11 0x11c0ee494386fe)) (q (w 0x29162af85969487 0x7fa523c5af0d19 0x1740a64a4984f6 0xbc451c8a489497) (w 0x292609784cb05e6 0x161a526c6151465 0xe416f4a4f8c2a 0x1612528c107029e))) (q (q (w 0x42c16f4a538ca6 0x295e34986cc94ab 0x29244b5c12f12d5 0x11d429e85569493) (w 0x14ec280855294b3 0x296e2f286ac8a03 0xbca52ec3a30b3d 0xbca52fc4cb0b1e)) (q (w 0x522530c1e1022e 0x12c2531c14d006e 0x168c3464a6589d2 0x42c16e4a678cee) (w 0x20423283de94d3 0x29b61d1859a94d7 0x12fa537c1f905dd 0x142c3634a718922)))) (q (q (q (w 0x29d61c2856a94e7 0x292a53bc6130b29 0x14d447a4a4b80ce 0x29ee02f859a94f3) (w 0x295a53ec10b0959 0x125c53e4a7f8c2a 0x2a0e21580b49503 0x1aaa37bc6f70021)) (q (w 0x19f42cd4a858d26 0xbca543c55f0b42 0xea425f4a8983fa 0x2a3618b83669517) (w 0xbba547c1d905bd 0x9ec1794a9184fe 0x18ea549c2bb05ea 0x2a5e2328a958c2a))) (q (q (w 0x2a32537c67f14dd 0xb7a546c2f51526 0xd5c17649d193a2 0x185431c4a9983c2) (w 0xa6414b87a49537 0x2a76232863c8f4b 0xea454fc55b0b11 0x2a8e3498a129543)) (q (w 0xb72552c24f0561 0xbba553c2bb151a 0x142c2554aa980ce 0x17f41c885769557) (w 0x2abe28e8552955b 0x165253bc3a314ed 0x15bc35f4ab18abe 0x2ad634986ce9567))))))) (q (q (q (q (q (q (w 0x2ade45483390fb9 0x180c2fd8a4305bd 0x245c258890d0ce6 0x1832521c10b0a16) (w 0x108c16f89d10aea 0x245c258890d0ce6 0x243255cc10b0a16 0x42c2858ab90bb6)) (q (w 0x19a42be4a439486 0x9640ee4ab98d7e 0x10447d4abb807e 0x2aee0d68aba91f7) (w 0x18ba351c5e10d45 0xdfc1e8462f8bba 0xf3e1bf83ce87a3 0xf322b0c3830ac1))) (q (q (w 0xdf41d043cd86fe 0x7fe0d781fe8743 0x1832316c5dd0c59 0x176c307460d8bb6) (w 0x18462ed86108c1f 0x76a0eec1ad03b9 0x6b40ef41db835a 0x275633d89d483bf)) (q (w 0x1a3255ec6790d0d 0x177451d4abf8cf2 0x249e36d89269477 0x17da2fcc5d30bf1) (w 0x174c2fa45f78ba6 0x7a60d381e88beb 0x7aa0f3c1a703cd 0x6a415c41eb834e)))) (q (q (q (w 0xe361ba838c8573 0xeda1dac3770769 0xdd41c543b786ee 0x188e2ea86228717) (w 0x7222aec5d70ab9 0x24c4b141c9834a 0x273e17e89ce92c7 0x24ca523c677148d)) (q (w 0x46c50c49338602 0x25961be89649433 0x240a51bc23b146d 0xdfc4a94903880e) (w 0x10ee299843a92a7 0x26ba51fc5d5147d 0x1bcc00849af8cfe 0x1bae37580108de7))) (q (q (w 0x8b2008c6f10021 0x1ca411646f18e4e 0xae639982b8845b 0xfea393c74907f5) (w 0x1d3c1fd47298e96 0x1d263a883fa8e67 0x15721fdc75307f5 0x1db42ae474b8ed6)) (q (w 0x1c1e3c187068abb 0x1cfa38ec7830e39 0x1e0c378473f8f06 0x1c9e3c187268de3) (w 0x8b2375c7850dd5 0x1e14394422d8f0a 0x1c863c087208e53 0x1d0a39cc7810e71))))) (q (q (q (q (w 0x1e043a547438f02 0x463bd80108e97 0x1bf2399c77b0e65 0x1da438a46fd8ed2) (w 0x1cee3b4873a8e2b 0x1d623a2c7690e89 0x1da43af474f8ed2 0x1d4e3b487668ea3)) (q (w 0x1d22379c7690de5 0x1cd439247498ed2 0x1bfe39a86fe8e4b 0x1c5a382c7350e09) (w 0x223401247178e6a 0x100e20180248e6b 0x921c0c3810049 0x206c012437d86fa))) (q (q (w 0x1d7e44580248eb3 0x921b9c3730049 0xe0c012437f86fe 0xffe1ff80248707) (w 0x92203c4070049 0x220c01247679092 0x1dae43b80248ed3 0x923b6c8970049)) (q (w 0x21ec012477b9122 0x1e0e44380248f03 0x923c2c7b90049 0x218401247b990fe) (w 0x1e5e3cb80249037 0x1022012c7db0049 0x207c20440238046 0x6600c84088fb7)))) (q (q (q (w 0x1f6a00fc01f0811 0x20ec39a44099076 0x15860d985608e6b 0x1d7a3acc1a30eb1) (w 0x20741b9475f9072 0xe0e0d9838286e7 0x1d2a2aec1ab0ab9 0x204c3b3474b8356)) (q (w 0x1da641787688ecf 0x1db23b5c8230ed5 0x20fc3bd476d908a 0x1e0641387808ef7) (w 0x1e123c1c8330f05 0x20ac3dc47858f62 0x1f6e40b881a8f73 0x923c7c78f0f2d))) (q (q (w 0x100448140258fa6 0x206e00d88f88f2f 0xb4240fc6811491 0x6fc50b483b8cb6) (w 0x21862f1857c9093 0x12b4274866f0d62 0x6fc2b648778962 0x6fc4a482cc90f7)) (q (w 0x126c1ca838090ff 0x220e28584ab0962 0x221e19983350fdd 0x222e15b82b51321) (w 0x223616982cf037a 0x120c2db839307e1 0x274401c81dc9123 0x8c449489785be)))))) (q (q (q (q (q (w 0x23964728019003e 0x23e6095812706f9 0x240e09581271125 0x166a50aca150599) (w 0x29260fa8a178cfe 0x194434f82a906a1 0x16e42fd86c70d7e 0x183412f86c29583)) (q (w 0x2b16211866b1587 0x142c48684ab0962 0x3e40848766958f 0xa742f28a9c9593) (w 0x120c2e283ee953b 0x218c1d4886a9597 0x12541d586ec959b 0xb7a567c4bd0982))) (q (q (w 0x2b0c35f4ad1839e 0x2b4e24d837c9587 0x1f6a56ac4b1122e 0x1b0a56bc12b024e) (w 0xe142574ad98a2e 0x296c32b897695b7 0x167c30986ce95bb 0xb6a56fc6690d22)) (q (w 0xb6e51b82bd0086 0x1aaa51bcabb02e1 0xf7a570c5690ca6 0x96c3064ae388c2) (w 0x78c0f2899095cb 0x2b9e30986389323 0xb6e15e82db05b9 0xfea290c52112b9)))) (q (q (q (w 0x19b4362495d8bce 0x19ac2654ae98c1a 0x174c2ea863895d7 0x69c0d2820a95db) (w 0x494008870a95df 0x1d243b985f88023 0x2bce34f86c295e3 0xe8257ac24f03b9)) (q (w 0x4442554af7808e 0x1b4257dc51715f3 0x2bf626486910a3a 0x248a57fc3bd07d1) (w 0x18542c24b018a26 0x18f2582c55b1607 0x1b42583c2110aca 0x175431b4b0986c6))) (q (q (w 0x15a44164b0b8ba6 0x502586c1a50356 0x39c4cd40f581ea 0x2c462f28566961f) (w 0x174c2ec86ad11cd 0x2c563498a5a9627 0x12aa58bc185101d 0x1041d04b1981ce)) (q (w 0x4440b884af084a 0x2c7634b86ae9637 0x2c7e30c81e30b0d 0x1b3a517c133145d) (w 0xb82133c26704d2 0x1dbc2fb4b218576 0x914591c5d30e4e 0x2c9e3938754964b))))) (q (q (q (q (w 0xefc2624b2988d6 0x9142fb4b2b8cfa 0xe2c37b873c965b 0x26f2597c3750062) (w 0x15a2598c37706ea 0x6941064b338bae 0x1542c44b35834e 0x9a41328a32966f)) (q (w 0x2cee2ad85689673 0x159a59bc053166d 0x20c1064b3d8ab6 0x104c20b856c967f) (w 0xb8433686c29683 0x2cb439787749687 0x17543664b2d8ba6 0x1a6c3684b458bb2))) (q (q (w 0x156c59b4b4786b6 0x2d2e24b84ae9693 0x1afa5a6c48707d5 0x174c5994b4f8bc6) (w 0x17cc12186ac9667 0x2d4e24b8af896a3 0xdf24e4c9c90d59 0x26845a84b55808e)) (q (w 0x7c3b449a18be6 0x8425a8c0190046 0x23d25abc1c100ee 0x7f417b4b598a3a) (w 0x28de51b8b2096b7 0x2d525aec3570da1 0x14742634b55835a 0x1de43114b5f8746)))) (q (q (q (w 0x2d8639081ea8ef3 0x1f3a5b1c69b0d9d 0x8c1bf4b658a2e 0x1d243b985f496cf) (w 0x2dae3bf862296d3 0x2db614582910e59 0x2dbe088834d1641 0x2dc631381f90b2d)) (q (w 0x8c00c801f0f01 0x20c1ef4b739166 0x13225bbc38516eb 0x132a517c681145e) (w 0x2de634083c10266 0x1b125bdcb471271 0x19ac2544b7d8d3e 0x2e062ad856a96ff))) (q (q (w 0x2caa5c1c51311c9 0x184c3664b2b892e 0x165413f823e970b 0x180c334869f0b36) (w 0x23925c3c6c70d86 0x2afa5c4c47108fa 0xc6c16d4b8b8b52 0x10841d042db8d46)) (q (w 0x3fc5c6c4ab095a 0x273c0ee4b8f802a 0x16724e7c2fd1386 0x16a43464b918c4e) (w 0x2a3451089ce9727 0x7c5aa4a8d93aa 0x2e5e00c83a0972b 0x2a125ccc113138d)))))))) (q (q (q (q (q (q (q (w 0x44c0124b9b89d2 0xf045b34b9d8222 0x3fc5ce4b678772 0x6c44d88408973b) (w 0x15825cfc38306fe 0x3fc25645618bbe 0x2e8e26e86a29743 0x15a451982030c71)) (q (w 0x2e9e24f8380974b 0xb725d4c0b102e1 0x1a2a5d5c1110686 0x19cc1704bad8dc2) (w 0x18545d24baf9576 0x111c3164ba58ab6 0xe1c2f885669763 0x2ed621183a09767))) (q (q (w 0xed25dbc1b5043d 0x10c42c24bb980ae 0xdec2b34bbb886a 0xf6443a4bbd86ea) (w 0x3225dfc37706ea 0x161a5e0c0cb006a 0xcd43564bc38c26 0x2f1e18f86a2978b)) (q (w 0xbb25e4c39303b9 0x53a5e5c1e1022e 0x185431b4bcd8212 0x2f4636b868a979f) (w 0x2f4e22880610175 0xf421481670169 0xf606280cb04a6 0x18e20b3c44907a1)))) (q (q (q (w 0x1b6435f42538bca 0x2f5e33d8bd097ab 0x1afa5ecc50b0961 0x15bc5614bdb8bf6) (w 0x2a2633f8a8897bb 0x29f25efc4e9121d 0x2946528803b0ce6 0xf3a4e4c5e51391)) (q (w 0x178c2bf4be180be 0x29ee02e8a7a97c7 0x2f96179805d0295 0x13224e4c3351391) (w 0x2540a74be7825e 0x4bc4af84ca97d3 0x2fb6048838097d7 0x13245f7c449079d))) (q (q (w 0x19e424f8bf18996 0x185c1d3858497e7 0xd84295896097eb 0x2fde096814c8a57) (w 0x2fe6023857303b9 0x2fee0a4805b029d 0x7725e4c3951791 0x2ffe16f8bfd93a2)) (q (w 0x10e430e869b1271 0x300625d86d30da2 0x23c2601c5270a91 0xbb40f08a419482) (w 0x23d447e8357022e 0x7542bc4c058752 0x17945424c078bfe 0x16542c885969813))))) (q (q (q (q (w 0x302e2af85788b23 0x15da606c5b50d11 0x2a42607c5a30abe 0x2f242584a918506) (w 0x44c07f87669823 0x288e0fe8a229827 0xaec33d8aa913a9 0x305636a8c0c9553)) (q (w 0x164260bc06703fd 0x306633b85a30abe 0x1bda60dc61b0d99 0xfec5678119023a) (w 0x10ec2204c1d8e9a 0x110630d83a50877 0x30562fd89131829 0x12a260fc3a907b9))) (q (q (w 0x27445fc4c21892e 0x30961c984a89847 0x28b2613cc1105bd 0x4cc5464c298266) (w 0x157c33a4c2b8cf6 0x30be19a8adc985b 0x30c625480450955 0x153a4bcc09912f1)) (q (w 0xe542584c338906 0xddc4cf4c35821e 0x12145df4c3786ea 0x12242aa4c3988aa) (w 0x17945de4c3b8db2 0x30f61dd8594977b 0x30fe1bc8377130d 0x31061bc8377097d)))) (q (q (q (w 0xddc621c06f07b5 0x641b94c4586ea 0x6fc5c04c478046 0xdd41bb83da9703) (w 0x312e33e84ca9893 0x31361bd83751355 0x21da627c25b03b5 0x19f448e48778726)) (q (w 0x31461c984ac923b 0x1b12629ca9f1109 0xe4c2bf4c558a2e 0x10fe185843e98af) (w 0x4040b88035028d 0x316623b8556806b 0x316e26484490995 0xb7262ec6790991))) (q (q (w 0x112429f4c5f8612 0x145c4a34c618996 0x31962d789b298c7 0x319e25584210959) (w 0x1a2a634c3350599 0x16a43434c6b8db6 0x168c4d94c6d8cee 0x31be24b84c49367)) (q (w 0x31c626280690991 0x131a639c4230c19 0x125c63843c7878e 0x1b6c3434c758cf2) (w 0x15e263cc67918ef 0x2ef44404c7b8bf6 0xde41bb84ba977b 0x31fe16a857898fb)))))) (q (q (q (q (q (w 0x1a1a640c51d0a9d 0x24345ec86650ade 0x321607382ce9907 0x12c433986bb05b9) (w 0x2c02643c10b14fa 0x4144a64c89892e 0xfc2646c4971917 0x137c2554c8f88e2)) (q (w 0xf0c1f644df89ca 0x324655187f889cb 0x21e2649c455177d 0x14342554c959882) (w 0x32662868554992f 0x12c2649c4831925 0x32760858c9b8726 0x247264fc49b0955))) (q (q (w 0x7c6234ca1892e 0x4b41e348899112 0x98430743c78a7a 0x328e24d8c50988f) (w 0x1afa652c55f0af5 0x10742548ca78cd6 0xcdc4dd44198832 0xa74232863a9377)) (q (w 0x32a6648887888cb 0xdca655c25f0c1d 0x16c43464cad81f2 0xdec1bb8584995f) (w 0x106c20c4cb18c2a 0x32ce14c863a8833 0x247265acc3f10f9 0x4246564cb7893e)))) (q (q (q (w 0x225e0528896995b 0x21d265cc105128d 0xf9a65dc8471662 0xee423885b70726) (w 0x18a63148648997b 0x131c048844507d1 0x2440a34cbf825a 0x330e1e784c49983)) (q (w 0x3082662c0e7128d 0xd5c17b4cc78726 0x332e24e84c89993 0x3336340812f12e5) (w 0x4bc66684491459 0x136c2544ccf8d02 0x333c444849d0992 0x1fe2444c681025e))) (q (q (w 0x1f64284887d0302 0x125c25681050952 0x33463378576999f 0x15da444cccf1111) (w 0x313e337857b189e 0x1fe2667c48307e1 0x21e41bb84bb0a6a 0x328a444c3791112)) (q (w 0x2440a64cd381f2 0x2f9266bc12b19ab 0x26643624be58256 0x33661ab83709333) (w 0x325608b812f1929 0xbda66dc6d91269 0x1bf43914cdd8d02 0x81c06081e7010a))))) (q (q (q (q (w 0x314a003c00d000e 0x1a22060c1e103ea 0xcd443f46fd8daa 0x142c2544c53908e) (w 0x33860fa82f299bf 0x2aac274890f1129 0x23e45538665122e 0x295416e8047064e)) (q (w 0xaec444881d0216 0xec022814a99c7 0x17402f8bea99cb 0x100429f4beb8d02) (w 0x32b4621814a99cf 0xe4c43a837506ee 0x2fac0a64c439112 0x310c648887917d7))) (q (q (w 0x1e5461c85589887 0x243c040887d09d2 0x211c19a8c49186e 0xc0c17f885f0dba) (w 0x18c43528c4305f6 0x1e56444839310ea 0xbb261bc67b13e9 0x31140a64c3999b2)) (q (w 0x1e563ca8bbc9887 0xbec17f8c5310bd 0x1c61c4bbd86ea 0x16245df81e104da) (w 0x21d44428c490b0a 0xdec1bb85c50b5a 0xddc0604007826e 0xd5c14483708183)))) (q (q (q (w 0x6d406082ed043a 0x1c1bd83750ad6 0x1e544478c4d108e 0x338c43e4007977a) (w 0x2a9c3408879187e 0x2ef4003885f0216 0x217c494894e800f 0x1c19383350672)) (q (w 0x310c43a4007977a 0x1c44088890726 0x1e563408ca88183 0xdc4442835716b5) (w 0x81410482b30b12 0x39c65682d3059e 0x217c19a837b06ee 0xbfc4238c4905f6))) (q (q (w 0x1c440839310ea 0x1e540a380c11112 0xe4c43a8c4900de 0x1e44480071102) (w 0x323443c85350975 0xde41bb817f0fb2 0x325400388950ff2 0x19ec2dd89f4800f)) (q (w 0x816052814c8183 0x76a3cac8970295 0x55c072485f84b2 0xbe416e41578942) (w 0xbe40e889a28943 0x1c59887b69113 0x13241e58ba6912f 0x27d24a7c67d098e))))))) (q (q (q (q (q (q (w 0x18b24d1c6810b6a 0xa8c32449f584f2 0x192636389a90c4e 0xf42598c67f05dd) (w 0xf9c1f8844b00be 0x2e9e02381da96b7 0x15e45dec57704ae 0x17ec49a86bf0cd2)) (q (w 0x9b40f34bbf8daa 0x292261cc5850b12 0x44416f4c438abe 0x1e2a622c2bb05fa) (w 0x262a629c19f0316 0x26a45be4c91833a 0x8c3c24b7d847e 0x32563e38019003e))) (q (q (w 0x32a624d80ff0df1 0x32b60df83350bf1 0x338e237847b003d 0x131a445c88b059d) (w 0x182c2be4ce9825e 0x310e2d38c4299d7 0x2bba491c5091245 0x33be41e8ced8532)) (q (w 0x31a2678c3a90b11 0x33ce40a81a50352 0x33d629a836112cd 0x1f4267bc5250979) (w 0x20c59a4cf9831e 0x24fe17e893e966b 0x33c60d581a719e1 0x132a527ca4f1061)))) (q (q (q (w 0x293c41e4cfb825e 0x69c2db85a5149f 0x2f7c2574cfd8356 0xb742b98bdf864e) (w 0xbec15d810b14aa 0x6ac349865f0922 0x2f7c16e4cff8352 0x15ac1c28bdf8216)) (q (w 0x197c2488cff105a 0x6ac0d281a905f6 0x293a67fc6930576 0x2cd440885a70b72) (w 0x6ac0d38cfd1042 0x1c9c24983b4949f 0x20c42c385890c3e 0x20f439b85ab0e7e))) (q (q (w 0x15ac2f885e50716 0x293c32f882d161a 0x2c00281a9034e 0x20d440c81ab034a) (w 0x33fc3d783d30d26 0x20660898ad08e7f 0x3fc54981cb05b9 0x1a0417c82bb0262)) (q (w 0x20d6099893c8397 0x19d440c81cb0eb2 0x158467888250d02 0x20f417c85ad1062) (w 0x2c3424885e51022 0x293c32f882d166a 0x33fc3d7873f1042 0x6ac0d181a90d26))))) (q (q (q (q (w 0x65c3e841cb8576 0x72c42182bb12ae 0x1cfe0ce87af05f6 0x178c4188bc30c99) (w 0x20b441085690b56 0x6940d38a4f166a 0x290c3d7493d8356 0xa5c3c68489127a)) (q (w 0x68c36c8aef0512 0x1cfc41481cb1086 0x24f2521ccef0402 0x208441e84830db2) (w 0x2bbc59a82890532 0x210c52182fb0f5e 0x1cfe39f88290396 0x210c15d895719f1))) (q (q (w 0x1cfc40882f90396 0x24f408587ae927b 0x1f440bf87f0927b 0x204417c893d12aa) (w 0x72e0e588430e7e 0x1cfe09581270eb1 0xaec67887951041 0x20c4340882505f2)) (q (w 0x20c608588890cfe 0x24f639f810715a1 0x20c617c82bb1062 0x24f617c82bb1279) (w 0x255e17c8831154e 0x255c07b81070eb1 0x20c449e82f303e6 0x1d62418c2f90576)))) (q (q (q (w 0x7cc07f893d9032 0x255e17c82bb05e6 0x290e0e780370441 0x293e4128cf50fe1) (w 0xbac52187590266 0x36408b82f90396 0xbbc033893c85d7 0xaec4ab80d905d6)) (q (w 0x46c67a42eb85f2 0x20943f8c7f112af 0x20c43d782eb0d02 0x290e53a84ae85d7) (w 0x20c641887f10f5d 0x9d43ac81cf0439 0x7b454982ef0262 0x1a0417c88350396))) (q (q (w 0x4c449e41cf8576 0xaec34082f9106a 0x206210ec831104a 0x8fa49ec2f90576) (w 0x127c072831d13a2 0x87417a893d0eb2 0x20943408835039e 0xaec41b81a31062)) (q (w 0x12f20d1c2eb05f2 0x7e452241cf8a6a 0xbae2f18568843b 0x834037810b0289) (w 0x68c40881a5034e 0x4bc527475985f6 0x12f23acc759022e 0x15ac4164831923e)))))) (q (q (q (q (q (w 0x6941f883850726 0xa6441e84870356 0x20840378aef0396 0x1ebc03e878d166a) (w 0x6940d3820d0eb2 0x1afa0d1c1a31022 0x19cc16f41a78a16 0x72e0ea89d68357)) (q (w 0xf623acc49718a1 0x1494366478d882a 0x7c45c848218d26 0x165c22583cc83e3) (w 0x4ac0478144905b 0x29160d18cf2906f 0x166a416c82d1491 0x2e4a527c1f70786))) (q (q (w 0xc043464a758cee 0xc9c4ad4ad18cf6 0x10ac130860c92b7 0x6940d482d095df) (w 0x2f5a586c1a3102a 0xc9c4bf4b358606 0x1b0c28b87d092ff 0x12ba5c8c3270666)) (q (w 0x39c5044b938cd6 0x68c5c888149787 0x1f443358c8a9723 0x291442183331722) (w 0xb343d781a3102a 0x68c40a81a50352 0x33be22285589723 0x53c0a480990e7d)))) (q (q (q (w 0x204417f8b0d01ce 0x210c36c883d19da 0x1cfe5c887af148a 0x62c1b5812312cd) (w 0x1c1c292800f0016 0xb3419980f30e06 0x6a439f8829161a 0x20540d2800f000a)) (q (w 0x872002c7f10346 0x25343e8400b8cfe 0x210a007c33301ce 0x4a465b421d948a) (w 0x180423f86508e0f 0x1ebe24b8aaa8e7f 0x14344a347d181ce 0xb3400782d08fe3))) (q (q (w 0x68c40a81a50352 0x8740028825092e 0x1e00387b6800b 0x1d2a007c37b0ab9) (w 0x10ac62341a386f6 0x6a617e8aa8834b 0x164210ec49718b9 0x19dc616455d8cee)) (q (w 0x1d2e3408c288b23 0x20d23dbc6d51829 0x16b40f848118d02 0x205617f883683e3) (w 0x2fca3cbc5030f2d 0x101440d48258036 0x20a60858ad49037 0x32b241ac5d315e1))))) (q (q (q (q (w 0x198456f4837848e 0x210e33f8a5e907b 0x11024d0c2411341 0xbf454644418a66) (w 0x297e4e88c26948b 0x1672324c5ad0c91 0x2e3a2ccc5990cc6 0x16d45df459d8936)) (q (w 0x110622c8440951b 0x30aa522c67b1489 0x3645144aa985fa 0x2b560118b949453) (w 0x145c088890b1295 0x28c44c687ba9217 0x28c65778170931b 0x71c1684adf8d8e))) (q (q (w 0x794038820c95df 0x19ec180868895e3 0x5bc00a815a961b 0x252a0b7cabb03ba) (w 0x1b1a283c69d0a0e 0x11541ee4b8f8846 0x29f46118a549723 0x42c34586650cce)) (q (w 0x12142ac4b958612 0x125408c84be977f 0x2c3260ac3a917e7 0x15cc1d04b0d8b86) (w 0xea42c24573808e 0x2b6a613c55b1847 0x12ec1ec8c298922 0x311e13c8bb09857)))) (q (q (q (w 0x1b1a466c8cd16a1 0x79a5a8c6030696 0x46425e4c5d809e 0x23c0f98220995b) (w 0xe1c2f385668443 0x250c2554cb78cb2 0x2fa60838be899db 0x2ff60858bfd14a9)) (q (w 0x23f2678c52511f9 0x13c43584cf38a4e 0x179459d4cf98bca 0x1e2c0ca87ce99fb) (w 0x6040c4878899ff 0x33bc2a9418999fe 0x33fe28886c499df 0x3406132826d0c75))) (q (q (w 0x128260dc6551835 0x17a449c44a18576 0x142b58569082a 0x1a6429686cc9a07) (w 0x46c29a88309a0b 0x46c29784bc9a0f 0x34263a383b68a5f 0x1429685331271)) (q (w 0x120423b80189a17 0x343e33784ae9a1b 0x344633c86d50d0d 0x28fa4dfc005137d) (w 0x144464a3f800a 0x26460028990911b 0x1baa373c0050dcd 0x1437b46eb800a))))))))) (q (q (q (q (q (q (q (q (w 0x1bb600286ec8def 0x1cb2379c0050de5 0x14397472d800a 0x1cae002872a8e5f) (w 0x8b2378c0050de1 0x14567422d800a 0x460028010959f 0x24e25bdc00516f5)) (q (w 0x145b64939800a 0x2cbe0028b2e96db 0x3002596c0051659 0x1460e4c01800a) (w 0x16002888a983b 0x2b42445c0fd0ecd 0x7cc1114d138b7a 0x187c46c4d15811e))) (q (q (w 0x1b545864d178c36 0x346e399875c9a33 0x1cb268ec4db0a7d 0x1c8c0f34d1f8de6) (w 0x34860688b370de6 0x165a691c5b115a1 0x34962af81f50b4e 0x9643258453018d)) (q (w 0x10542fb4d278c06 0x6fc2ad8b810ad2 0x96c127864a9a53 0x21c37386fa9a57) (w 0x724379871a810f 0x1cac39081e68df7 0x34b629986d28e37 0x1b4a697c4610c75)))) (q (q (q (w 0x7c3dc4d318a4a 0x34ce46080230032 0xf6269ac6f707f5 0x2e3a69bc457074a) (w 0x6fc16844218842 0x34e633686be971f 0x19c433385b30b2d 0x98412f81709a77)) (q (w 0x27160d789c49a7b 0x1d6c27b4d3f8b32 0xbc37d4d418e4e 0x12ea37dc2cd059e) (w 0x24926a1c533074a 0x8dc1a849258dd6 0x7141664d45845e 0x270e17c89c29a8f))) (q (q (w 0x3526291851f0e99 0x2a3a6a5c2690c45 0x3382547c10705f6 0x4242584ce18cfe) (w 0x1a4c4804d4d872a 0x14d408d84bc9a9f 0x354e0df82109aa3 0xf326aac67f1a49)) (q (w 0x3640a74d5780be 0x4ac39a4d59829a 0x14c451f4d5b824e 0x330a6aec6cf11ea) (w 0x330e33c8c75092e 0x69a6afc5ed1271 0x1cd20d3c5e10bb6 0xe8c582473581f2))))) (q (q (q (q (w 0xbbc60b82f09ac3 0x2e565ca868e982f 0x358e349832714b5 0x1ba2684c6f71a11) (w 0x167c374c2f70746 0x31543f44d658cfe 0x2e9c2bb4d6791d2 0xe7c2be4ba78af2)) (q (w 0xdc41b088089ad3 0x35b60c188089ad7 0x1f1a6b7c50d0aa1 0x2a8c40447c79ada) (w 0x35c60c588089adb 0x29526b9c17f1011 0x35de15d8d7585f6 0x2ff615d82fb17f9))) (q (q (w 0x178419a83331acd 0x337a6b3c3270bb6 0x125c6184d79892e 0x35aa6bec50b1af7) (w 0x92c2b44d679ace 0xcd41b84247848e 0x35fe47b88f09ad7 0x360615a82b71321)) (q (w 0x333428e83231011 0x20261d48a408647 0x51a520c0830421 0xdc25f0c4cb17c2) (w 0x1ac1e74d8386c2 0x36160da82cc879f 0x1a2a6c3c6191271 0x1ab26c4c67b0606)))) (q (q (q (w 0xcd458a4d8b8d26 0x363e2758a3e9b1b 0x2c126c8c1b505a5 0xe842544d938752) (w 0x365e23089ea9b2b 0x12a425681050a35 0x366e08281489b33 0x36762f485e71271)) (q (w 0x15f26cfc29906e1 0x10c0ed4da1836a 0x369619382ce9b47 0x30126d3c4eb0a91) (w 0x3bc5774c058a4a 0x36ae15a82cc9b53 0x1b326d6c1170979 0xe326d7c5290c3e))) (q (q (w 0x34d26d8c6f70e7a 0x14b425d4db38a5a 0x1dba6dac3a90926 0xa441084db78de2) (w 0x2c9c2364db98376 0x7941d98a9e88db 0x36ee1ad8b62964f 0x306e2188c1b0975)) (q (w 0x176c2f0834d19fd 0x1f603e84688bb7 0x1aaa2f0c4850aa1 0x1bda6dec69509a2) (w 0x1ab26dfc119023a 0x17e26e0c697065a 0x18743954dc38822 0x371e14a83709b8b)))))) (q (q (q (q (q (w 0x91431b4dc9866e 0x103c31b4dcb8c76 0x1cb26e6c5eb0d56 0x24026e7c35f06b6) (w 0x35cc3f44dd194a6 0xd9c17a45db8bb6 0xbd64598681025e 0x69a2edc5db11d1)) (q (w 0x35b42ed41a78db2 0x8f411c82fb05ea 0xa646b342398f8e 0xbfc42b81a711c2) (w 0x230411c886d0f8e 0x1cd40a4423991d2 0x23a211ec7c714c6 0x19fc2cf41a7834e))) (q (q (w 0x215c14b8a9711ae 0x17c044808f0f46 0x335c0a68a4b1146 0x1f1c2ef85dd047a) (w 0xbd601d814e847b 0x356c28581090962 0x23a43e38239047a 0x69e46081a711c2)) (q (w 0x69a11cc089028d 0xc8c459423d9ada 0x69c34987c7047a 0x8f608789ee834f) (w 0x161a0d3cd71034d 0x185450e83238ca6 0x1b9c38180f28bb7 0x9ac137858681e7)))) (q (q (q (w 0x177e23085488bbb 0x502381c1df043d 0x18ea39ac071023a 0xdc23d1c43d0866) (w 0x135432f47c782be 0x1fa621c8a5689ab 0x1ab242bc5330976 0x9940f5486d8be6)) (q (w 0x832451c20d0422 0x1a4436648b380ae 0x1a5e34b86ac9183 0xb4a46bc63711bd) (w 0x23a60df88e18666 0xb4a15cc6f30571 0x21b2525c331038a 0x120c1f3486d866e))) (q (q (w 0xa641084a978b56 0x40c17d89549ab7 0x1a5e19586968207 0x24e26b3c29915d9) (w 0x1caa6b6c3af03c6 0x2a644b04b6196c2 0x7f42cd4a998bb6 0x1a445ae82f09ae3)) (q (w 0xbc1084d738cc2 0x175c32f4dd38052 0x1c7c4514dd58bb2 0x6dc19882d29baf) (w 0x2c2634d8b089bb3 0x8426edc69907f5 0x92c2fb4ddd848a 0x17de0df884905a6))))) (q (q (q (q (w 0x3a6efc61d0da5 0xe941d4800f8e92 0xa4c146872a9bc3 0x17ec2db857e9bc7) (w 0x36ae1968daa9bcb 0xd761ac835d0e55 0x2ae26f3c6570d55 0x17ec49a83271b22)) (q (w 0x364602888b29573 0x12fc029804d0419 0xfc42f420d9b22 0xcc41b8403f8afa) (w 0x6c40d782ee90bf 0x6dc19d82d29b23 0x37a615b86f68677 0x37ae1d5807507b5))) (q (q (w 0x37b643386d910dd 0x15da6f7c12b0ed9 0x16842bb4df18cd2 0x37d630481da9be7) (w 0x8fa6f9c55f1be5 0x69c4b2423f834e 0x26760d3899c92cb 0x26a24d7c1a7135d)) (q (w 0x69c1a149a9834e 0x264e0d389928687 0x265212ac1a704a9 0x69c00c4995834e) (w 0x7e0d3801e8033 0x2e1a011c1a70045 0x69c5cb4b87834e 0x2eae0d38baa972f)))) (q (q (q (w 0x19225b3c1a716cd 0x69c6714649834e 0x2df60d38b7c99c7 0x2b52686c1a71a19) (w 0x69c69f4ad5834e 0x69e0d389c49a7f 0x271600380d11249 0xb726fbc0190fb5)) (q (w 0x2ad26fcc2bb05f6 0x1db26fdc26d04d6 0x7c3c14dfd8046 0x333a6ffc0190046) (w 0x37da667c0a50b8a 0xf726fbc023003e 0x8c3b34e01809a 0x2cdc61c4e038032))) (q (q (w 0x381e19a86b09c0b 0x3292704c6570599 0x7c6fe4ca58b4e 0xcc43964dfd8032) (w 0xce43ea4e0b8652 0x382670486ae9c1b 0xb7a565c0a51595 0x183216fc1b1035a)) (q (w 0x5c436280af0162 0x32960e88ca4815f 0x8fa707c1870f0d 0x270a708c2a30552) (w 0x156c61c49c383a2 0x8c00f80249c27 0x95c3634e158032 0x3ec08687849c2f))))))) (q (q (q (q (q (q (w 0xcc46a34e198f56 0x386e1618ce09a8f 0x18ea701c01f1c05 0xaec67046198c32) (w 0x33843388a489c3b 0xb82710c5b31c3f 0x18743674e238686 0x12fc02683da9c4b)) (q (w 0x28ec692404d8756 0xb32692c67f1886 0x18d41b84e278492 0x1ab45008dcf0d9e) (w 0xdc2714c693066a 0x20126a5c6cf1a96 0x99c1b84e2b9886 0x38be30e86389c5b))) (q (q (w 0x37c270fc5ad1c3d 0x37c65ed85b90bf6 0xf624a9c9531c41 0x2cd43b6440f881e) (w 0x1bca718c12b024e 0xa0c51d4e33823a 0x38846708d3b05da 0x1b6c5864d3b83ea)) (q (w 0x88e6ab8222961b 0x15620e6c1cd13ad 0x38d636c8e218912 0x294a71bc6d917b5) (w 0x16e42bc4a538c2a 0x182411f4e398bf6 0x170c36d868e9c77 0x10742a0854e8d1f)))) (q (q (q (w 0x2b0c35f83fd0802 0x38fe1338e2e9c7b 0x8fa657c677195d 0x17ac6af4e4184c6) (w 0x390e3298d029abf 0x391631e84350c71 0x391e2fe83910afd 0x392627f850f1bed)) (q (w 0x88a725c2c90ad5 0xb0447f844b1c22 0x88e0fa8ce11c3e 0x38ba70fc35f1c59) (w 0xec425d4e2d851e 0x38b40028d0b1272 0x165a1d8c2cf056a 0x110c1e84ae795ce))) (q (q (w 0x2f8a717c3ed07e2 0xeac69a4be3870a 0x393e331857a9c9b 0x286a728ca3906fd) (w 0xfa2729c6150752 0x16f43464e55889a 0x36de6db85f49caf 0x120c5658965199d)) (q (w 0x193c23a8d5692cb 0x333e23f85589597 0x1da2347c30b0d1d 0x355e0a68d590256) (w 0x34d272cc12705e5 0x292272dc3b3075e 0x181c4724e5d9476 0x1c4438c4e5f8d8a))))) (q (q (q (q (w 0xcc40e4471182aa 0x373a0e4c2cf05a2 0x143c4724e618de6 0x19a471c4e6389fe) (w 0xd844b04e659c6e 0x11d423f8ad49ccf 0x39945608df10d3a 0x26a45c34ac19c6e)) (q (w 0x2cd445e41f183e2 0x4741d98a1a95ab 0x399614a871a970f 0x38e60d68e39107d) (w 0x214c427867717a1 0x39a61dd859a97a3 0x2a6625e81171531 0x378a735c1bf0ad1))) (q (q (w 0x39b645182110e42 0x2232737c32705a5 0x256c4244e718676 0x16ec343495b85a6) (w 0x272e55d89ca9ce7 0x76a73ac6250b31 0x186c7214e7784ae 0x2c2436986d10c3a)) (q (w 0x15dc6fa857a9c87 0xe5c0ec857a9beb 0x208c0528958872f 0x39e613c800a92b3) (w 0x1daa73dc6531439 0x39f60118019003e 0x269a1ddc3bb1ce9 0x180c11f49a78722)))) (q (q (q (w 0x1a7c5b886c71ceb 0x30f273fc6c30cd2 0x93c2bc4c3d8c4a 0x2b543e1424f974e) (w 0x302e2d08c0a95ab 0xac2460c8c10d85 0x9de06680c504ee 0x38ea740c6f31c15)) (q (w 0x146435f4e3b8d3e 0x19a45d345198c0e 0xd7c4464e838d7e 0x3a1e20888349d0b) (w 0x2b0a744c0551389 0x38ec3634e8b883a 0xd4271dc9a90d86 0x3a2c35f4e8d862e))) (q (q (w 0x182470b89d69d17 0x385e2888e3a93af 0xb326c3c6171b0d 0x6dc3964e8f836e) (w 0x2a3e15d8a8e9d23 0x391a70ec2f91c39 0x16ac1dd4e478b6e 0x88617f82208777)) (q (w 0x345239fc6d90e7d 0x6cc71c4d1585fe 0x2dc633f8b709c73 0x2cb261ec5ab1879) (w 0x124c2974b2d848a 0x249600389248a5f 0x3782684c3771a11 0x174c6af4de186f6)))))) (q (q (q (q (q (w 0x36762e98d9c9abf 0x361a72dc3771cb5 0xaac6934d878baa 0x35ce3368d729a4f) (w 0x35b2111c5ad0445 0x10cc60d4d6d86ee 0x26fe5a289be9837 0x340a0f8c5ad03e1)) (q (w 0x19cc2554d039666 0xd34088851705ba 0x37862eb8de09d27 0x3192693c4791a4d) (w 0x110c2ca4c658dae 0x117c03d8d349d2b 0x3a1e743863a9d2f 0x1b0c363869f1ce9))) (q (q (w 0x14d47334e759352 0x1a7427f8e3c9d33 0x198433682f69d37 0x3a7e04883ee9d3b) (w 0x3a8630d86151a11 0x342a751c24b0c71 0xf6a752ccb308be 0xb4274bc3d91d2e)) (q (w 0x29dc3694ea7837a 0x65c0ce87aa94ef 0x3aae04a81469d53 0x2d0c34f825b02dd) (w 0x14444a585070d8e 0x272c67f416f869a 0xd342888a3102e2 0x31b20b7c16f0db2)))) (q (q (q (w 0xdac4f945078daa 0x157c5de8c0a9297 0x14d453b84ba9397 0xf0c1bf4a7786c2) (w 0xbdc1ab86d29687 0x166c2cc86710c26 0x261c25e83a3022e 0x24925dec5250cfe)) (q (w 0x14944c384bd00aa 0x17ec28886489d5b 0x192636c86311c72 0x25563d58e1912a9) (w 0x2bce4ca8af3047d 0x7c01180190705 0x3ac633486c29d5f 0x1bea759c2831a49))) (q (q (w 0x229275ac2290652 0x203275bc7c9014a 0x203275cc1830d0e 0xca45964ebb8306) (w 0x145c7378e7e965b 0x1a1c4534e6f8cfe 0x3ae633f8eb89d7b 0x3ae436a86d91189)) (q (w 0x6fc4ad4eb9833a 0x1b6475fc50b12b7 0x216c468819d118a 0x3ae675c85a910e2) (w 0x1ec473788e10f55 0x1f042d486d5037e 0x3ae43e587b50f66 0x39be15b82d091c3))))) (q (q (q (q (w 0x1275cc1830fe9 0x3b0652582d3038e 0x1fd2761c11d0979 0x31944614ec58316) (w 0x319445d4ec791d6 0x18745b04ec991a2 0xcc41b589cd0da6 0x1c44e6c2d30652)) (q (w 0x6fc14c8211037e 0x1b1434886ce9d97 0x2122766c8490bc6 0xdac766861d1b3a) (w 0x14cc16983270652 0x1f8428b8ecb0a5a 0x160463288bf10fa 0x3b2a766c18f037e))) (q (q (w 0x142c24285510a3a 0x3b3447188c50f4e 0x3b1c76481990b02 0x3b1e36b868691c7) (w 0x3af2764c8eb1186 0x6fc520889b0dae 0x29044534ebd8532 0x3af614c81bf1d7a)) (q (w 0x3b2e4688ec71175 0x3b2c76488e31d79 0x3b1c42748e38cfe 0x3b1c4334ebd90b6) (w 0x67475e88e310e2 0x202a471c67f11c2 0x1b5c75f4ecb8306 0x3b3646788c31d7f)))) (q (q (q (w 0x6fc14c8a411135 0x200a766cecd1d7e 0x16bc7668ecf8306 0x16be75c819d1d76) (w 0x16bc766c1830fed 0x7aa2d7c8e111c6 0x1d44e648e1809e 0x6fc2928211037e)) (q (w 0x1a7456148e38532 0x324475f87be939b 0x1f2c3da87b30f82 0x10c60845af8b5e) (w 0x15dc6fa825b0d72 0x1ae61c9897b0d0e 0x19dc0ce8ec71415 0x2f6275fc5af0b46))) (q (q (w 0xe4c4bd8df50086 0x336a768c55f0b4a 0x3b4e2d085fb1396 0x380a75fcebf1d75) (w 0x18ea76ac5030a26 0x306414c84610c26 0x1eec28387bf0f92 0x19dc2d186b91d8e)) (q (w 0x157c75f87cb0f66 0x3f44fd45af8b5e 0x27ee313864e8d73 0x277460cc0430961) (w 0x8241694ebf873e 0x30f430084088413 0x3ac433f85ab1cfe 0x3b5e361869d0d8e)))))))) (q (q (q (q (q (q (q (w 0x3b660d881af05e5 0x3b6e4378849119d 0x14942608ea11061 0x2b6656c87aa9d43) (w 0x3b6a76ec1f9047d 0x180c3048455134a 0xbcc28e89af0aaa 0x178c335866d1ae6)) (q (w 0x19fc5398eb10d86 0x1f640024edb8a16 0xdc44d485d50516 0xbcc1ab81f90d9e) (w 0xacc32b81bd05e2 0x3b6c19382cf05a6 0x3b646ec818f1002 0x1f66341830d0cfe))) (q (q (w 0x28841608e4103d5 0x1bac17682f30e3e 0x84410781bd03c2 0x3b643fc880b0532) (w 0x3b7e1af8e249c83 0x160440086d91c81 0x390633f8683061a 0x1f62451c1bd1145)) (q (w 0x46c39a8c911c82 0x16bc08b813d0232 0x5c23ecc11b0fee 0x3422720c0ad021e) (w 0xadc48384bf086e 0x3b443f14ee18cba 0x3b444014ee38fba 0x3b8416881bf0ffa)))) (q (q (q (w 0x1cd464881831002 0x1f640a080770106 0x1de75c8ecd0b02 0x1f6670581bd0de5) (w 0x3b962af85a512f5 0x3b9e30383990af9 0x1a0c1868edb0f65 0xc5c0fc83669db7)) (q (w 0xb3c15982f105e6 0x19fc3da8edb064e 0xc3403b8c910f7e 0x16be08b85af0d06) (w 0x1b4c168861d0fb1 0x284c29a83710cae 0xa64090811f02ea 0x16bc36c87c90f5a))) (q (q (w 0x1ed43e287b3000e 0x16be03b8c910f7e 0x1eb23ecca130f59 0x1dc2d78edb99ea) (w 0x16be2818b8280ef 0x3b025c1c9f5043d 0x19fc4164ee9851e 0x117c31b482d83ea)) (q (w 0x3bb65d885969dd7 0x3bbe28185131c29 0x3b5c1dd8ef18a2e 0x3ac400e882c9daf) (w 0x6744334ef39cfe 0x3bde0ce88009deb 0x74c4ee4ef98306 0x23fc37441d38abe))))) (q (q (q (q (w 0x1b341ab86130b32 0x14945de865511ee 0x3b5c77946e98cfe 0x28ec0fa867f0a16) (w 0x3a742cb8a490506 0x7d433f86c31d62 0x112c5c14bbd8a16 0x23fc1688a49036a)) (q (w 0x2e0e0fa82b30ce2 0x29241d18aaf0981 0x12cc5de8eb1022e 0x19046234aaf8a16) (w 0xe8c10f85550b32 0x241c25f806f0a3a 0x200a320c65d0282 0x99c1418ec11aaa))) (q (q (w 0x1fe4403836706e2 0x47417b8357062e 0x195c0da8641022e 0xc9c16782d30566) (w 0x63c2858183155e 0x342a18bc67f03ea 0x38942b58569082a 0x195c32d82c713b2)) (q (w 0x34b4682895c858f 0x1bb4395861d1c5a 0xca41638aef1b7e 0x190608e81191496) (w 0x4743208ee906e1 0x3343348eec8c83 0x87c12d82590d8a 0x96615381f50cfe)))) (q (q (q (w 0xdfa153ce5d0b2d 0x292453d882d013a 0x6c433882c31706 0xdfc524495d8cfe) (w 0x8d41534aaf8706 0xa9e0fa867f0366 0x5b25c1ceb31aa9 0x2df418e860d0856)) (q (w 0x77c10f827506ce 0x2eda0b6ca211c82 0xc9c4d482d304ea 0x19040a0806f02da) (w 0xa9c1ab8b831006 0x63c3e788070ff2 0x5b60c1880b03ea 0x107409a80610189))) (q (q (w 0x28c430680df02ca 0x8fc5be869f064a 0x7d417b82a704b2 0xa8438140df8cfe) (w 0x289406f822f02cb 0x37e33f81f505ee 0xa1473c84850195 0x34942258069079a)) (q (w 0x26a212ccc431aaa 0x96406f834f02ca 0x45c512814100de 0x1f3c3c5816d05ee) (w 0xc5c36c895d054e 0x142c0c184b30332 0x3b3433f81f5031e 0xb4415a82c681bf)))))) (q (q (q (q (q (w 0x37c03b416585a6 0x324440040df9df2 0x382c760416d8306 0xa3c30e827084b3) (w 0x1c040f480b704b2 0x2de37986ed0e46 0xf541b7883d1331 0xadc25f82cf0746)) (q (w 0x11042c080b7092a 0xd7c1b58ec083d3 0x7a415b8da484e3 0x5040158073016e) (w 0x60c2c0864102ca 0x2de2208a4b0332 0x9c20f4c36b059d 0xbdc08b814100e6))) (q (q (w 0x2dc1ab81e90566 0x201c40587fd1006 0x19fc100850b0ff2 0x60c2d985ad03ea) (w 0x60c3fb80770b4e 0x136205bc0df02da 0x3baa06fc4930d32 0x5b668283fb0bce)) (q (w 0x71c57783891291 0x1430e816c83d3 0xb4c15b81c50dee 0x32dc3a642c7859e) (w 0xc5e25e8acf0926 0x3a0218ec5250882 0xdac32b82b71c4a 0x37a192c2d305a2)))) (q (q (q (w 0x1d2468584fb02a2 0x382c22f87150ea2 0x1b142f18e2d0c7a 0xc9c198832906de) (w 0x192456040df8d4a 0xe541e1837c82a3 0x28c35c83f107de 0x5fc3c387ab090a)) (q (w 0x1eb42d987b1030e 0x2dc76d44d98f76 0x159429683b089f7 0x15402684bb070e) (w 0xb3c16982c70cba 0xb1e52581e90882 0x382c3e081e90de5 0x184c30e82cf1aaa))) (q (q (w 0x5d40bb86d313b2 0x1c3d68121023e 0x1dc26c87c90f8a 0x1f621d8c0b70f6a) (w 0x39fc19382cf0cae 0x1ec41d886d90b5a 0x142c3da80770cfe 0xc721d8c4fb016e)) (q (w 0x1f243dd87c115de 0x16b42d985a7120e 0x1f1400386e90a4a 0xdbc4cc431d83ea) (w 0xad416744d9864e 0xc7618e87be89f7 0x13a41b589ad09b1 0x1f046cb8461058e))))) (q (q (q (q (w 0x16cc2d387c90f76 0x1c37485250b5a 0x1efc18e81f50f8a 0x2dc3da80770762) (w 0x167c3388b3080ef 0x23dc1d1861306ae 0x19fc25e84c11062 0x12ea163c535016f)) (q (w 0x1b4c47b861314ba 0xc9c1998ad8863b 0x183603d86ec8763 0x19060738563158d) (w 0x2e5c00e8e110e7d 0x166c2578625079a 0x19ac34f869d0b2e 0x16b428586610cd2))) (q (q (w 0x87c3138aca8e03 0x19fc0f88e11047e 0x6d43e783470fe6 0x1afc193825f059a) (w 0x16b40fa87010d86 0x3b407384b30c82 0xf4c2b1850b0a6a 0x39c3358a428c83)) (q (w 0x3a2c2aa47038a16 0x142c28e87030e7f 0xbac35f47038ac6 0xb2438181f50e02) (w 0x39c25986410cb6 0xb261e985630a16 0xb245638c330ff9 0x14d428e80e70ac6)))) (q (q (q (w 0x7c1e642c98a16 0x69c1cc859b0886 0x19ac34f869d095e 0x19062d3855f0cc2) (w 0x202c31b86131aa9 0x115432086bf0bc6 0x157c4eb83d30aaa 0x190640185a70a16)) (q (w 0x12cc32081511005 0x14d428e807701ce 0x326c3fe41518a16 0x1f72320c50b158e) (w 0x190461988030c92 0x39c28582c902a2 0x14d428e807701da 0x12c4562890c82a3))) (q (q (w 0x2002164c517129a 0x35920a8c53502a2 0x19a43368691170a 0x19264ab87ce8c83) (w 0x19063488b5d0c81 0x2482380c0e7158d 0x310c6aa83a30c26 0x1f6603b87010e07)) (q (w 0x30aa41ec66b1555 0x189c1d1864f08aa 0x19fc4d481f11c22 0x1ff41a385ad0fe6) (w 0x7c6285883d0d86 0xeec4a684990a81 0x34fa1ddc50b1866 0x341c26086130746))))))) (q (q (q (q (q (q (w 0xd3c1a381f10236 0x16b4285883d0d86 0x7d432484b30776 0x1dc07680e70fb2) (w 0xd1e4ab880083e3 0x1fd20a8c15103e2 0x7c653985e310f6 0x7c4193887f0fe9)) (q (w 0x19ac25783851006 0x1ff20f8c50b0e7e 0x155422a87f516ea 0x142c33584af070a) (w 0xdc436586388aab 0x178c3fa880b0532 0x155436186bf064e 0x14d428e850b01ce))) (q (q (w 0x147407381f11da2 0x6fc50a41f18a6a 0x189e14b82108aab 0x200c3c581bf131a) (w 0x30ec6198ed30fea 0x147429a81f10a16 0x4e405b41f180ee 0x1cfe50381e10c9f)) (q (w 0xa6456385631dc6 0x3b407387d50fd6 0x20f614c8d528fb3 0x102400f802306f9) (w 0x193a490c39f0732 0x255c3f98e1703f2 0x12ba327c7d90e02 0x645cb80230702)))) (q (q (q (w 0x2da380c409003e 0x8440fc8b6d1c66 0x6fc0418b471cea 0x200c3fe87f30ff2) (w 0x1dc07480ef0fea 0x1f665a2850b1da6 0x39d24a4c1f91ce9 0x25340d7866f16e2)) (q (w 0x255c3ec83bb0b56 0x142c03b80e70966 0xc340f8864f0c92 0x5441a3807701da) (w 0x16b40fa86e882a3 0x5460ce815083e3 0x25221ddc1f91c75 0x28241ef45ab835e))) (q (q (w 0x343c524464f88aa 0xf7c1ee83850746 0xf6c1c28d0e8fb3 0x1bdc02583ab105a) (w 0x12cc3ec845f07f6 0xf741c38e4c8fb3 0x30a41ed494987be 0xfec37b83ab097e)) (q (w 0x19224aec94908be 0xe845c9464981da 0x312409d8c40931b 0x2b3c21c87788277) (w 0x12ba3bcc4c11062 0x1bdc1d083ab14e2 0x3341fd80ad0162 0x1e2c10d821908be))))) (q (q (q (q (w 0x6643ec864f1292 0x3bc0738803027e 0x201c3fc813901d2 0x4fc3ec40ad8ffa) (w 0x39c3fe80ad0b4e 0x1fe440380e901de 0xf0c3378a48815b 0x8662d98883129a)) (q (w 0x39c401813f12b9 0x1fe409c80e901de 0x1a4176421b900e 0x169c6218b83105a) (w 0x1ff4056821b0abe 0x14cc40587f30432 0x39c259852d0a6a 0x2b632481f50a16))) (q (q (w 0x110438183171005 0x255c40587fd0272 0x86e63e8b4501de 0x86c2d982a70431) (w 0x1b8c0738649015a 0x3a92056c07702a2 0xdc41af835b0d96 0x4fc10882cb036e)) (q (w 0xb2c1b842198532 0xa6409f83570422 0x1ff210dc8131b22 0x202c40387f90432) (w 0x1cfa10cc5350fea 0x1fd440587fd0532 0x257a10cc21912ae 0x12c0fe8d0906a6)))) (q (q (q (w 0x1dea153c4910b02 0x2aac24d88830436 0x10bc153421b81ce 0xe5424c821b003e) (w 0xf4c2588aab071e 0x3bc073867f0432 0x1dc371850b01d2 0x2b60568151061a)) (q (w 0x54405686d9068d 0x1bac6eb40ad833a 0x2b44ab87f682a3 0x12f413788f6815b) (w 0x190210cc7791062 0x86e28b86c30b56 0x2b1a153ccf51001 0x12fa1a9c6d71366))) (q (q (w 0xd4c15345ab94da 0x4e403b464981ce 0x141c05680770c92 0xd4a056c19d015a) (w 0x2c44c643538a0e 0x145c0b88e41015e 0x145c64d82c8815f 0x19260f08b308163)) (q (w 0x193e28185131bed 0x1c0e29684930979 0x124c10c8e890975 0x3ca39fc0070a5a) (w 0x310c3d940f3800e 0xa47218e6d0f82 0x12ec1d180f3005e 0x195434c80d10242)))))) (q (q (q (q (q (w 0x284c0bf836119ea 0x2c243e280070b02 0x17bc6e240298a6a 0x378c22f863d0c76) (w 0x48456747d98e9a 0xa403b49498dda 0xb32014c0ad0f92 0x4841d880f3005e)) (q (w 0x33d44ec869101a2 0x1ed40bf83611426 0x1eb401486d90a6a 0xa605680770f7e) (w 0xa2017c9c51d41 0x14c4da40299922 0x1de1d580750982 0x3cc4e284950979))) (q (q (w 0x149403b81970763 0x253614c8dd30316 0x4ac17f808f0299 0x263629a87ce92bb) (w 0x1b4447b86991801 0x136626c836b08be 0x37644ccce8506e1 0x263432084d9135b)) (q (w 0x25743ea82991bb2 0x1f9c3f5804b03fa 0x263609b8007004a 0x4ac504ccf50ff5) (w 0xb3c1598ce1022e 0x1b2c1b84a1585fe 0x11543fa82991966 0xccc285851d0aa2)))) (q (q (q (w 0x28141164a3182fe 0x6f40e1870910aa 0x12ec1d589250246 0x4dc0bf8a31120e) (w 0xad432e865705a6 0xccc07382cf056e 0x28160bf880c8e13 0x4241998a150e11)) (q (w 0x387a384c0e701f2 0x12c1678e710cae 0x1c2446f88590ef6 0x142c4c68333142a) (w 0x3e40738137000e 0x3b7a384c1050212 0x213c1678e710cae 0x1ee4199804b142a))) (q (q (w 0x1c3f088bf1186 0xbfc69d498d826e 0xacc66481649463 0x3b8c6ec8b8f037e) (w 0x4ac0fe8a310faa 0x943f387eb0fba 0x19fc0148137000e 0x6fc768876882cb)) (q (w 0x1fd23f3c7670ed6 0x5fc4058a318532 0x7f417b835706e2 0xb3c15987e70256) (w 0x290e199867f05a6 0x1c240b28333142a 0x3e40848105131a 0x1f3a0b2c02901ce))))) (q (q (q (q (w 0xbfc179811719ea 0x1542384c67f03ea 0x343438089f708a2 0x12c41cd8041073e) (w 0x8e2228c4ab0932 0x1e24228802511f2 0x1fac38487d514d6 0x126c33983d30fa6)) (q (w 0x8e625883850956 0xbcc08b82c70ff5 0x7d417f8979102a 0x15bc57344518cfe) (w 0x263662a80af0bc6 0x1e3c4c683271331 0xa645358dd9035e 0xf4c3af87670702))) (q (q (w 0xe1424d866f0cd6 0x24842278550931b 0xf7c2e8859f08aa 0x51c0378a7b00be) (w 0xf4c33f812b03fa 0x24124ccc4b1070a 0x34450440418082 0x1d9c14c8dd301e6)) (q (w 0x1c0268999131a 0x19bc248867f026e 0x1043398451070a 0x12ac24d84990472) (w 0x1dea026c50b0962 0x1144020804d1332 0x19bc33984b10472 0x142c25584990936)))) (q (q (q (w 0x53c04c87fa809b 0x19fc17f8be502fe 0x8e60bf87fa81e7 0x51c08b82e90b55) (w 0x1e422d5c67f029e 0x16aa14ec299053a 0x8e41cf803b0ba2 0x126424884b11332)) (q (w 0x19cc337849b01e6 0x142c255804d07a6 0xbfc0938e1a809b 0xa9e08b82a68b57) (w 0x2e0c2578a2118e5 0x3384176895f1a72 0x241628b81f505fe 0xdc4348833109b1))) (q (q (w 0x136629a83611426 0x241442782991002 0x4dc00387e10a2e 0x241615388c3117e) (w 0x24144afc17f1001 0x594014804d0dc6 0x19cc2288708809b 0x3852228caab0936)) (q (w 0x7f42cf806d08a6 0x9404883c3071e 0x1d9a036c67f0fba 0x26a2384c7e71ab6) (w 0x33fc0fe859f0c56 0x17c2e8856f1242 0x19fc00e8cc114f6 0x1b40a3806f0e12)))))))))) (q (q (q (q (q (q (w 0x126c337866b17b2 0x51a036caab0932 0x2f6403687098076 0x353467a87fc80db) (w 0x1f9e08b812b1412 0x20fc4528cc11105 0x142c22887e700da 0xa40268aab0936)) (q (w 0x5fc518406d82ca 0x7f417b83570f8e 0x19cc33f82391486 0x5fc40544518936) (w 0x1f9c079870908a2 0x19cc5ec850b0052 0x5940368aab0936 0x257c3f0406d809a))) (q (q (w 0x1b8c44d80b101e7 0x1360b2804d00da 0x1b607c81090f71 0x12f42498acf0fb1) (w 0x24a40bf87f68163 0x1c243ed41658052 0xa45ec8aab0936 0x33044cc886288a3)) (q (w 0x12642288be505fe 0x59455586730cde 0x219c014850b0cfe 0x12440e74165809a) (w 0x45c56b8c310fee 0x134433850b02ca 0x64557404d8052 0x1e5c23f8409003e)))) (q (q (q (w 0x142c4b2855919de 0x5962d585ad0db2 0x380c0e7c0e712b5 0x1e5c23f8701119a) (w 0x142c497855919de 0xa40b28ed30db2 0x337a0b2c04d0a16 0x8c204838106fa)) (q (w 0x1e5c23f801f0032 0x142c497855919de 0x26c0a644518db2 0x88e17f822312a6) (w 0x1afc45d85e30aa9 0x39c56d470997b6 0x24164ad887f0f8f 0x1cfc6a1820d1a69))) (q (q (w 0x197415b8031070e 0x6fc4bb887f05a6 0x39ac45d473f800e 0x2ca4a9c5e30bf6) (w 0x56c21280890466 0x12c40a384990f72 0x1ae401a817102d6 0xccc3f081051916)) (q (w 0x2f0c1694035864e 0x22ec059c1bf10fe 0x19ac58c415b909e 0x272c0da86c505a6) (w 0x56c2fd85a11816 0x24947704035806a 0x197415b8031041a 0x25dc43f873f05a6))))) (q (q (q (q (w 0x213c45f88bb037e 0x93c74a864a82b7 0x56c2af85fb0b42 0x34cc199817f0c4a) (w 0x145c28185130fc2 0x16042598223006a 0x19fc4158631026e 0x2daa01ac029054e)) (q (w 0x59401a415b8e5e 0x11444334035809a 0x337a01ac04d006a 0x1064335804d8742) (w 0x4242d185591c7a 0x3b1c28586d718ca 0x596283867706a6 0x52426f804111f1))) (q (q (w 0x145c0b586b90962 0xc9c19987e1020a 0x360c40042239056 0x16c45e882990446) (w 0x230c2c08c370606 0xc2c65742238a0e 0x5941118866849f 0xd601484b3006a)) (q (w 0x83439f89c51dc1 0x197416980311426 0x25dc0df887f0cae 0x41428b8ade8447) (w 0x19040d783ba89bf 0x14943e785170d86 0x1f3c08282c88777 0xba164c18b032e)))) (q (q (q (w 0xadc4a68dd3009e 0xb3416982110416 0x3142017c2990316 0x17ec1c985b719a2) (w 0xb4c15b8b2e8c83 0x259624c84a88e7f 0x196425d498d8a06 0x1f1e3e3887a9333)) (q (w 0x6cc20484990ce9 0x94432649c58362 0x45425746038c06 0x8c00c801f0702) (w 0x272e30389210812 0x1afc6188bb50951 0x28262e0868693ef 0x27de330866513ed))) (q (q (w 0x2f6c6f8869d1241 0x28c61848b94942b 0x1c26482866b0e11 0x178c257838510f5) (w 0x1b0c3638a438cd6 0x256c0738709064e 0x196c1758bd48e13 0x142c48289770cd6)) (q (w 0x290c36142eb837e 0x39c175832714e6 0x2002175c50b12b6 0x39c55c4a4382fa) (w 0x368c2574a49895e 0x11c52a4a5d8afa 0xaec17d8bfd17b2 0x290c3f04a6d8216)))))) (q (q (q (q (w 0x13045308aa09487 0x144c6994a618752 0x18a411f4a718a06 0x19a434f81cd1c22) (w 0x1c02314c5b90bf6 0x1c063cb890d0c02 0x2f6433988190741 0x142c48b810b060a)) (q (w 0x142c618804c9033 0x18a63148a14809b 0x167a50ac37d0951 0x7ee31581fb0792) (w 0x31fa1e4c0d90229 0x1edc49a8a8d0cd2 0x1ede2da85fb17b6 0x132546c5170fc1))) (q (q (w 0x19ac66f4ab98cd6 0x44c53986c3176a 0xbac75c4ac185ae 0x142c6778700958b) (w 0x2b062858ac08e03 0x1f02565c49111e1 0x2b666c48ad79d9e 0x142c74584191571)) (q (w 0x2f6c3308ec695b7 0x2aaa56fc50b0b6a 0x2632577c50b1906 0x337a559c69d1566) (w 0x142c49089cb194e 0x2cbe20483809397 0x8f43358519003e 0x24844e58cdf0d72)))) (w 0x91c59149cb8a16 0x2e044bb8b3b070e 0x502123c55b037e 0xb3181ce))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,2150098844208105591415719610859524),(3,548888),(5,1071984270167023791),(7,262474119626695511910847709250),(8,25994340227052891329839108),(12,119860593524869),(15,119860593524871),(17,119860593524883),(18,702641815212294172),(20,1139537711398584407),(23,279803768539625310827602804760),(26,1139537711398125655),(30,8154397711225463095432),(31,71335072983970160288530573),(32,66498963746516190161420421),(38,9335079445721226248392),(54,1008890439170834528),(59,4169387546856986583047),(62,6815127335798129937043953392230409),(63,756683907134595081),(67,178283314408939000453610389508),(86,9335092931777203462169),(87,626470203840195417751099179153),(88,153825244025970263507600978411076511252484),(89,990847447385677865),(91,8523224515651023069206),(96,136904567234713),(111,1551072579662765529931485443832967524080954479226118176786),(121,15033663584),(122,683358618754315172137842835460),(129,139100368904345),(157,391853304252145685),(168,252559716803036370987714134020),(171,8080475631340185878675),(173,277332120402588641210264829996),(178,9335174024612942626969),(179,1035950524204638342),(182,8275502925988131232969930811449410),(183,76472970819332340091953300),(196,10470162529),(209,218259904036963),(210,138554573168781),(211,1040433780048076967),(212,136901949825159),(213,950360688592978068),(228,88255274419400942389723140),(229,9335097462319832539309),(230,9335097462319832473769),(231,77380587498711402630520873),(233,1044962122512277637),(237,810742502202318980),(238,1026915284316102788),(239,1026919682631049348),(243,1324083581899038726),(244,454903698095767557),(245,1324114368627269638),(248,1085494515131490391),(253,9076838540037728886919),(255,1035923583082487942),(258,905324691513876630),(260,2213848006566183337993),(262,391858250309730311),(268,277329399876705093782939549700),(269,633901773564576404450208104535),(270,136904097587350),(272,1044928033289609351),(273,2271892349728650622422460529975320),(278,1769972931565568044),(284,80273342496797),(286,125908846616709),(287,102266259734690),(291,168798665274064746967821121270812823142441),(295,136904701190297),(297,563012083211083824),(298,633901471333153050184327495884),(300,1000287592003346619396503273478),(307,8187682863),(312,32040260759362776038801414),(315,72543223797123918272233608),(334,92368641335345),(339,123155436535895),(348,19949416080169151068422148),(355,8523224515650552848406),(356,9445872508401712570465),(365,76171587928187214358814888),(367,101167217795220),(373,77380587593328776247156777),(374,104465954029718),(378,887310291930611845),(395,18777495625972224684323762183325532164),(396,1135011022027194523),(398,74357461319966529617059902),(400,1108009767241474203),(401,67627347927078),(402,279806487847924658102794764292),(413,238715522013962260),(417,851279847053607069),(419,123151745474585),(425,1139547610426384532),(430,1783483730783207455),(441,80273342496835),(446,887298196832829572),(447,896305396087570564),(448,950348591616016516),(449,124804368744580),(453,1459208065542299652),(454,1459221259950268420),(459,8560320698774204096645),(464,1026932878649892996),(472,232759022629158868273273552900),(474,12027664488512367419398),(475,12027736546106405347334),(477,5192923326018621569210251198316572),(483,1013428127551135879),(484,6641530511650326749316),(486,963883583378350214),(487,1035941177416278183),(488,1035945575865442438),(509,15053020595190753755202),(511,923326993851793540),(513,932334193106534532),(515,986377388634980484),(516,119860593524899),(519,418877101442646084),(524,140754468610253),(528,1153060606586691772),(541,4058707082415199346758),(543,1121531560635736217),(544,62128246087753),(552,16980517089),(562,62129789542417),(566,2271892347914856037619194541916176),(592,103366241099924),(611,122060220711062),(614,115462211010693),(618,441403896880578610),(620,42041297776617256470854164362681516063),(623,77380587588826831726551193),(626,8560329692229227577479),(637,32989308690452),(640,1153045214363574429),(643,139104932995303),(652,9445872513899338244253),(656,6510305342),(661,62129319976991),(663,50033617788953),(682,486444289120182313),(686,9187550532977523703905),(688,15436906723),(697,1049450876786745509),(712,9224493560170953719986),(716,1071984270166769830),(718,125357748822163),(725,127004935659667),(727,1139547059999326328),(749,62129319952422),(750,56631426015279),(751,508960090515800137),(752,1013431976714641553),(762,13429734148748914294828),(763,901257829432690471489281269780),(764,13429788191944442740780),(769,77380587593335930254500013),(774,119988581118646823786979334),(775,1135039063399170220),(776,1135037413527748780),(780,508963388110798895),(785,13503521126143398363182),(787,22542404427784),(788,633901773933556344464889684130),(790,131957436039342),(791,131407076245678),(800,1139543212245459092),(804,1040435979876712487),(807,1139532215585505332),(839,1121528813467279513),(843,8389492795),(849,138555311210682),(860,16979828883),(883,1751936540138848260),(884,1044962118283829335),(885,1769950938648330244),(886,1787965337157812228),(887,8855464086055177527368),(888,1751958533056086060),(889,1823994134176776196),(890,3318039),(891,1842008532686258180),(892,7748447747163028619411),(893,2028404386586195586886435954900998),(894,9335174032860353724600),(895,3350793),(896,77380587593330433837301908),(897,6107619350),(898,3350805),(899,1040449724912705683),(900,5192923329040751794923474742845481),(902,1134991228737126452),(903,3350807),(904,10810197383048111292443),(905,2875675),(906,3318043),(907,3350817),(909,32038674249289998237229062),(910,3186983),(912,3252519),(914,3350823),(915,14352044320389790793794),(916,14499618272979467206722),(917,1783483730447679532),(918,1819512527466643500),(919,1842030525603495980),(921,14794766178158820032578),(922,391835709247488007),(924,3252549),(925,3318085),(927,188188649182051792399852929030),(929,3252551),(930,3318087),(932,14942340130748496445506),(933,14430027911),(934,14610298737421724516418),(935,3318097),(936,3318109),(937,3318111),(940,125908511432852),(943,80273342496875),(945,12950091770787864870978),(947,756685010740740136),(948,1026900988382969956),(949,900800198816596040),(950,1134987379439861884),(952,3285357),(955,13540387581146570522690),(956,2271882443789968128269842401902596),(957,1080944183911415920),(960,963850593599782998),(961,1035908187637710950),(962,684627416702812184),(966,490936345016475718),(967,657604719426961424),(970,564561413225786108994502443156),(971,1153060609002791112),(977,62128782958640),(978,131951059410985),(983,139103322169492),(987,77380587629366377950445736),(988,1008886589873487968),(995,66498668197759851270840341),(1000,139103322169365),(1004,8032114009534794968867087099314217),(1005,810728206269186100),(1011,8117256526198116900936),(1012,68725785616455),(1016,123709487816852),(1021,80273342496798),(1028,463922444504735782),(1032,968375086901174407),(1034,92919001415815),(1036,626466576952074130418507784345),(1037,113811198795911),(1039,69521167673649961417113753),(1040,68726859505751),(1042,9187514494832574906515),(1044,8117382633035467374724),(1046,70126220951341722898866310),(1048,60479448473622),(1050,307042076661112988414421516332),(1051,110016271317446433922424869),(1053,54429382639636),(1054,508962286787174408),(1057,70428452356703584194543766),(1060,486444288650321940),(1067,68725315878991),(1071,34088417624109),(1072,1031448572636463213),(1078,68727664844845),(1083,8449514099453962723388),(1085,486444289657053225),(1087,454900949786730537),(1089,9335065921724982919302),(1091,138548934582325),(1092,125906229469332),(1093,6198813155830516449320),(1094,2150098844208105591415721020260358),(1096,1085493419378811016),(1097,1116972980930379896),(1099,4899495977),(1105,88859811116179601865359365),(1113,319778115947659271),(1120,9445872497403911585886),(1126,1026940575633997924),(1131,1080924390957080656),(1136,1324114368627269641),(1137,18777495628450220752054262204144623636),(1138,1117012568181407864),(1140,454892702174257172),(1144,463922444504809545),(1145,463924093772251215),(1146,8389378110),(1147,6308913214),(1148,887298197302730884),(1149,108313439240333),(1150,463922444504735766),(1151,1071984270166614182),(1152,67077793439806),(1153,1116976830361927800),(1154,633901772789718529926966452265),(1155,51682885394454),(1156,10201063448),(1157,140754468380829),(1158,1153060608667254932),(1159,8389361724),(1160,115462211281029),(1161,1153060609405583580),(1162,60480052568134),(1163,120960373399705),(1164,7674552683927042113669),(1165,8707894651363880632489),(1166,1040449725517078678),(1167,7382745171),(1168,125908712800453),(1169,123709152665801),(1170,1106912743459221716996),(1171,1121528813467541688),(1172,84122639171612),(1173,1112492474403037332),(1174,112713432014996),(1175,1153054010859290825),(1176,16712007864),(1177,16711753897),(1178,9445872508951536042172),(1179,1080948033208582196),(1180,262470492037476332793191841836),(1181,140754200223928),(1182,12148088965),(1183,17181909173),(1184,103366442524819),(1185,896315842521899142),(1186,7933005284632488460420),(1187,14765711508),(1188,982952804159415149939734495236),(1189,67624193400852),(1190,34155733464316876345770005),(1191,8523395679379461947524),(1192,15089571773478917521414),(1193,626470506403799751644104007721),(1194,76471347307679524845748248),(1195,5838725145),(1196,8560118005452340666440),(1197,77380587498685011130130452),(1198,11342651527),(1199,15033171997),(1200,62129319952446),(1201,8523301086745796616327),(1202,14765744324),(1203,51682885484566),(1204,689133764974657566),(1205,118209849352345),(1206,68725986730013),(1207,454896551270359060),(1208,14362091606),(1209,135254830145686),(1210,136901613223960),(1211,454896551270432809),(1212,828755250706063493),(1213,1044961022799585444),(1214,9076816018191838306482),(1215,103913848479780),(1216,68725651243059),(1217,136904768807093),(1218,45633759518740),(1219,53332153090118),(1220,2271904730338006202848682145497134),(1221,10201341976),(1222,16980336836),(1223,90712930852902),(1224,2150190453584585897409895756611588),(1225,76171182117838041390874820),(1226,1139514621721690274),(1227,454892702644117542),(1228,54432134520902),(1229,115461875466333),(1230,76171182117838041390874757),(1231,508960089106333764),(1232,68726255132717),(1233,1121528813736091801),(1234,62129655382057),(1235,9335097462319832735945),(1236,1139514621251829917),(1237,454917442998018089),(1238,262463237818372265676424511494),(1239,69823804956923239918264470),(1240,9335160511064878760114),(1241,140754200355045),(1242,62125158744072),(1243,7342313101425507639321),(1244,360328107062009881),(1245,68727664943149),(1246,328801260268757017),(1247,4501510013224797978668),(1248,563017029805252677),(1249,125906699329705),(1250,1126035160598937763),(1251,136901345706132),(1252,563012082606833717),(1253,633901773121827541579378098328),(1254,77380587588826833874542796),(1255,9187505472788638302376),(1256,828761849185280148),(1257,136901815607460),(1258,136901949825174),(1259,77380587552798587014054061),(1260,6308741171),(1261,14362091615),(1262,1044961022799282309),(1263,3726571094801937383449),(1264,563000534983155732),(1265,98410317651988),(1266,562979093835128857),(1267,4612100382582011830297),(1268,563003283292266521),(1269,53332488675408),(1270,1107989974287040563),(1271,125908846542981),(1272,137455464104083),(1273,67623992074260),(1274,131957436039345),(1275,9445872512250003816648),(1276,1121531562716111001),(1277,77380144830941916288123055),(1278,563017031214735452),(1279,8389378079),(1280,563017031214342189),(1281,1121531562716209305),(1282,16643981341),(1283,328789163828887577),(1284,1153058410315260105),(1285,15033171993),(1286,1008859098927800343),(1287,8560226109437798293637),(1288,14430011540),(1289,8187994143),(1290,8117513237424191357060),(1291,1044962122311188646),(1292,463918595274170393),(1293,495452589698629654),(1294,67077793439838),(1295,131954214576296),(1296,1564845),(1297,1121523316177813639),(1298,117657945956485),(1299,1135012122142802076),(1300,1108003719121903763),(1301,14430027923),(1302,135254360244374),(1303,9150584977888807780472),(1304,1153058405952585881),(1305,60480052568102),(1306,1121531562515046584),(1307,68916889132202542184505492),(1308,1107994922089595015),(1309,131957435981998),(1310,8117414164280978415764),(1311,33551491928950896100589612),(1312,328789163828871193),(1313,123155772080153),(1314,1121521663688900758),(1315,136904701452472),(1316,633901773564567414846697013301),(1317,55528894341140),(1318,62129320009766),(1319,74357498236005667703169159),(1320,828761847507263621),(1321,67627549253702),(1322,828761849185206425),(1323,8389509214),(1324,1153054010859249871),(1325,563017031214735420),(1326,4787215711312213245700121644335272),(1327,66498336498684085033828500),(1328,609122116483614184726271287369),(1329,101165338640517),(1330,13154549853),(1331,136904701681848),(1332,846777897163571353),(1333,508946894631018513),(1334,9335079445719279796377),(1335,1040435979876712623),(1336,1139533865859792992),(1337,1153060608667295932),(1338,136905372786872),(1339,74357498236005660052045855),(1340,68725315715103),(1341,9076843046387410083975),(1342,115461875736729),(1343,68727060881502),(1344,118210654806169),(1345,1067447680156934276),(1346,8389492828),(1347,8892371100950437871782),(1348,1040432680938946695),(1349,463918595878494230),(1350,1139533865858891804),(1351,125906229338245),(1352,1108016912322150575),(1353,1107986675551035542),(1354,62129319837744),(1355,8892371098750475092164),(1356,6788910782514165637202),(1357,62129655570480),(1358,563012082606874641),(1359,56631627399206),(1360,463926292795432998),(1361,8389320735),(1362,1080961229026295973),(1363,1107986675550830740),(1364,9187505487632045244551),(1365,139103322128532),(1366,8892375604550803497161),(1367,70126220694607953212260484),(1368,9076870068535266418886),(1369,9445872504553489531099),(1370,8389509182),(1371,1135017067729715261),(1372,9335183030162929844424),(1373,125355601207437),(1374,140754200363223),(1375,136904768676024),(1376,633901773084934043534945067157),(1377,77380587633869427754893516),(1378,633901773564549371853569171481),(1379,9445872508401713160340),(1380,756688860038086696),(1381,950316152532951113),(1382,8486403092793753395252),(1383,119989355976491107170304004),(1384,16712007849),(1385,950367834143244420),(1386,9335174024054931456024),(1387,15302066276),(1388,140754200330340),(1389,77380587588826834210005192),(1390,4612194980714644938793),(1391,9445872513350387933409),(1392,563009333827960868),(1393,508960089106317320),(1394,1080994217999302821),(1395,609136625549358410579149946928),(1396,626470203840285498541820240044),(1397,1130538760830238870),(1398,7584178224),(1399,9445872513349582594196),(1400,463893304023654407),(1401,77380587498728999716487330),(1402,1026918033095172228),(1403,1026932878649893029),(1404,120960373399709),(1405,139102315258013),(1406,9261373528722122129470),(1407,7674777890300112208007),(1408,139102315454665),(1409,62129319985222),(1410,62129320009798),(1411,34155881006742070077235208),(1412,6308716575),(1413,7584178256),(1414,136905372737705),(1415,115461875015701),(1416,563012082607079492),(1417,16912310332),(1418,68727060865084),(1419,138546787393561),(1420,14765670421),(1421,68916889231292180689494173),(1422,68725651243067),(1423,508963389318750249),(1424,103366241058964),(1425,307042983687519092713074475052),(1426,307042983687519092713074475057),(1427,463926292795170823),(1428,2271892346101135253292025345753104),(1429,127008492937417),(1430,307042983687456032970898808878),(1431,65894242622850078675615876),(1432,81915294171144),(1433,7181475876),(1434,139104932864153),(1435,56631425687559),(1436,56631627227183),(1437,59380540940324),(1438,59380540940356),(1439,328785315336847385),(1440,55531578957860),(1441,8523301094991194112132),(1442,876638),(1443,770107),(1444,56631627014151),(1445,120960709066900),(1446,72846340826363998915141768),(1447,1153060609606778989),(1448,9445872508950931742893),(1449,120960708944029),(1450,108312969494662),(1451,454889953395154949),(1452,14966300734),(1453,72241878047169870420320452),(1455,118207567093831),(1456,32040297616812779986280454),(1457,7382483003),(1458,139103052218396),(1459,65894390187793823386845316),(1460,2271899778577775274351287710793772),(1462,1819512527466668073),(1463,139100368961693),(1464,1085495069049110703),(1465,981902380337037398),(1466,360328106927792153),(1467,887253111956381721),(1468,118211594494087),(1469,262471701406026817888745537580),(1471,16846127300),(1472,463926291520200745),(1475,495452589698260999),(1476,9150670547930928717944),(1477,1121528813870309560),(1478,1026936177184374916),(1479,454892702778335252),(1480,114903864623112),(1481,138003474841748),(1484,136901345706117),(1485,14832083052),(1486,99515802632220),(1487,5132058759699407531524040141357188),(1488,115461875736723),(1489,138555311235258),(1490,508966138433806377),(1491,71335183677961894102401192),(1492,8117490733720443977873),(1493,6789217068525882196125),(1494,9298280544712867446968),(1495,68916557090809215412502669),(1496,131957436063918),(1497,563005485335814217),(1498,1067478469435760772),(1500,12027664488512367419431),(1501,56631426162767),(1503,1153045214430568593),(1504,936845489248256133),(1506,68727664902197),(1507,138555311210687),(1508,905331838540906661),(1509,104465952989207),(1510,101165338525829),(1511,62129655570512),(1513,122607224676495),(1514,9335178533710866424028),(1515,139104932864184),(1516,139103322013844),(1517,9445872513900143747292),(1518,5192923331761425261500518847054021),(1519,63475837482206775001423997),(1520,4990042279903893563866238235623572),(1521,1044961018638082117),(1522,9076626844463339307143),(1523,1108007568553951385),(1524,828761847507329157),(1525,968375085223297159),(1526,63778253305456582278062212),(1527,1035950523265114246),(1528,74357424376962982666748038),(1529,47833453633555),(1530,508963389319012425),(1531,968375085223182471),(1532,1049447026616762533),(1533,101165338624135),(1534,1026920232118329476),(1535,68915560935102388437680260),(1537,436899747228942367),(1538,6788964825709895409737),(1539,8892375604550803300525),(1540,68727060865116),(1541,1085497268072390820),(1542,9445854497302611009720),(1543,1121526065091354820),(1544,8117472710526579810452),(1545,815243901531111464),(1546,463918595274121235),(1547,74357424264358696855126184),(1548,120959433744517),(1549,62128246104143),(1550,17614177713508382658974751463701684228),(1551,463918595744276488),(1552,14765711556),(1553,495452590436966473),(1554,125908847050953),(1555,495452590638293065),(1557,66496380738436621734060102),(1558,9224480049372071608498),(1559,563012082606710825),(1560,14765670533),(1561,9445818456959444811977),(1562,120959769223301),(1563,16712007833),(1564,10847149439983603220486),(1565,9335137992517187502225),(1566,9076883578784056991945),(1567,6510272579),(1568,5839020054),(1569,127008962560169),(1570,136901345706141),(1573,1040449725517054102),(1574,55529833930793),(1575,70126147096801536703266948),(1576,125908175888532),(1577,1179745),(1578,1139548160517439645),(1579,1062977070777835684),(1580,1153045214564835473),(1581,1108003719927685270),(1582,1324083581899038729),(1583,9187325324955051303060),(1584,74357203052067294224728214),(1585,139102650605716),(1586,1139547610426384585),(1587,14094540948),(1588,68723033915428),(1589,1121531563320549560),(1590,140754200436967),(1591,135254830145734),(1592,1108007568553951367),(1594,136904097587335),(1595,1121531563320606945),(1596,1121528813937500375),(1597,9335137996365948010660),(1598,6308945987),(1600,1153045214430625887),(1602,81917643235378),(1603,9482765972356923302041),(1604,139102650998985),(1605,139102315061401),(1606,139102650605721),(1607,8892375592454497796232),(1608,1245281),(1609,132506252353603),(1610,981897982155882520),(1611,123709152272532),(1612,1153045214564843677),(1613,125908846977172),(1614,1031445274437263513),(1615,14765162643),(1616,127008023060630),(1617,125907571474579),(1618,1040457421158785193),(1620,99516138307731),(1621,1135039063399170237),(1622,423386199231766547),(1623,136904701313193),(1624,7584145475),(1625,62129789599785),(1626,15033098307),(1628,120960708747417),(1629,109962437615641),(1630,1085493418707771593),(1631,64987400661665223802036359),(1633,9187514498681872695496),(1634,14765711381),(1635,125908847091913),(1637,1108007568822427798),(1638,14899929241),(1639,1153054010859290829),(1641,125907571515539),(1642,905324690440110215),(1643,110513267875975),(1644,12818284592),(1645,9335137994716412084412),(1646,968378385436033174),(1647,139103322128580),(1649,1013429776953188487),(1650,887310291930628229),(1651,123160269275341),(1652,122060220711065),(1653,8449626711987856973988),(1654,8117513257767505510534),(1655,140752589652175),(1656,463924093772177430),(1657,3800466176181677580310),(1658,5838725142),(1659,53332153090070),(1660,4612194980717128024093),(1661,1108003719927611545),(1662,563012082741321764),(1664,62127776063527),(1665,2292162378722577750530310229311524),(1666,7382720599),(1667,60478978252825),(1669,262472003526792244406432153644),(1670,1013429776952729733),(1671,124809335308436),(1672,1139547611097530583),(1673,16711983273),(1674,1044931881915850887),(1675,131956831281231),(1676,139104932995241),(1677,12876304794493026664514),(1678,123160269398222),(1679,262463237744553761983627837444),(1680,2089330845372795292462036887445508),(1681,16711999657),(1683,626470506219255790949660500104),(1684,901257829432699492432431382569),(1685,8892402627796626940069),(1687,508967237542551600),(1688,60479649800254),(1689,1008926177124515936),(1691,436896997912944708),(1694,1067474069576982676),(1696,262472305979671133941301526556),(1697,47834259382345),(1698,103915929854108),(1699,55528894382125),(1700,119687567288493311217205314),(1701,110621214004751793209720892),(1702,120959769190533),(1703,68727060881470),(1704,47834258989081),(1705,454892702644117512),(1707,8412544044064759119972),(1708,101165338615944),(1710,2535603288958688493228051057180703),(1711,309519165997544756919495245870),(1712,109408991109221),(1713,103912238358629),(1714,589329282504707858800415850583),(1715,7584178217),(1716,1062975421308764293),(1717,68723637919792),(1718,17614360255194815450199064448174727207),(1719,123709957996701),(1720,9076843046387410583687),(1721,138001058545758),(1722,99517749035161),(1723,12148048025),(1724,139103322169540),(1725,14765711493),(1726,139103322169477),(1727,463922444504735806),(1728,2150190453584401461496005454520324),(1730,90713736257586),(1731,279808000370424893023302664236),(1732,17181909145),(1733,8389492796),(1734,68727060865077),(1735,2535576054278599099717986134999084),(1736,135252682408099),(1737,508963389520404553),(1738,8412706204991989809284),(1740,76170591758966841065111705),(1741,101165607100566),(1742,279807395833728110513388732462),(1743,62126568210473),(1744,1062975421309026341),(1745,810742502202318997),(1747,563003286044237904),(1748,454892702778204165),(1749,68723436593188),(1750,83019436843090),(1751,67077122302031),(1752,30225949706249592599789572),(1753,2150170652891555898194179481714692),(1754,56630956449865),(1755,277331515939669825596911108140),(1756,55528357437448),(1757,901179),(1758,68726725271643),(1759,15089828501747556081668),(1760,68726724976693),(1761,13429788191944442781740),(1763,62126568210477),(1764,68727060545581),(1765,62129789599789),(1766,563017031214809165),(1767,222108462866476),(1768,508967237945180222),(1769,26391030702085),(1770,7181320242),(1772,29140078370836),(1773,15053097165180512075842),(1774,490917101146767368),(1775,62128715710511),(1776,30226798351064124178899015),(1778,9335137994714801275044),(1779,68726725247027),(1780,15089733919010300411908),(1781,391853304319385607),(1782,9482765963555997745204),(1783,9297848146915528573052),(1785,1085497268072390852),(1786,626467786025566774630070681732),(1787,981897982156111924),(1788,103366240968852),(1789,8388993063),(1790,1135026966690889852),(1791,1035947774888738918),(1792,360328107061862407),(1793,981897982156013608),(1794,10847149439983603220503),(1795,68726725247029),(1796,563000534983155748),(1797,1819512527668027438),(1798,756690507694317608),(1799,83572547641368),(1801,10847149441632870662150),(1802,981897982155915292),(1803,77380587539285585618550941),(1804,6678405983748827086872),(1806,127005741097110),(1807,8187772975),(1808,1153054010859290769),(1809,54710461162168716744695956),(1810,67077793103919),(1811,490925348289396781),(1812,1819522976518586421),(1813,1031433177661227038),(1814,7584186415),(1815,70126184003803232857030790),(1816,9187491942746289111164),(1818,1139543211977179281),(1819,9335178533710396661980),(1820,1139536611148849264),(1821,77380587539282836839481501),(1822,633901773896658352168423358678),(1823,67077793480751),(1824,990895282651799685),(1826,62129655373872),(1827,1085493418036633764),(1828,9335065932723052249140),(1829,3726683693039764267029),(1831,1112516666678870180),(1832,74356280539201229489848452),(1833,508963388580765718),(1834,7674777890300112265352),(1835,1121531562514907305),(1836,9076626844464211763347),(1837,262474421489161483201370275844),(1839,5132068674705365723200650558799992),(1840,32038969473756369778688004),(1841,9335169517714511872120),(1842,279806487552758744023833042950),(1843,62129319952415),(1844,74357498236005668106084518),(1847,29139474219027),(1849,1153058410315161801),(1850,77380587593326032367927453),(1851,851279296895164548),(1853,62129319993438),(1854,981897982156275784),(1857,5192923327529889708908190853595304),(1859,20605326119331164229889256190315462700),(1862,860291444757594268),(1863,270245118056177705),(1864,122105418752059091603234853),(1865,139100570427549),(1867,153825243944818340661019213899207897399302),(1868,62129319895071),(1869,77380587588826834210087126),(1871,8560226109437932413063),(1873,508967235126427693),(1875,238718270792957957),(1876,10470228065),(1877,689133216293068933),(1878,29319661228435246678163460),(1879,124809201172684),(1882,247607957310054215329660420102),(1883,8855198339041673674776),(1884,11274616857),(1885,16643981337),(1886,76473634933637040980099112),(1887,1044961022799741061),(1888,262473816140686350512724017158),(1889,423386199231766535),(1890,11275083816),(1891,1139547611433074913),(1892,76473634969701022371283040),(1893,16107044889),(1894,12080021529),(1895,15301640217),(1898,1139532215585407016),(1900,135252279582870),(1902,1040433780048060578),(1903,8188207151),(1906,127008962584740),(1907,1139536614974398628),(1911,1139532215585308700),(1912,139103053660188),(1914,123157382332441),(1915,15032631321),(1916,1835033)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2507701,get4 s2507701 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2507701 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1bca579cb5115e5 0xadc0188b6d041a 0x21fc169865d056a 0x2cce0df8b3312ee) (w 0x91a5a8c0351179 0x309c32e84930c3e 0x37a41234b5d91e2 0x284a123c52d07f6)) (q (w 0x212c3fa88f10caa 0x2df60c587fc96d7 0x30fc2928b6b16ba 0x2e0e6a3871a96d7) (w 0x2daa5c2cb490cba 0x20125b5c6310d4a 0x86c3e74b958316 0x4dc11183270316))) (q (q (w 0xb143188b950052 0x86e0cb8525168a 0x3b12111cd43137d 0xdc210dcb6b0436) (w 0x309c19986cb1666 0x145c45e87e116ba 0x213c44d8709006a 0x18c4352821b10fa)) (q (w 0x62c401421b858a 0x86e10d88bb1667 0x2dae3f281910f85 0x1f3a5cbc18b0fed) (w 0x2ef60c58bb7832e 0x2f0e10d8b971216 0x2002313c0810c4d 0x242c0794bd18a6a)))) (q (q (q (w 0x86c5e18c0190ce 0x51c24d8bec8437 0x2e4a5e1cd4d0956 0x2e4e4ad86bf01ce) (w 0x276a614cd4d17f9 0x1f9c0a34c3f8966 0x28408285170d72 0x62c6298c910f9e)) (q (w 0xec23f3c3d3032e 0x30a43d543b19ba6 0x242c3fb4c298fae 0x1f9c10d4c479852) (w 0xa9c17d87948437 0x30023cac10b0576 0x145c07947098e12 0x213c45d87090fcf))) (q (q (w 0x11e43c5421b8436 0x1c26152878a88f3 0xd4438487f31c75 0x67c23c86030c9a) (w 0x14940c586cd0c26 0x17ec1628a491242 0x1a7434f86910cd6 0x1fda1a8c93517b6)) (q (w 0xd445ed86911426 0x242c5098bb686a3 0xd465ed869106a2 0x86c1a885171779) (w 0xa96152823e86a3 0x1a441a88a131001 0xd443f3821b17b6 0x1f5c0c087f68437))))) (q (q (q (q (w 0x8340ba892486a3 0xadc48381390062 0x25dc169865d13b2 0x1f52106c87f037e) (w 0x1f1c4ad447989be 0x1eac0ca87868e13 0x249614c880a8f8f 0x21ba49ac90b0f9d)) (q (w 0x233c3f5820d1216 0x2ede62388629493 0x14945db820d1665 0x2ede0cb818b033a) (w 0x18543da88e30f81 0x1dc69782c90762 0x62c0ce8b45176e 0x14940cb8a490532))) (q (q (w 0x1f5a164c3271d8a 0xb2428b87e3041a 0x62c0cb8ec5126a 0xb2610d83270a4a) (w 0x6740cb84790f65 0x1f2426f87ea88f3 0xdac49a8bb689bf 0x1a444d286d108c2)) (q (w 0x149436386c30bc6 0x137c5b281970316 0x11e40ce818b032e 0xac2164c21b0592) (w 0x2dfc361447984a2 0x287432a8a9889bf 0x238e2488dac8faf 0x2874524c65511e1)))) (q (q (q (w 0x2dfe0fd801e9533 0x86c5dbc18b1015 0x2a6c6e1863a988f 0x25344d64c498c2a) (w 0x149414c800700ee 0x201477287fc80ef 0x1cbc3ba8c4900ee 0x1a9401781b5036e)) (q (w 0x14945a38aed0ac6 0xa641b882c906be 0x311c0ce818b0fea 0x24d40c587f7064e) (w 0x2012017c18b032e 0x62c46086150776 0x65c5b281970a4a 0xb240178c470316))) (q (q (w 0x1de08584ae805f 0x2972164c02f12bd 0x19a433585cf0726 0x2a6c2f186bf1d06) (w 0x1bda1ddc6830b02 0x82c07580f103ca 0xfec41a81b70676 0x2a6c682863b0822)) (q (w 0x19ac5a740eb8c2a 0x22f2078c9050aaa 0x3c445d80350776 0x1f84485834f10ce) (w 0x230c14c83270592 0x1f9c017884f0436 0x26445a840f1805e 0x17a415a82b70062)))))) (q (q (q (q (q (w 0x15544bb887f05a6 0x265c16288bf10fa 0x341468142c9837e 0xd3e30a855b03c6) (w 0x1c221ddc02f0069 0x1b1c36185e30cd6 0xb2419987e10a2e 0x213c461829901e2)) (q (w 0x1efa164c21b005e 0xb246004555831e 0x2d42164c02f1176 0x230c14c85e31536) (w 0x86c01782c5109e 0xeec07588bc8d7f 0x1afc3638a71085e 0x22fc43e86a5058a))) (q (q (w 0x86c461829901e2 0xb242b1802f109e 0x15540858df88437 0xeee1a387be8593) (w 0x3c410d82c910cd 0x1afc433421b805e 0x1f8428b890b0d8e 0xbe078802f0436)) (q (w 0x3c6567811f1291 0x86e58d8baf02e1 0x2f0a164cd1b09f1 0x21fa2aac4ab11c6) (w 0x1afe0df89770e7e 0x185c363c3af1229 0x2d5c592856c8c2f 0x2ca460e83890382)))) (q (q (q (w 0x31f416485490336 0x1cfe31886e28e13 0x265c108804f0761 0x86a2fbc1bf0bee) (w 0x1fdc3e7834d0a2e 0x2d1c5b685f71252 0x1dbc0cf8b2907a6 0x1c9c3a4818b0a92)) (q (w 0x1c76286a50592 0x1f9e3188197026e 0x1dfc105872511c1 0x26fc31181bb1b72) (w 0x3540e082b89183 0x156c2c1865f0416 0xdb41b5820d1182 0xd7c25e84bb00aa))) (q (q (w 0x40c61487dc8383 0x704682420d8fee 0x124c5a386990a42 0x1c76287e70383) (w 0x26fa15cc631026e 0x6ee0dd86530ab6 0x105c5a084130ace 0x159c0dd856c8a43)) (q (w 0x14842a48411081a 0x2d143188ec50572 0x30ac2fb89288377 0xae61f98137074a) (w 0x2db415c85f70419 0x13e43ae87510ee2 0x3b14352854909d2 0xfcc5a28631026e))))) (q (q (q (q (w 0x65c0c58b4707ea 0x247c4c3420d8376 0x6ec1068431086a 0x8366b388de8377) (w 0xbc34181bb0dc5 0x86a0ddcc3f0a86 0x17dc3da8111069a 0x67c5b6846b07a6)) (q (w 0x62c2a48b470a2e 0x1d243d587550ede 0x1a9438487270592 0x18c40cb81bb1d8a) (w 0x3b140e08b4518fa 0x28da0e0cc7d0c62 0x86e28b8111069a 0xa43e1861f0d8d))) (q (q (w 0x7040ce87ab0436 0x21ea0e0c1970376 0x15243da8411081a 0x6743d585210436) (w 0x6ec76281c107e6 0x1b8c2928631032e 0x2ccc2a1802f0d06 0x1b3413786228377)) (q (w 0x86e32a88f70383 0x1de215cc1050961 0x30ac03d83a9096e 0x1954366826f07be) (w 0x1244257838511ee 0x11ae082855487e7 0x1302290c1b51815 0x23c41d486591c0a)))) (q (q (q (w 0xbc341873e8aab 0x4143e745678a86 0x1ecc4ab87f48adb 0x125403a86e68bef) (w 0x1d6c25d83dd005a 0xb2427c83a51a6e 0x1ba40fe80248593 0x15dc756839f019e)) (q (w 0x8642d0855f096e 0x12de1d480070fca 0x1ba21f9c10507e5 0x15dc0678b5503fa) (w 0x16842af8c0b1d5a 0x1ec25b83f3100a 0x104c1ec83df0752 0x62c35285490592))) (q (q (w 0x3b140ce8007032e 0x33e5a281bb0bf6 0xf543f285210421 0x2cdc09142c98752) (w 0x130432c84950436 0x2d1c5b682c90976 0x201210dc77d168a 0x2db410881b51816)) (q (w 0x17ec1d483d5168e 0x18341ed42c9968a 0x125425783851bd6 0x41416484bb0922) (w 0x1ccc3a6870b0436 0x33c22b845d0e92 0x67400381970316 0x2d140dd85fb1d8a))))))) (q (q (q (q (q (q (w 0xdb40dc8210819f 0x12dc36889bf00f6 0xfd40cb818b033a 0x6e624988f10976) (w 0x6d460581031599 0x1dfc39281eb0416 0xdb41d886231bb2 0x1b4436689bf06be)) (q (w 0x65c0c5819d0372 0x15447883f50bf6 0x1a6424984bb097a 0x3b140dd80cf0373) (w 0x1ccc385821a819f 0x10bc22e81b90e92 0x13a428b8eef0a92 0x1c0cb818b019e))) (q (q (w 0x6ec2fd8ec5033a 0x33e0c587fd168a 0x2c040488d27003d 0x19bc1c181db0f12) (w 0x15dc0858109020a 0x16dc6f28641131a 0x17ec067839319a6 0x202c0cf81970376)) (q (w 0x30fc64885670316 0x6e600f8380819f 0x20120ddc6151a09 0x35346ab41f183e2) (w 0x1bd4091421b913a 0x130402984950e46 0xea440488f10aaa 0x33c100818b03e2)))) (q (q (q (w 0x11ac3e741f1826e 0x145c164c7fd0fe6 0xec60c581970f9e 0x23e40a543f383e2) (w 0x3534082845d8962 0x3adc45287eb05fe 0xc5a235c137107e 0xbfc0674027804e)) (q (w 0x1fec08b8026862f 0x27c40a85ab028a 0x314c4038803100a 0xe9418b8137000e) (w 0x13a40678c2b0752 0x202c2b684610a92 0xec41f9818b032e 0xe8c1d48e2a804f))) (q (q (w 0x13a43e781051856 0x62c40584610a92 0x9c067819703e2 0x2942df83f0828b) (w 0x1f7422a81f18726 0xb2427485170a92 0x9c0a2818b032e 0x175446b4027819e)) (q (w 0xb41c640cf8ba6 0x35220a2c3dd07b2 0x269a164c1450e72 0x276c01343178cde) (w 0xe4c1f540278966 0x12d42c243b18b7e 0x9c64843f38cb2 0x12de2df897a804f))))) (q (q (q (q (w 0xfb227cc0290f85 0x29466983931686 0x3b940d6852183a6 0x7c18b8b008aab) (w 0x26341f6844307a2 0xc5e1c980a503e2 0x159e57982a313f5 0x345411082a903bd)) (q (w 0xaa600c83808443 0x19a4687897f0d89 0x15540e880288adb 0xbac3e045559dca) (w 0xea44de45ab8f66 0xe2429982468c1b 0x22fc43e889b16ba 0x6fc59d8415164e))) (q (q (w 0x188436742479702 0x1dbc34886f106be 0xcc43f08d2918aa 0x1afc19383330652) (w 0x2cec20a824707a6 0x6fc5c08b2712a6 0x22fc31886a50ab6 0x14d45244247804e)) (q (w 0x1b1e40086239426 0x1ba601386e79136 0xccc16980e70c81 0x6d42b685170fc2) (w 0xe4c2db8de50aee 0x91c45d85fb0dd2 0x91e013884f10ce 0x295464389d11791)))) (q (q (q (w 0x15b615d82fb0216 0x1ba42b680270775 0x9c45e802f048e 0x63c3f1424788a2) (w 0x1ba60c787e48adb 0x23f2384cbd11531 0x5d61b8817502f6 0x1a0c12386e3005d)) (q (w 0x1c2e0858ac6805f 0x1eb2392c6231015 0x2c14428473f82fe 0x217c591475590b2) (w 0x345c29686cb164a 0x309c5ae8b3b070e 0x21bc46781bf1702 0x188c6c98802870f))) (q (q (w 0x1dc63528007070e 0x1bdc39e8d930719 0x281c10881e50066 0x26e41c3840d0532) (w 0x225c60a80830c1a 0x1a941d487550ee2 0x18546dd4387848e 0x265c0df8617069e)) (q (w 0x218c44e8299069f 0xe1c4258875114a 0x29043e04387848e 0x104441a8a6d0492) (w 0x110454d8cb31a0a 0x1c9414c86151b26 0x1a941d48755112e 0xe1e1c3802f048e)))))) (q (q (q (q (q (w 0x34143aacdbb1ad9 0x17a42f38b050b0e 0x22742ad8615174a 0xe1c42588a51142) (w 0x10443944387848e 0xa5438f8a9b0c76 0xd6c1af871b03ce 0x341432980531202)) (q (w 0x18546118a1b0b16 0x211c42a88590882 0xcc6d847718752 0x281c108845f03ca) (w 0x3054041860d1372 0x42462747798752 0x34c0b181a08efb 0x93409184f501a2))) (q (q (w 0x1c3c38b875d0496 0x7941fd8733106a 0x162c6828cb30822 0x2a6c3bc84651436) (w 0x1c9414c84410c2a 0x1dc410688970c46 0x158c01386a50752 0x11a405f821081a3)) (q (w 0x1ca441a87570492 0x2a6c65984111836 0x2fe30a82991a0a 0x212c43a88a51142) (w 0x1a941c3856301a2 0x1f92068c247004e 0xc9c19980e7015e 0x6fc4d5887f1076)))) (q (q (q (w 0x39c19240af9192 0x1e84057838517b2 0x844040807b00ea 0xa6446a8885037e) (w 0x2be46c889f1192 0x214c0578a6d10d5 0x2be123802f01a2 0x1f0c069c9571009)) (q (w 0x2be06880af0247 0x142c43584d91009 0x227c14c88d5110a 0x344123885311b2) (w 0x206c0b54163805e 0x32c05a82b1069a 0x2e40448477018a 0x248453588290f42))) (q (q (w 0xe141cc839f0396 0x245c5ec866f0932 0x173c3e181630216 0x20cc429850b0d06) (w 0xbc068889f11b2 0x2dd205cc0af048e 0x2c20b1c9a517c6 0xd7c1768d0b022e)) (q (w 0x2c6220835706b6 0x37c1fd852d1ae5 0x50408b81191b7e 0x2c41b883330596) (w 0xc3443581bd036e 0xa6422088d5110a 0x2c64298083026e 0x117c0588b6f0dd1))))) (q (q (q (q (w 0x8440f081b502c6 0x2e40418957140e 0x236444f8299015e 0xbc28580d110a6) (w 0x91c01386830b9e 0x216474c87f4815f 0x66423440b1848e 0x18ec2f387290eae)) (q (w 0x105435f40b98c72 0x6fc5c083331676 0x14cc73d8bba81a3 0x37e30a80eb0c76) (w 0x9243ab807d0421 0x104460d88350e52 0x18546828a9b0c76 0xe1415c87ea80fb))) (q (q (w 0x29b44378b8101a2 0xf4c46787c9164e 0x179c3aa40d18a16 0x2c145198d050bd2) (w 0x91c10686151536 0x2f0a075c0b10532 0x1f8c08282b911f2 0x232c417829901be)) (q (w 0xef446640df9a9a 0x1264671838f1d3e 0x42c48b882917b2 0x1f046a680df10d2) (w 0x1c06880eb105e 0xbc28580b10d4a 0x1a0c12385c9015e 0xfc402f83e681a3)))) (q (q (q (w 0x3444ab880a81bf 0x341405c40eb848e 0x9c30b8cb10c2a 0x2bc068820d07a6) (w 0x2c40758299048e 0x34444080be81a3 0x9c352820d01d6 0x2c412380af07a6)) (q (w 0x26b41b689d881a3 0xccc2a8851d059e 0x1dec3f5804b19c6 0x1f2449b8d4d0572) (w 0x309424d839311be 0x3ae0038c9b01ce 0x15f436282571b45 0xe4c1628a9b0bc6))) (q (q (w 0x39dc36241638532 0xef400f86071dce 0x1f6c0488ce307d2 0xe4c4c68d4d193a) (w 0x309424d866f0cd6 0x1f1405f416b8a16 0x1c075816302d6 0x158c1e980270d4a)) (q (w 0x19ac1c9898d1936 0x2fe2858c250cde 0x3b2c14c8cb100f9 0x3442b180bf041a) (w 0x9c35280b1005e 0xbe05783d3048e 0x338c74f83bd1bfd 0x2f644418499071e)))))))) (q (q (q (q (q (q (q (w 0x21aa03ec8331556 0x4143f288e90216 0xbda03ec07d01ce 0x1f409140b180ba) (w 0x2bc34185c91192 0xbc45e824710a6 0x5fc402407d804e 0xe4c15c87e5017f)) (q (w 0x60c40240d18a16 0x344091c7c301d7 0x2bc01788bd00fa 0x14d4401402f804e) (w 0xadc375407d9532 0x1b240f3865f0e3e 0x88403640af8bba 0x17144158d4d08ba))) (q (q (w 0x323a036c2ff014a 0x1b40a58a71094e 0x1b1c44d85c5014a 0x9c15382ff058a) (w 0x219c3ca86e680db 0x2002036c02700da 0x1b446180d19d32 0x1b6013802f0f7e)) (q (w 0x52e4058d930ff9 0x1b20b1c1130f09 0x5fc235416b88a2 0x1fea0d0ce990c46) (w 0x1fcc22e80f919ae 0xbfc0a580a51a9a 0x86a0a5c50b0342 0x1f417f889d014a)))) (q (q (q (w 0x1f6285814b119e 0x2a6a0a5ce990f59 0xecc38d8d9d052a 0x2c1430b8a331a0a) (w 0x72e1af835b0c2a 0x1f40a5c14b0f91 0x1b6036802f02d6 0x1b341d986571705)) (q (w 0xd7c1ad8a33122a 0x13045c284ba80fb 0x3bc525416b8b06 0xfcc1d980af0e36) (w 0x156c3658a33122a 0x347a057c35f06b6 0x18846a38b490232 0x1b4c5a389d912ce))) (q (q (w 0x11c423e80188437 0x27646d4821a8443 0x91e01383468437 0x241c24a8d471cc1) (w 0x4e412c424b897a 0xecc12581190de6 0x2d1403e816b0b12 0x1f61af835b0ab6)) (q (w 0x1b2c0578c271141 0x40778270815f 0x1f60578b4500fa 0x2be6498c8118f9) (w 0x86a03ec92f00fa 0x30ec3c5416b968a 0x142c0b5851d0332 0x1b64057807d12ae))))) (q (q (q (q (w 0x63c3e7407d8a16 0x1b643fb890b015f 0x91c4ab820100fa 0x255c401802f00da) (w 0xecc260407d80da 0x1254656416b823a 0x92e658888e8437 0x80440588070395)) (q (w 0x39920e5c24b12ae 0xecc2ec80b91672 0x24046828a3316c6 0x185430b8b051b26) (w 0x80401381cb1016 0x255c401824b12ae 0x1b6017806d00fa 0x38e428586291c6d))) (q (q (w 0x16fc18b407d8c62 0x72e38488c28173 0x185436786531845 0x96629a87ac849b) (w 0x12cc3df80b90dcd 0x9c6036802f004e 0x162a03ec6d900f9 0x202c30a8a1b1796)) (q (w 0x1ff41ab83a905fe 0x45c17f814c854f 0xe1466f84911516 0x11541ee83d900de) (w 0xea46bf851d0aa2 0x68415387fd0a16 0x1f425980b90a16 0x2e6017806d04e2)))) (q (q (q (w 0xa5439485ef1535 0x6860f3871b0e3e 0x110450d858b00a6 0xd6c30a8d050752) (w 0x2e40a541e786be 0x1b4017827100fa 0x308c2eb81e68173 0x12da0a5c24d0c2a)) (q (w 0x3ad20f3cc250cde 0x85c1f84271856a 0x255c0a5880a854f 0xda462442b18496) (w 0x9c437886fb0ede 0xcc47138a9a862f 0x240418b8295852a 0x6842c3865b0ca6))) (q (q (w 0x1c4218bc61504e2 0x35c16781c90626 0xc4e00182b701d2 0x89c1478e871c59) (w 0xe4c2df83e6844f 0xc5c58588a108aa 0xebc25a8313044e 0x63c50d88310746)) (q (w 0x2e1c4ab82010ac6 0xc5a147c6151a0a 0xebc25c8227168a 0x682189c6151a0a) (w 0x2404299831786be 0x161432985d71cf6 0x46413883130b16 0x18545c38d05051e)))))) (q (q (q (q (q (w 0x255c12582b11016 0x1f42b182010d4a 0x2e4017806d048e 0x326c444886284e3) (w 0x1e4c24283b0851f 0x79c3ee42b190c6 0x66415881d10222 0x63c0a083a300de)) (q (w 0x6820f3c0e71436 0x89c2ed8b45168e 0x185468283af0972 0x14cc1ad83168343) (w 0x194c2eb8e7b1202 0x79c0d0858b0b0a 0x52c5c38d05051e 0x255c125880b0c2a))) (q (q (w 0x158c10086a504e2 0x1b4123807d0a16 0x1e0a036c0b9005e 0x1f944ae86b912f2) (w 0x1f0c01780bf05fe 0x2f941ff402f80da 0x1f633286730736 0xbe017806d01a5)) (q (w 0x1b601780270069 0x9c036810301e5 0xdc2013c0270776 0x16cc52740b986be) (w 0xb8205fc66f0cca 0x2652069c6c515ca 0x1b2081c88316fe 0x1eaa0a5c02714da)))) (q (q (q (w 0x242c0a581a18e7e 0x79e03680270db2 0x79c123c957015d 0x1b401386d91216) (w 0x9c60c787d283cf 0x684057c183015d 0xac614c8a40851f 0x1f52123c34d048d)) (q (w 0xc5e0888313831e 0x1c8c0b6826d03d5 0x2d5c50386f30dee 0x1f8c3f582990882) (w 0x20c0a0818f0232 0x1b1208cc735041a 0x1eb20b6c0d30846 0x1994248866f14ee))) (q (q (w 0x1a0c2e8802f1556 0x836013814b03ce 0x834192c1110341 0x5b2106c06d0296) (w 0x2f643358673048e 0x834036850b1556 0x1ff20b6c02703ce 0x39c08883170232)) (q (w 0x1604106895702da 0x4660f3806d005e 0x46608c8cbb000d 0x12641c7810301a5) (w 0x199433586730cde 0x40e2858aab17b2 0x9c20b6c7b1064a 0x40c0d6820d96de))))) (q (q (q (q (w 0x9c608880ae8207 0xbc0f3816d0206 0x9c08c814b00da 0x1b6424185668207) (w 0x6cc41641198b66 0xb7c03e414b803a 0x245c40c859d17b2 0xb1a03ec50b060a)) (q (w 0x7d470e87ad022e 0xbc03e816d85f2 0x1f6081806d004e 0xbc03e810b02d9) (w 0x128203ec10300da 0x1f4081806d048e 0x1f6036807d04e2 0x220c3c2830505bd))) (q (q (w 0x2f6424d80bf072a 0xb6410f416d9556 0x166423789f512c6 0xf0c0fb809307de) (w 0x44c3d887850232 0x142c0b6810b01fe 0x39a44e241198b66 0x2fc1c78883035e)) (q (w 0x2f64332866b0cde 0x46413885b31556 0xbc036810300fa 0x15d4170407d804e) (w 0x282c3df40bf8d8a 0xdf40fd89948207 0x46417d82de8233 0x12641cf8921017e)))) (q (q (q (w 0x199433586730936 0x157c085891717b2 0x1b40d080bf8a16 0x2bc017807d004e) (w 0x35a208cc06d069a 0x47c67a416d83b2 0x238438f86eb0f5a 0x2b9a0f3c58104c6)) (q (w 0x1a7c36285e30ae2 0x1d40f081e7047e 0x19fc108820b00f6 0xbc2af87c90532) (w 0x225c0da850b19b6 0x1b403e81d50bee 0x60c492821083cf 0x6d42fb81e70106))) (q (q (w 0x142c08c8cdb1642 0x1f4013806d017e 0x2fc1928119805e 0x9c03e802f00da) (w 0x1b408c8111015e 0x6b410687b0815f 0x9c03680bf015e 0x1ff2057c02f00fa)) (q (w 0x2fc05787bb12ae 0x9c03e802f00da 0x23fc13c821e815f 0xdf40d3823f14f6) (w 0x2fe33382bf057a 0x1f4057888900d9 0x1adc33f86748233 0x74465280bf0af2))))))) (q (q (q (q (q (q (w 0x270c2af85a7039a 0x32940e98119094a 0x1f4057806d0b4e 0x169c259814b005e) (w 0x2be017807d015e 0xe0467183c307cd 0x3044612898d01fe 0x1b40ec80270a16)) (q (w 0x6b42bb85550c12 0x2bc77283930b4a 0x9e017807d0abe 0x2314017c18b1019) (w 0x30dc03ec02700db 0x2fe36a8d88815f 0x2be05785cd0b96 0x4663e581851019))) (q (q (w 0x1ed20a5c5251531 0x6743d941a79dea 0x145c0cb87aa839b 0x15ac2f183851726) (w 0x1f042ad81bf1676 0x6743e141d3833a 0x74e0e681d303cf 0x3b220fbc14b0f91)) (q (w 0x40a0fdc5cb1b26 0x7da0e9c0af03a6 0x6740fbc7cb0daa 0x79c0e980af004e) (w 0x19ec0fd420d815e 0x22f445d88c50daa 0x74e01381d3041a 0x74c44d819d0f75)))) (q (q (q (w 0x2be05781a7015e 0x1b640138d8910b5 0x74e17588d0834f 0x9c0d38d890db2) (w 0x69e36c85ab0db2 0x19ac02683fd0a81 0x2b6c74d8e3d0a9e 0x364c475404d8a16)) (q (w 0x83636b88d103f7 0x13601384b3009a 0x132123c9f70d0d 0x2142026c0af034e) (w 0x74a0d3c6d9158a 0x2b620e9c6d9004e 0x69c0e986d905d6 0x3af20d3c04d015e))) (q (q (w 0x74e285854313ee 0x9c468883d11d5 0x9c0e982470106 0x69c2e5820d0a16) (w 0x1360578027009a 0x3b1c2e58ac515a9 0x236c46486d713ee 0x142c2a18027009a)) (q (w 0x2b143dd404d815e 0x27dc76385cb1b12 0x134453889d0dae 0x136057850b004e) (w 0x2f5c0d3cecd12e9 0x9c057804d10e2 0x2be0cb87ec809b 0x134462890b004e))))) (q (q (q (q (w 0x19ec53041d3804e 0x1f0429289750576 0xb140e98a310f7e 0x29820e9cef9009a) (w 0x11c35d84af0cca 0x2ff417d8a5505ba 0xaec01388d10216 0x46646285250232)) (q (w 0x9c0e9804d0daa 0x74c08c804c841b 0x1aec2554119804e 0xc2450186651256) (w 0x7dc3df42478216 0x22ec6c988c283ef 0x46412381f7033a 0x9c0e9820d0b96))) (q (q (w 0x2dac45e4119809a 0x9c46d8a311216 0x79a0e9c119009a 0x74c36a85cb048e) (w 0x9c08c88db117a 0x24fc4534119809a 0x74e08c804d004e 0x229429282fd0fad)) (q (w 0x227c44d81d30daa 0x1340138119114e 0x1f2a0e9c4510233 0x74c38581e79d76) (w 0x74e0268119004e 0x2f5c5608701158d 0x13608c804d03a6 0x229c46881fb11b5)))) (q (q (q (w 0x46402686d70db2 0x1b54636804d804e 0x2c1c571411980fa 0xa20e9c4610532) (w 0x7de026807d1b12 0xbf402686770d15 0x2bda0fbc07d03ee 0x317c3398a7d18ce)) (q (w 0x29520fdc10b05c6 0x245c258867317f2 0x42c0fd834b0d76 0x13433b868d006a) (w 0x1f4181807d03ee 0xbf47498a4283f7 0x1340fd80290f7e 0x108c06941fb80fa))) (q (q (w 0x12c4335867318aa 0x145c088834d15f6 0x34e02680291d52 0x83667b81170291) (w 0x1a142ae86131965 0x19bc2488461041a 0x8360828c8b176e 0x2ef2123c18b0f9d)) (q (w 0x34c0268ec5041a 0x1f40fb811903f6 0xa203ec1fb16fa 0x2f5c1a98ac102ca) (w 0x1f402684b30dae 0x4660c787ec81a7 0x9c0f341659d26 0x28143f641f781a6)))))) (q (q (q (q (q (w 0x34c085816f03f7 0xd403e81f7004e 0x136026807d0a86 0x161203ec3cf05d9) (w 0x239a069c5d70baa 0x5be2ec85d3178a 0x7de2e985d91789 0x2ac2106c51d1999)) (q (w 0xd8440342798c4a 0xaf62ea85d90d9e 0x34aa15fc5d51229 0x8bc1fe847d0c5e) (w 0xb7e51082f6858f 0x2f12171c887121d 0x1b6c47642eb8bc6 0x1df42544317918e))) (q (q (w 0x4bc17b43258962 0x234c44888a8868f 0x10cc4cc4353918e 0x1a4c5e243699776) (w 0xe6e3318992870f 0x5021ddc4ff0aa5 0x6cc33a43cf822e 0x60c3c543ef8362)) (q (w 0xee4262445d8332 0x11ae19186ce88cb 0x3b72232c53d08c9 0x12862af859f035e) (w 0x35e2252c68119f5 0x8c20484a786fa 0x13662408d0d003e 0xeea27ac53d18b1)))) (q (q (q (w 0x198457545558a76 0x4cc098837c8abb 0xcdc1958d0a8acf 0x166657688de8ad7) (w 0x2bf22d5c33d1d1d 0xfea2e4c6610cd6 0x4c407245cf89d6 0x1312072c49f0586)) (q (w 0x15422e8c37f0702 0xdc427482071722 0x1b7c32845d78d5e 0x1cbc3ba85f88bb7) (w 0x17be2d1857a8bcf 0x6d432b82eb0afd 0xbae19a82d3059e 0x39c3378da105a5))) (q (q (w 0x13a42f18c9b184a 0x17de1c986af0d5a 0xe4c2908cd71c5d 0x148605282ff0b7e) (w 0xefc0d781b30b35 0x21922fcc8270cfa 0x1b6c6364617804e 0xfbe24b83ee8c53)) (q (w 0x19ec18183671b21 0x1ec4420823b046a 0xd9e2fd8c0a8477 0xd1a328c2ff12d5) (w 0x2a8c3f9466786ae 0xb8235bc027108a 0xcd419c88171252 0x1b1e0d681b1064e))))) (q (q (q (q (w 0x1b2624984d10975 0x209a207c413081d 0x105c6a046b78d6e 0x83610688f48dcf) (w 0x199c1f7812f0b91 0x14e2333c1af0362 0x19f433347018ec6 0x1dea333c8330d6e)) (q (w 0x6fc52d88130b8a 0xb4c32b85f70ed2 0x39c08587db059e 0x1ade00e80170042) (w 0x2e04385cbfd102d 0x296c3bd85c50ece 0x21dc2588769070a 0x1b1c48786b709d2))) (q (q (w 0x9c4228693035a 0x1ade00b8021003a 0x1d9c59386bf0e15 0x1ab448784170ed2) (w 0x9c42286c70d26 0x1c2e00b8021003a 0x25ec38582ff12b1 0x1adc1e981b3035a)) (q (w 0x6b42bc46b78cce 0x175c14f470b8366 0x20ac6a083710326 0x147429286cb0e62) (w 0x188430f8b7b0e92 0x309c6c98aa10be6 0x105c2f1870b0ed2 0x1a4c48786ad0d92)))) (q (q (q (w 0x1b1c1d48839103a 0x8400e8027108a 0x362c422429f802e 0x5d43f945d7804e) (w 0x1dec2dc8767040e 0xf6c1ec829f0c66 0x175c2f1857d070a 0x20bc0d981ad0d8e)) (q (w 0x9c42286670752 0x1ec411d86b70ed6 0x5d6010801d002e 0x1474103c5511055) (w 0x1abc25d84e90a8a 0x11542c286530cb2 0x178c2be838507b2 0x6cc0d686c70bae))) (q (q (w 0xea40138845105e 0x1b242a2846c8d97 0x1d9c35784bb0102 0x16242dc86530cb2) (w 0x1b2c31981750ef6 0xf641ed841106d2 0x175c2f1857d070a 0x20740d981ad105e)) (q (w 0x211436383a91072 0x1adc3b5829f004e 0x5c010823b0cce 0x81a0bac7b1003a) (w 0x1b1c35784e90a8a 0x1474013884508aa 0x1b242f98b7a840f 0x1a4c35786ad040e))))))))) (q (q (q (q (q (q (q (q (w 0xea441c881d06d2 0x9b42ad8bb30d8e 0x9c4228c271542 0x6c41828a54840f) (w 0x12543754305835a 0x3174690871f097e 0x13c18287db1d82 0x81c1ee83d9005a)) (q (w 0x2a842e6826d0402 0x5d42b1855b184e 0x1dac1d486c7053e 0x207401388450d6e) (w 0x7400b80211072 0x1ec433385810d06 0x2fbc26541758476 0x125c340812f199a))) (q (q (w 0x5c3c083d3040f 0x199c00e85810042 0x2a7c0188d80853f 0xe8c5c089771342) (w 0xd5c265876706e2 0x1a041a3812f0ca2 0x20e440e81af0362 0x5c3c086c7092e)) (q (w 0x204a018c01d0042 0xc416981bf0ca2 0x8400b87810d8e 0x62c3f94031803a) (w 0x1e0424b8aab1056 0xc1600b8021003a 0x5c01083b9173d 0x314c4154545803a)))) (q (q (q (w 0x14f42228143018a 0x131420484cb17a6 0x1a041f7869d0a8a 0x322464680b5060a) (w 0xa7c4118031108a 0x125c33382350462 0x7401080170f02 0x2d600e82068063)) (q (w 0x1a041a3833319b1 0x41441f80250532 0x25ec3ac85b70ece 0xc441780b5096e) (w 0x6cc0d781ad0362 0x843c086670b02 0x205a018c01d002e 0x6b40d880311aea))) (q (q (w 0x2d6303857c8063 0x1c02062c2991659 0x10dc49c41438c3e 0x8ec0ba8030835f) (w 0xcfc01240318f62 0x6c60c287fa82eb 0x6ce2c38bb90b09 0x12c2118c73d0715)) (q (w 0x143408a42358a1a 0xa7e56d85588477 0xc4182c1830ff5 0x5e00e80170042) (w 0x154a00ec50b053d 0x2d4a14fc53b09fa 0x60c3f943478a1a 0x124c2968ec28717))))) (q (q (q (q (w 0x3b407484f70de6 0x5021f7c75101de 0x5c2534409809e 0x19f46a78782894f) (w 0x5c1c0837f098a 0x1db45ac84a70eda 0xdfc26544a7894e 0x1db225bc0170702)) (q (w 0x1e0c30a8ab5191a 0x38544b484b70cfa 0x6740c58197192a 0x100c20384a71a66) (w 0x129e259801707fe 0x129e25383610ff5 0x285225bc18b0ff5 0x1742262c0170702))) (q (q (w 0x16c455745458a3a 0x165413f862c8b9b 0x2184466427f8b36 0xcfc4f985f68ba3) (w 0x31440738105004a 0x2b840738a648baf 0x1da42f281bf1092 0x5c1c0837d0bae)) (q (w 0x17de2dd89928baf 0x3094286811518a1 0x8d2328c0170702 0x17941be884901ce) (w 0x1da456e833f1c2a 0xffc16285d70ca2 0x194600b8403080e 0x1db2333c50d0951)))) (q (q (q (w 0xe041be865119be 0xa6c31e4651802e 0x17946f38b8e8d6f 0x18c435285f70ed2) (w 0x12b407383ff0706 0xdf41c084a909d2 0x16ec6fa46c7802e 0x145c01288e9119a)) (q (w 0x12a407386c70eda 0xe041be8383095a 0xffc2018201058a 0x1db2363c017080e) (w 0x1b1c44980270bae 0xffc20184a716e6 0x1e122ebc017080e 0x194469985d70362))) (q (q (w 0x5c20383ff0806 0xffc20184071cfa 0x66c3c745d7802e 0x100c0ce8d328ca3) (w 0x1b1e00b840707fe 0x361a364c11b0ff5 0x18dc0e2869509e6 0x2cec6e08a5b0d62)) (q (w 0x123a31bc33f0bca 0x1b2e1f383ed0146 0x414363c6c70f09 0x171c44980270a36) (w 0xdfc1be86310d96 0x101c73e84a716e6 0x1d9c00b83ff0806 0x1da2385c4c50bae)))))) (q (q (q (q (q (w 0xfb422a85bf0c6e 0x9408a80a507d2 0x1c2c66f850d0eda 0xdfc1be8373095a) (w 0x1d9c1628e7d0702 0xffc20184c50bae 0x8ea31bc017080e 0xfb436584ad014a)) (q (w 0x131431b87830b66 0xe041bf837d0c62 0xffc20184071cfa 0x175c3b382c5002e) (w 0x12b411c8b9c8477 0x8ec3ed838106fa 0xc1c657423b802e 0x175e2de89928b67))) (q (q (w 0x8ec2d9814b0f05 0xffc20184a716e6 0x293231bc017080e 0x16f4177876903c2) (w 0x34cc5eb8ad1178e 0x19ec15d86750c6e 0xe0c18385b30f06 0x101c1ff84030702)) (q (w 0x8dc60b4307802e 0xaec33a8bc70d46 0xe0c2c0867b05fa 0x299c16d86748b67) (w 0x1e0c33b82fd0576 0xc1c1c18cdf0b66 0x5c203837d0702 0x2a4425081dc85b7)))) (q (q (q (w 0x31145d589d1046e 0xbf433b8e15173a 0xc1c1bf81910576 0xdf41c08a7d0f0a) (w 0xffc20182db1a66 0x1e0a0eec017080e 0x34cc23081dd183e 0x29f43c2808305b6)) (q (w 0x129c5b9838106fa 0x5c20383ff0806 0x77618387670476 0x173212bc2571479) (w 0x1da46c98783002e 0xe0c31886a50bae 0x100c2538b7306fa 0x8ec00b840707fe))) (q (q (w 0xa42d889f885b7 0x337c69943078cee 0x1db418387830296 0x2dcc1c0837d05b6) (w 0x101c1ff8403094e 0xb6e0ee823b002e 0x1db4183c33f121d 0x12a466f802509d2)) (q (w 0x5c1c0837d0cce 0x1db22d8c1dd0fb6 0x168c3b4804d185e 0x52c3c1867704fe) (w 0xf4c1bf83830c62 0xb6c3b381dd0fb6 0x16c469984a716e6 0x5c20383ff0806))))) (q (q (q (q (w 0xcfc4f341dd8476 0xb6e274850d004a 0x6d452d85d11789 0xcd416782d30cae) (w 0xe0c16d84af01ce 0x9c3b6838106fa 0xffc20184a716e6 0x7744498017080e)) (q (w 0xbb216dc6c70f0a 0x45c0f0835705f2 0xfcc545858b1a9e 0x8ec1d48615143a) (w 0x224c013876d0d26 0x100c2538b7303ba 0xfce00b840707fe 0xcbc1a08e3f1271))) (q (q (w 0x12bc5ce84f309da 0x27f42f28a5b09d2 0xfcc3c18ca50ed2 0xdcc3af86930882) (w 0x9c3b6838106fa 0xffc20184a716e6 0x7744498017080e 0xb6c3ed87670476)) (q (w 0x39c364814085b7 0xe041be850d095e 0xffc20184a716e6 0x8ec0418017080e) (w 0x940be87fa87e7 0x1e1416d86c707e6 0x13b415c8e1482fb 0x5d43ed42db89d2)))) (q (q (q (w 0xfce2548a7d0a1a 0x11842d8c51f0a91 0xb6c35783f31a66 0x1db41c0837d0d2a) (w 0x100c2538b73004e 0x224c00b840707fe 0xb6e0be823b03ba 0x357c1468d010415)) (q (w 0x197c2d383110ece 0xea425a8de10f06 0x15f439c81b5028a 0x17ac2918d491326) (w 0x1aac2a488cd0bc6 0xe0c31889fd0d5e 0x1db41be83730ebe 0x100c2538b73004e))) (q (q (w 0x224c00b840707fe 0x8ec23082db03ba 0x385408284ae85b7 0xdf416d84e909e2) (w 0x2dcc013876d0702 0x101c1ff8403094e 0x5f40ee8893002e 0x14340ba86ae85b7)) (q (w 0x29f43ed84c509d2 0xe041be82db1a66 0x129c5b980270eda 0x5c20383ff0806) (w 0x5d60be81dd1126 0x17944668d850af9 0x9419f86b10bc6 0x9c3b6837d0706))))))) (q (q (q (q (q (q (w 0xffc20184a716e6 0x7744498017080e 0x1fea16dc1750cae 0x8ec23085490a4e) (w 0xffc20184a716e6 0x34ca11dc017080e 0xb6c082823b046a 0x101c1ff840306fa)) (q (w 0x1f6a11dc17d002e 0xe041be823b14fa 0x266c11dc01702fa 0x321400b837d0702) (w 0x13a435380770fb6 0x5f40ba86570476 0x77444980270eda 0xffc1c084a716e6))) (q (q (w 0x5c203837d0806 0x19d4273802280ef 0x32aa0bac55f078a 0x5b4590857b0b42) (w 0x5f62af839f03b2 0x12bc33584991cbd 0xa416c82d50b5e 0x32a424d832083bb)) (q (w 0x18ac49081dc8477 0x1a7c34e823f0942 0x1b8a0eec67f1082 0x15c436286c10a16) (w 0x224c0fe859b0b42 0x7642af81dd13e2 0x77633f82d503aa 0x10740ed803907d5)))) (q (q (q (w 0xb6e4c9857704b6 0xc463d1861b14ad 0x1cbc6af83410d59 0xfae08484ac86e7) (w 0xfce093812b0f01 0x12b2262c0e90dd5 0x25da2b9cc670ae6 0x2bbc56345b39302)) (q (w 0x108c5ee86868b9b 0x12c448686650cd6 0x13cc49c45d18956 0xcbe197834109da) (w 0xb4a1a0c3c504f1 0x30622ebc0ed067e 0xe4c6274637808e 0x1ac62fe85768d4f))) (q (q (w 0x53a353c6a718a1 0x35aa360c1090072 0x10c25646c78532 0x3822364c497008e) (w 0x113c26346cb89d2 0x141400c46e38896 0x142466746eb8a2a 0x1c3e2af8a168e17)) (q (w 0x5c2388c49b1741 0xe320b4c1690632 0x41464b4171881a 0x1c5e29d8cca8633) (w 0x11d623a86db0a9d 0xfaa2f7c55f0bdd 0x141425543eb872a 0x8d608282348e47))))) (q (q (q (q (w 0x12aa392c3030291 0x3442394c49b01fe 0x90416947318b82 0x36c1bf47338486) (w 0xbd425647558086 0x25431387a885eb 0x21cc0df814f10ba 0x2f5c42e86c1138e)) (q (w 0x126c5f283808c4f 0xc43138b8d0ce6 0x234c33d88a9026e 0x221c1b8462797ae) (w 0xa64313870d020a 0xd841278a6710ba 0x258446e424f97ae 0xd846c48317049e))) (q (q (w 0x2172127cbd70a6a 0x30421f88d312de 0x93c407443f8cf6 0x221c5f588b9087e) (w 0x1c3407385431c62 0x42407c876d020a 0xec569424f97ae 0x8d45fd814f0956)) (q (w 0x5fc407403b8a1a 0x2114127803b0fde 0x15cc52a424f97ae 0x53c1be83e501c2) (w 0x38653e814917f6 0x38424d8bfb0701 0x1b040d582f481c3 0x19ec34680e181c2)))) (q (q (q (w 0xff4202851a8357 0x2d9c1dc801885eb 0x219455187f687cb 0x189e0808146887f) (w 0x31ba05dc2850175 0x4a43ed42858cf2 0x395448c46c1825a 0x2822386c09b08e6)) (q (w 0x3b343da47578daa 0x2f5c5cb88668ebb 0x4520d3c873034e 0x333c6fb475f8026) (w 0x1d8e2aa8a591c92 0x1aaa3b7c6d70039 0xdce1b98d5f09ee 0x17a454d82411675))) (q (q (w 0x17a61e5874a8483 0x28423b8c5b50d0d 0x18f23bcc0e7070a 0x149447a42938526) (w 0x1e4e0ae89288efb 0x36c26484e10ce9 0x19f41a044c981b2 0x1e562fe8df28683)) (q (w 0x4541e586c10995 0x24a2265c67d0fb6 0x1b063fb84ab0302 0x1e8e28e89ff0fed) (w 0x1bb205dc4530175 0x2f9a229c07900e6 0x17945e747b58d02 0xe4c33785f68fa7)))))) (q (q (q (q (q (w 0x1ce40a245f798a2 0x101429d8cc28e73 0x18546e78ab48fb7 0x202630a8dd08fcf) (w 0x32241c983e507cd 0x205e04d8bec902b 0xd0240cc3fd19cd 0x70436843418b42)) (q (w 0x1b3421c83d88383 0x1b0221cc52908ae 0x21c430b84970c9e 0x1d8a22bc6a5034e) (w 0x185c22b88671bda 0x18c435281a710e2 0x14a61e58c4a88af 0x1a04161813105e5))) (q (q (w 0x24c1de83b08c9f 0x1b0608281468763 0x316c22b87a310e5 0x333409784970d02) (w 0x1fdc1b0820c88af 0x21cc6468350841b 0x2d7c7334351841a 0x1fdc43583611012)) (q (w 0x35f455580f90996 0x21cc646835110ce 0x125c22b886f041a 0x3641bf420d825e) (w 0x8761428c75043a 0x1d7a106c20d0eb9 0xe7c5a543518036 0x30c410e894688af)))) (q (q (q (w 0x185423544cb892e 0x1d7e141862c8ebb 0x1d8e1ca85671941 0xda2262c0ef0989) (w 0x125474b43698862 0x195c2d544318926 0xfc21647a39376 0x10b61a988ec807f)) (q (w 0x23a23fbc50d177d 0x9c44a480981da 0x19fc1e18d709037 0xb7417486f88787) (w 0xa0c17b46f98576 0x19fc0fc800b103b 0x8c55683cc8017 0xbdc2258a3b0262))) (q (q (w 0x1a8400d8a170b2e 0xaec24d8675063e 0x1a8611b867f0abe 0xc6c35080ff0df1) (w 0x19fc24d86750642 0xb82190c2bb0abe 0x7542bc825f01fe 0xaec2af81f9047e)) (q (w 0x1d7a350c3210042 0x8fc16c85790bfe 0x36400582f705e6 0x112c19080210576) (w 0x157c3508597142e 0x97c17046f98cfe 0x8a12fc1d50af2 0x33b2413c9a70d3a))))) (q (q (q (q (w 0xf3433a88271746 0x8fc005813101c6 0x165c22586f904be 0x8419086a1142e) (w 0xaec2af867f0036 0x2484358801e81c7 0xbdc18f86750932 0xaec2c983cd00d2)) (q (w 0x157c5b88c07047e 0x97e312867f002e 0x26bc17d8b3f0f09 0x7643b587670702) (w 0x7f40f0855f036a 0x15ec4ee837c863f 0x940c787848643 0x1db41748bab17be))) (q (q (w 0x310c5aa85fb063e 0x7f419081d90702 0xaec071825f0b36 0x5c2af8b71180e) (w 0xc845aa85770cfe 0x157c12f859b03fa 0x97e33f801701c6 0x7f41bf81d90641)) (q (w 0x38c2af85970b2a 0x1dea18fc67f002e 0xc840ec859380ee 0x1a40058a3a8b37) (w 0x157c2cd81fd142e 0xc7c00b80e30576 0x15dc31f83e68017 0xf0c1cb839306fe)))) (q (q (q (w 0x5c18f800b04be 0x14fa005c0e30abe 0x166c2038403152e 0xefc1c985f91656) (w 0x38c2af83c3072e 0x2cfa12fc00b0966 0x2a04543878503c2 0x2d543b3837f0ed6)) (q (w 0x166c0da81d103b2 0x157c00580e30642 0x35c2071c01704be 0x38c0e8c67f0796) (w 0x26c2005c55f0016 0xe7405a40e3893a 0x12fa05ac1d90032 0x1cf43938dbf0926))) (q (q (w 0x5c422f84590e6e 0x26f452089b90066 0x3964728425f8532 0xc7e15d8a8f05f6) (w 0x2262190c5a303cd 0xe7642687bd137a 0xc7c1e1cecb0f91 0x168433f80170b1e)) (q (w 0x29e43fa449d8016 0x9c1b8829910ba 0x1ff22cdc35703ce 0xde43d687f504be) (w 0x359425f859902f6 0x16942af856306e2 0xc7c2c683a30b4e 0x45c24e85a1002e)))))))) (q (q (q (q (q (q (w 0x19fc005858f05ee 0xa1c14485f98576 0xbdc03483cd089a 0x168c2d282bb0b36) (w 0x19fc18f858d0b4e 0x127400580170b1e 0x9740634287864e 0xc6c2fc823f053a)) (q (w 0x5f41bf80ab13e2 0xf341fe844d0886 0xbbc17b82d700d2 0x12742d282bb0abe) (w 0x19fc18f8479064e 0xa1c4ca85a70b1e 0xa2600585a1002e 0xdc414c83130f65))) (q (q (w 0xa1c1a1828906ae 0x19fc18f85a7064e 0x127400580170b1e 0xa2675c87b2850f) (w 0x169c14c829d863e 0x19fc00580170b1e 0x15cc17042d7893a 0x12fc4a184910627)) (q (w 0xe8c15d811700d2 0x2c2d28017050e 0x163616c857288f3 0x97c3e683390f55) (w 0xb840888ab704bf 0x158c24883790b1a 0xa742cc80270746 0xd5c1b882f3050e)))) (q (q (q (w 0xb5c15d847905ee 0x5c2c7831f093a 0x169c2d2867f0b42 0x225c12f458d8016) (w 0x4f43d6425f956e 0x44417081b50422 0x12fc25d817704be 0xbdc1ab83710b1a)) (q (w 0x9c2cc829d08f2 0x169c2d282bb0ac6 0x5c2c7831f0746 0x127433f800b0b42) (w 0xc8209ec2d7050e 0x5c2c7867f063e 0x3d209ec13d0016 0x7ac0048053031e))) (q (q (w 0x1c74382863904da 0x15f439b873d0bc6 0x26e40da803302e2 0x20c1c28a071482) (w 0x1ef444c839d0532 0x16042b1813d109a 0x169c2d282c50abe 0x163c33f831f0746)) (q (w 0x2624e800b002e 0x5b426e84270031 0x14540ac40f588ae 0x5d42738399095e) (w 0xdfc0988ca90476 0x125c4a1867501ea 0x19fc00483cb078a 0x2600b82bb0abe))))) (q (q (q (q (w 0x129c3bd40f59456 0x1ad42138caa827b 0x115c0ec816d05c2 0x3374227875e82eb) (w 0x4cc0fe84cf0b3e 0x44c0ba425f8cfe 0x5d407a813c82eb 0x19fc24b867504be)) (q (w 0x2c2d082bb0abe 0xd2c17040f58012 0x7e440e413d83aa 0xaec33f823f0942) (w 0x5620bac009002e 0x5d40ea82e10692 0xaec654823b09ce 0x157c33f89f101fe))) (q (q (w 0x7e670787ac82b3 0x2a44250423b88ba 0x274412fc31b047e 0x2400b82bb1282) (w 0x157c33f89f101fe 0xc6c5d18728850f 0x1a747738022853b 0xd2655187f485af)) (q (w 0x8fc31582d70539 0x24174859f002e 0x19fc4f8831b02b2 0xa7614382d50abe) (w 0x94412e8bb1018d 0x54055829d045e 0xa1c174859f0176 0x6c004855f0cfe)))) (q (q (q (w 0x169c0ac81270476 0xc4c00585a50b42 0x2c2d2849b0576 0x1014316401b81fe) (w 0x2e8c25540bb8d46 0x19fc2af82bb0cea 0x56418d831282b3 0xaec33a800b0b4a)) (q (w 0x12ba0acc67f0abe 0x18ac4908b730a26 0x4f401384a1047e 0x5c0ac869d0d3e) (w 0xaec33a80f50012 0x203209ec67f0abe 0x4f419041599546 0xb7209ec00b05f6))) (q (q (w 0x19d409e89d104be 0x5c15d855f0cfe 0x1454258413d8012 0x6e211dc3551956) (w 0x15f411d80b51dce 0x1264490801705aa 0x6e628986c4816b 0x2ad445c89570f99)) (q (w 0xac43fe423b86c2 0x8ec3fa880b0f5a 0x15c41c0801f0372 0x2d417081b503b2) (w 0x184c548862b05f6 0x157c33f84a1047e 0x5c2d385a50576 0x3d4004800b0b42)))))) (q (q (w 0x4f424c866b0036 0x6d471187ce816b 0x20c14c8211031e 0x1fd440587ad0ffa) (w 0x2a8c3e64251802e 0x3d40c187bd004e 0x16842d282bb04a2 0x2d411b800b0b4e)) (q (w 0x1fba12ec00b0642 0x26d445a425f831e 0x7546754287909a 0x7f4316859e83ab) (w 0x2400585a10cfe 0x75405a823707fa 0x14ec55f0732 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,2150098844208105591415719610859524),(3,548888),(4,127008962568373),(5,127558852845749),(7,262474119626695511910847709250),(8,25994340227052891329839108),(11,163),(12,119860593524869),(13,127008962420883),(14,9445872508401713160392),(15,119860593524871),(17,119860593524883),(18,702641815212294172),(19,16979533911),(20,1139537711398584407),(23,16643981409),(24,1335320),(26,1139537711398125655),(29,8301863584571713593492),(30,8154397711225463095432),(31,4787215711312213236697871265726632),(32,66498963746516190161420421),(38,1139536063473451095),(54,16644833400),(59,80273342496881),(62,69520835587228885514125462),(63,756683907134595081),(67,178283314408939000453610389508),(86,9335092931777203462169),(87,136349911810145),(88,9076653866060902113415),(89,990847447385677865),(90,8523427188635210186900),(91,8523224515651023069206),(92,4026925103),(93,9298289548613519884462),(95,139104932995225),(96,136904567234713),(98,307042075775538654741461844009),(103,16107003984),(104,1008868445850959959),(105,7181492294),(111,1044949476249731207),(112,8597011500196762427540),(113,9335160511064878801074),(114,118207835963539),(117,15435874329),(120,119989355976491107170377732),(121,15033663584),(122,127008962699445),(129,15033630816),(140,136349911810073),(145,15436284006),(157,391853304252145685),(158,1040457422098309268),(161,18445188631978360631351094354817597470),(162,11953940563712092479558),(165,508963389251969097),(168,252559716803036370987714134020),(171,8080475631340185878675),(172,136347831435351),(173,277332120402588641210264829996),(177,6678405983749633261592),(178,9335169495171838443545),(179,1035950524204638342),(180,76170444013856571673182348),(181,463922444504342535),(182,1062975421308903557),(183,16912310325),(184,1459221260285812740),(186,8523427188635210186902),(190,76170850062920168821129349),(196,10470162529),(208,10470227992),(209,218259904036963),(210,138554573168781),(211,136901278269492),(212,136901949825159),(213,9187307310555468079252),(215,2150170653798176453410861072367660),(216,657599221734318105),(217,98531513046213137300832328),(220,1139548160517578940),(221,62129319927895),(224,13503566162689428013134),(228,88255274419400942389723140),(229,8855446018328407760969),(230,92369178075176),(231,77380587498711402630520873),(232,1044962122311327879),(233,4169419077551936315400),(234,8449626711987857039533),(237,810742502202318980),(238,344406966077662712247177874311206113574999),(239,1026919682631049348),(243,16644243576),(244,454903698095767557),(245,1324114368627269638),(248,1031438677367398553),(251,8389484597),(252,10201727000),(253,16644276344),(255,1035923583082487942),(258,905324691513876630),(259,1035946125218226310),(260,2213848006566183337993),(262,14429880372),(268,277329399876705093782939549700),(269,51682885181459),(270,9187478466033005797508),(272,1085487370991116421),(273,302091223272141173928258773036),(275,307043285955912527111264944175),(278,1769972931565568044),(280,1837510434241421316),(282,123708212748441),(284,80273342496797),(285,1135024764042985503),(286,125908846616709),(287,102266259734690),(288,62129320009773),(291,10469777436),(293,16106971203),(294,508963388580765758),(295,1121520014622662780),(296,4868273535602576216028215055122462),(297,563012083211083824),(298,633901471333153050184327495884),(299,990887036851560596),(300,83569259765784),(302,8523427185885826973844),(303,138548935098393),(307,8187682863),(312,12147925017),(315,72543223797123918272233608),(316,74357830281905344760897734),(319,74357793388417197140459718),(322,136904097587398),(323,8855401018065590468616),(324,11275534376),(327,1278104),(329,508966136889843753),(330,508963386298875949),(334,8523427199080570454151),(335,140752589643991),(338,8892168410377017901201),(339,70125372288514444963946661),(340,65894242622850079749456006),(348,120959433679001),(350,107),(351,58830785126470),(355,72846340956972236735357093),(356,17614299425299583302691257629165535298),(365,343044507402265591544174252189366915236005),(367,1107983376479207574),(369,1134992876393693237),(373,8560320682276428357652),(374,104465954029718),(378,1135030266232430748),(386,80273342496793),(387,68725651185693),(392,68727060684848),(395,9482761497890326970464),(396,123709152272537),(398,74357461319966529617059902),(399,74357387411401296009511065),(401,67627347927078),(402,70126147137333933349601433),(407,309517049787010571166800003101),(413,238715522013962260),(416,1085494519158989007),(417,851279847053607069),(419,123709488013469),(420,92367366053928),(423,279805582444985171172802297897),(424,810733705035423879),(425,76171218578922891765350472),(430,1783483730783207455),(435,1139543212379906212),(436,56630687965263),(441,37363516104097206654588029968546206809652925513774),(446,887298196832829572),(447,896305396087570564),(448,950348591616016516),(449,124804368744580),(451,8389492789),(453,1335321),(454,1459221259950268420),(459,8560320698774204096645),(461,76171440408285519812329668),(464,1026932878649892996),(472,8449545648294411444359),(474,12027664488512367419398),(475,12027736546106405347334),(477,1153060607929073883),(481,16107372656),(483,1013428127551135879),(484,6641530511650326749316),(486,963883583378350214),(487,83014805782536),(488,1035945575865442438),(498,8043748802220925706402),(501,115462211051653),(503,8214613602077204696530230297436181),(505,963854443031330902),(509,15053020595190753755202),(511,923326993851793540),(513,932334193106534532),(515,986377388634980484),(516,175654130839355399),(519,51132458672198),(524,140754468610253),(528,1153060606586691772),(534,76167344708617620161298504),(536,153825243883983492761725020421144304754694),(540,549492486155345988),(541,4058707082415199346758),(543,117659824791604),(544,62128246087753),(552,16980517089),(553,14647043593583743614985),(558,1179673),(562,9076811512392852299977),(565,60480052248614),(566,2271892347914856037619194541916176),(570,9187564039927511089359),(594,118211594469529),(603,80273342496865),(610,14499438108649850052614),(611,122060220711062),(612,74357276821027540949966995),(613,1121518367771648162),(614,115462211010693),(618,441403896880578610),(620,76472860107361394892587153),(623,1153060607593316540),(626,8560329692229227577479),(634,1153045214095073425),(636,9334863232799689334808),(637,32989308690452),(640,1153045214363574429),(643,139104932995303),(652,9445872513899338244253),(656,8449572666591493243033),(660,1040449725516660871),(661,62129319976991),(663,50033617788953),(674,74356870735914802328141919),(682,1153060607929049303),(686,138003139313814),(688,15436906723),(691,968382232652865668),(693,309517049860838085356178350126),(694,125354795368473),(697,1049454175321366676),(712,9224493560170953719986),(713,131951194325124),(718,125357748822163),(725,562979093835259945),(727,1139547059999326328),(728,436899747497435216),(729,4612140932571314167849),(740,138003138920510),(742,9445872513350320791700),(743,1010196854899879905402200621122),(744,9445872513350320750740),(747,562979092895604761),(749,623996742093041386156436619440),(750,56631426015279),(751,508960090515800137),(752,1013431976714641553),(755,307042076882518952194490089516),(756,15503908999),(759,1121523316177797284),(762,13429734148748914294828),(763,76171514195260163705348244),(769,77380587593335930254500013),(774,3800421132488487018521),(775,1135039063399170220),(776,1135037413527748780),(779,1139528365549494324),(780,508963388110798895),(785,56630687899679),(787,707149264204136581),(788,136905372786913),(790,131957436039342),(791,131407076245678),(795,14765301893),(800,1139543212245459092),(804,1040435979876712487),(807,118209849376915),(808,5387097861545668648985),(819,123709152592029),(839,1121528813467279513),(843,8389492795),(849,138555311210682),(851,70126147051756743531069572),(859,508966136889810961),(860,16979828883),(863,30528181174660752589791238),(864,86321931665544),(867,563012079989465129),(868,14429757573),(869,995364241152581668),(881,131406069620886),(883,269902968640626434001976442908),(884,126454307012633),(885,121509860581509),(886,1787965337157812228),(887,8855464086055177527368),(888,1751958533056086060),(889,1823994134176776196),(890,3318039),(891,1842008532686258180),(893,2028404386586195586886435954900998),(894,9335174032860353724600),(895,3350793),(896,2150173131189928875084353894891550),(897,6107619350),(899,1040449724912705683),(900,8264650308411063984201),(901,140753663434957),(902,62569327638966539927036037),(903,1044962122512515238),(904,13154820243),(905,2875675),(906,3318043),(907,1108009218089869462),(909,32038674249289998237229062),(912,3252519),(913,120410617389204),(914,136899466543252),(915,14352044320389790793794),(916,14765432979),(917,1783483730447679532),(918,1819512527466643500),(919,1842030525603495980),(920,1139547611097391305),(921,29140346839060),(922,391835709247488007),(924,14647165198473687015494),(925,3318085),(927,10200784920),(929,3252551),(930,3318087),(932,14942340130748496445506),(933,14430027911),(934,14610298737421724516418),(935,3318097),(936,3318109),(937,3318111),(938,7342610376390283010182),(939,1139547611433148617),(940,125908511432852),(942,62129319690278),(943,131957436039359),(945,1040449724913066146),(947,756685010740740136),(948,1026900988382969956),(949,900800198816596040),(950,1134987379439861884),(951,9335174029560946368712),(952,1153058410315260133),(955,13540387581146570522690),(956,14428971029),(958,68725987008574),(960,963850593599782998),(961,1035908187637710950),(962,684627416702812184),(966,490936345016475718),(967,657604719426961424),(969,86321931657268),(970,1085494519158907076),(971,1153060609002791112),(977,563012079385419817),(978,131951059410985),(983,139103322169492),(986,122060220809369),(987,77380587629366377950445736),(988,1008886589873487968),(995,702645114417979416),(1000,139103322169365),(1001,563012082741321808),(1003,828724460756123735),(1004,8032114009534794968867087099314217),(1005,9187514500331408646344),(1011,14905532223640260370476),(1012,68725785616455),(1016,123709487816852),(1019,1153045213155139729),(1021,80273342496798),(1028,454892702174257177),(1032,968375086901174407),(1034,626467786025530756280291500194),(1035,7785431311701242953865),(1036,15034212557),(1037,68177841807427),(1039,69521167673649961417113753),(1040,68726859505751),(1042,9187514494832574906515),(1051,110016271317446433922424869),(1054,508962286787174408),(1057,70428452356703584194543766),(1067,68725315878991),(1078,68727664844845),(1087,454900949786730537),(1089,9335065921724982919302),(1091,138548934582325),(1093,6198813155830516449320),(1094,2150098844208105591415721020260358),(1096,1085493419378811016),(1097,1116972980930379896),(1099,4899495977),(1105,88859811116179601865359365),(1113,319778115947659271),(1138,1117012568181407864),(1140,454892702174257172),(1144,463922444504809545),(1145,463924093772251215),(1146,8389378110),(1148,887298197302730884),(1149,108313439240333),(1150,463922444504735766),(1152,67077793439806),(1153,1116976830361927800),(1155,51682885394454),(1156,10201063448),(1157,140754468380829),(1159,8389361724),(1160,115462211281029),(1161,1153060609405583580),(1162,60480052568134),(1165,8707894651363880632489),(1166,1040449725517078678),(1168,125908712800453),(1169,123709152665801),(1171,1121528813467541688),(1174,112713432014996),(1176,16712007864),(1177,16711753897),(1180,262470492037476332793191841836),(1181,140754200223928),(1182,12148088965),(1186,7933005284632488460420),(1187,14765711508),(1189,67624193400852),(1191,8523395679379461947524),(1192,15089571773478917521414),(1194,76471347307679524845748248),(1195,5838725145),(1197,77380587498685011130130452),(1200,62129319952446),(1202,14765744324),(1206,68725986730013),(1207,454896551270359060),(1208,14362091606),(1209,135254830145686),(1211,454896551270432809),(1213,1044961022799585444),(1214,9076816018191838306482),(1217,136904768807093),(1218,45633759518740),(1219,53332153090118),(1220,2271904730338006202848682145497134),(1221,10201341976),(1222,16980336836),(1223,90712930852902),(1224,2150190453584585897409895756611588),(1226,1139514621721690274),(1230,76171182117838041390874757),(1231,508960089106333764),(1233,1121528813736091801),(1234,62129655382057),(1235,9335097462319832735945),(1236,1139514621251829917),(1237,454917442998018089),(1241,140754200355045),(1243,7342313101425507639321),(1244,360328107062009881),(1245,68727664943149),(1246,328801260268757017),(1247,4501510013224797978668),(1248,563017029805252677),(1251,136901345706132),(1252,563012082606833717),(1253,633901773121827541579378098328),(1254,77380587588826833874542796),(1255,9187505472788638302376),(1257,136901815607460),(1258,136901949825174),(1259,77380587552798587014054061),(1261,14362091615),(1263,3726571094801937383449),(1264,563000534983155732),(1265,98410317651988),(1266,562979093835128857),(1268,563003283292266521),(1269,53332488675408),(1270,1107989974287040563),(1271,125908846542981),(1272,137455464104083),(1274,131957436039345),(1279,8389378079),(1280,563017031214342189),(1283,328789163828887577),(1284,1153058410315260105),(1285,15033171993),(1286,1008859098927800343),(1287,8560226109437798293637),(1288,14430011540),(1292,463918595274170393),(1294,67077793439838),(1295,131954214576296),(1296,1564845),(1297,1121523316177813639),(1298,117657945956485),(1299,1135012122142802076),(1300,1108003719121903763),(1301,14430027923),(1302,135254360244374),(1303,9150584977888807780472),(1306,1121531562515046584),(1308,1107994922089595015),(1309,131957435981998),(1311,33551491928950896100589612),(1312,328789163828871193),(1313,123155772080153),(1314,1121521663688900758),(1315,136904701452472),(1317,55528894341140),(1318,62129320009766),(1320,828761847507263621),(1321,67627549253702),(1323,8389509214),(1324,1153054010859249871),(1325,563017031214735420),(1327,66498336498684085033828500),(1329,101165338640517),(1331,136904701681848),(1332,846777897163571353),(1333,508946894631018513),(1335,1040435979876712623),(1336,1139533865859792992),(1337,1153060608667295932),(1338,136905372786872),(1340,68725315715103),(1342,115461875736729),(1343,68727060881502),(1345,1067447680156934276),(1346,8389492828),(1348,1040432680938946695),(1349,463918595878494230),(1350,1139533865858891804),(1351,125906229338245),(1352,1108016912322150575),(1353,1107986675551035542),(1354,62129319837744),(1356,508963389050642505),(1357,62129655570480),(1358,563012082606874641),(1359,56631627399206),(1361,8389320735),(1362,1080961229026295973),(1363,1107986675550830740),(1364,9187505487632045244551),(1365,139103322128532),(1369,9445872504553489531099),(1370,8389509182),(1372,9335183030162929844424),(1373,125355601207437),(1374,140754200363223),(1375,136904768676024),(1377,77380587633869427754893516),(1380,756688860038086696),(1381,950316152532951113),(1383,119989355976491107170304004),(1387,15302066276),(1390,4612194980714644938793),(1391,9445872513350387933409),(1396,626470203840285498541820240044),(1398,7584178224),(1400,463893304023654407),(1402,1026918033095172228),(1404,120960373399709),(1407,7674777890300112208007),(1408,139102315454665),(1409,62129319985222),(1410,62129320009798),(1412,6308716575),(1414,136905372737705),(1415,115461875015701),(1416,563012082607079492),(1417,16912310332),(1418,68727060865084),(1419,138546787393561),(1420,14765670421),(1422,68725651243067),(1423,508963389318750249),(1424,103366241058964),(1427,463926292795170823),(1431,65894242622850078675615876),(1432,81915294171144),(1434,139104932864153),(1435,56631425687559),(1437,59380540940324),(1438,59380540940356),(1442,876638),(1443,770107),(1444,56631627014151),(1446,72846340826363998915141768),(1450,108312969494662),(1451,454889953395154949),(1453,72241878047169870420320452),(1456,32040297616812779986280454),(1457,7382483003),(1460,2271899778577775274351287710793772),(1464,1085495069049110703),(1467,887253111956381721),(1468,118211594494087),(1469,262471701406026817888745537580),(1470,13422567496),(1472,463926291520200745),(1476,9150670547930928717944),(1477,1121528813870309560),(1478,1026936177184374916),(1479,454892702778335252),(1482,15435874401),(1484,136901345706117),(1485,14832083052),(1491,71335183677961894102401192),(1492,8117490733720443977873),(1493,6789217068525882196125),(1494,9298280544712867446968),(1496,131957436063918),(1498,1067478469435760772),(1499,16107044961),(1502,1278049),(1504,936845489248256133),(1506,68727664902197),(1510,101165338525829),(1514,9335178533710866424028),(1515,139104932864184),(1517,9445872513900143747292),(1520,4990042279903893563866238235623572),(1522,9076626844463339307143),(1524,828761847507329157),(1528,74357424376962982666748038),(1529,47833453633555),(1530,508963389319012425),(1531,968375085223182471),(1533,101165338624135),(1535,68915560935102388437680260),(1537,436899747228942367),(1538,6788964825709895409737),(1540,68727060865116),(1542,9445854497302611009720),(1543,1121526065091354820),(1545,815243901531111464),(1550,17614177713508382658974751463701684228),(1552,14765711556),(1553,495452590436966473),(1554,125908847050953),(1555,495452590638293065),(1558,9224480049372071608498),(1559,563012082606710825),(1560,14765670533),(1561,9445818456959444811977),(1562,120959769223301),(1563,16712007833),(1564,10847149439983603220486),(1566,9076883578784056991945),(1568,5839020054),(1570,136901345706141),(1574,55529833930793),(1575,70126147096801536703266948),(1576,125908175888532),(1577,1179745),(1578,1139548160517439645),(1579,1062977070777835684),(1581,1108003719927685270),(1584,74357203052067294224728214),(1585,139102650605716),(1586,1139547610426384585),(1588,68723033915428),(1589,1121531563320549560),(1592,1108007568553951367),(1594,136904097587335),(1595,1121531563320606945),(1596,1121528813937500375),(1597,9335137996365948010660),(1598,6308945987),(1604,139102650998985),(1605,139102315061401),(1606,139102650605721),(1607,8892375592454497796232),(1608,1245281),(1612,1153045214564843677),(1613,125908846977172),(1614,1031445274437263513),(1615,14765162643),(1617,125907571474579),(1624,7584145475),(1625,62129789599785),(1626,15033098307),(1628,120960708747417),(1630,1085493418707771593),(1631,64987400661665223802036359),(1633,9187514498681872695496),(1634,14765711381),(1635,125908847091913),(1638,14899929241),(1639,1153054010859290829),(1641,125907571515539),(1642,905324690440110215),(1646,968378385436033174),(1649,1013429776953188487),(1650,887310291930628229),(1652,122060220711065),(1655,140752589652175),(1656,463924093772177430),(1657,3800466176181677580310),(1658,5838725142),(1660,4612194980717128024093),(1662,563012082741321764),(1664,62127776063527),(1667,60478978252825),(1669,262472003526792244406432153644),(1670,1013429776952729733),(1672,1139547611097530583),(1673,16711983273),(1676,139104932995241),(1678,123160269398222),(1681,16711999657),(1685,8892402627796626940069),(1688,60479649800254),(1689,1008926177124515936),(1694,1067474069576982676),(1696,262472305979671133941301526556),(1697,47834259382345),(1698,103915929854108),(1701,110621214004751793209720892),(1702,120959769190533),(1703,68727060881470),(1704,47834258989081),(1705,454892702644117512),(1708,101165338615944),(1710,2535603288958688493228051057180703),(1711,309519165997544756919495245870),(1712,109408991109221),(1713,103912238358629),(1715,7584178217),(1717,68723637919792),(1719,123709957996701),(1723,12148048025),(1724,139103322169540),(1725,14765711493),(1726,139103322169477),(1727,463922444504735806),(1728,2150190453584401461496005454520324),(1732,17181909145),(1733,8389492796),(1734,68727060865077),(1735,2535576054278599099717986134999084),(1736,135252682408099),(1738,8412706204991989809284),(1740,76170591758966841065111705),(1741,101165607100566),(1743,62126568210473),(1747,563003286044237904),(1749,68723436593188),(1751,67077122302031),(1753,2150170652891555898194179481714692),(1754,56630956449865),(1755,277331515939669825596911108140),(1757,901179),(1758,68726725271643),(1760,68726724976693),(1763,62126568210477),(1764,68727060545581),(1765,62129789599789),(1766,563017031214809165),(1767,222108462866476),(1770,7181320242),(1772,29140078370836),(1773,15053097165180512075842),(1774,490917101146767368),(1775,62128715710511),(1778,9335137994714801275044),(1783,9297848146915528573052),(1785,1085497268072390852),(1786,626467786025566774630070681732),(1789,8388993063),(1790,1135026966690889852),(1792,360328107061862407),(1793,981897982156013608),(1795,68726725247029),(1796,563000534983155748),(1797,1819512527668027438),(1798,756690507694317608),(1801,10847149441632870662150),(1802,981897982155915292),(1803,77380587539285585618550941),(1804,6678405983748827086872),(1806,127005741097110),(1807,8187772975),(1808,1153054010859290769),(1810,67077793103919),(1811,490925348289396781),(1812,1819522976518586421),(1814,7584186415),(1815,70126184003803232857030790),(1818,1139543211977179281),(1821,77380587539282836839481501),(1824,990895282651799685),(1826,62129655373872),(1827,1085493418036633764),(1829,3726683693039764267029),(1831,1112516666678870180),(1833,508963388580765718),(1835,1121531562514907305),(1837,262474421489161483201370275844),(1841,9335169517714511872120),(1843,62129319952415),(1847,29139474219027),(1849,1153058410315161801),(1850,77380587593326032367927453),(1851,851279296895164548),(1862,860291444757594268),(1864,122105418752059091603234853),(1865,139100570427549),(1873,508967235126427693),(1875,238718270792957957),(1877,689133216293068933),(1879,124809201172684),(1884,11274616857),(1885,16643981337),(1887,1044961022799741061),(1888,262473816140686350512724017158),(1890,11275083816),(1891,1139547611433074913),(1893,16107044889),(1895,15301640217),(1898,1139532215585407016),(1900,135252279582870),(1903,8188207151),(1906,127008962584740),(1907,1139536614974398628),(1912,139103053660188),(1915,15032631321),(1916,1835033)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2507701 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa741c08a8f04b9 0x75400d8017027a 0x18b209ec55f0732 0x8ec3d6425d846e) (w 0x2a8c477423b88ba 0x10ac063823a853b 0xb642be8ee7083a 0x27d402d80611522)) (q (w 0x184c12e8175047e 0x42c1ff81fd0b3e 0xaec33f813d0226 0x2400585a1002e) (w 0x7541fe801b01ea 0x231a063c55f0732 0x22e4698825f1932 0xa1a09ecab50dba))) (q (q (w 0x20c113872103d6 0x21e444c88b50fb2 0x1a6409e8027109a 0x2ad46dd86cf0bb2) (w 0xb840888118827b 0xaec0b281dd132a 0x3d445b80170012 0x23ba08cc00b0b46)) (q (w 0x111c09e8119156a 0xa0c3af842f089e 0x169c2c0856306ae 0x167c309804b0b42) (w 0x242af867f03fa 0x2c2d285a301ea 0x9440418b308233 0x4f41b087f50ffa)))) (q (q (q (w 0x18b45d8842f089e 0x2d209ec6131d76 0x4f4117823704e2 0x169c2d085810ac6) (w 0x242af859f0096 0x2c2d285a301ea 0x7f408c82f7022e 0x1b3208cc2bb0cfe)) (q (w 0x9c3e6869304b2 0x168c08c87cb0f7a 0x167c30980f50016 0x19fc2af800903fa) (w 0x3d60958a888013 0x2615d800905f6 0xb8430483450169 0x44c0ec816d02fa))) (q (q (w 0x157c06380090b26 0x6c00585a10576 0x1e740c388008013 0x6e49085768017) (w 0x10ac212841f007d 0x14141a840b58852 0x31e24c84ad0952 0x18d421e84d11311)) (q (w 0xdc436886cf04d2 0x2f1420b86a51626 0x46619a890f0d26 0x4f607c81090805) (w 0x59627e85091c05 0x1dda07fc0ff02c5 0x243c3568d4b082e 0x1a4c35784d10d26))))) (q (q (q (q (w 0x58e55a88f5087a 0xcdc1b882450d59 0x17d41c483d882eb 0x17543a48441086a) (w 0x2a14208878c82fb 0x380437641d5881e 0x125449c817d086a 0x295c26084bb0926)) (q (w 0x1cbc3958d0b0eea 0x9bc52b417d8e5a 0x142c53841dd91ea 0x89e09783f283d7) (w 0x3fa0d6c1ad0ea9 0x168413c40ff8216 0x8ee36b85cc846f 0x1362128c5031565))) (q (q (w 0x174c2f3425988ee 0x56e2ea815a84bb 0x39ba12fcc7d159d 0x31f4078427181d2) (w 0x9e662d8be081e3 0x5a2020c0450081 0x5a2022c1a51a7a 0xe443ca416991f6)) (q (w 0x55e1618156834b 0x197a141c0190b25 0x702007cdd5001e 0x376c3bf83fb0a5a) (w 0xfec3498372850f 0x1292158c7270eb6 0x1aba16ac37f0702 0x388216bc69509a2)))) (q (q (q (w 0x42c0d542d98db6 0x6ae43183091046 0x327a174c6d914e5 0x16d463c430981fa) (w 0xc6e12889ca8627 0x1a1c18d8e350039 0x4143fb8cef0cf6 0x96218dc5110dae)) (q (w 0x96628885590a02 0x9c4578c8d0245 0x96612c86d711b6 0x242c71a831b0ba1) (w 0x22bc01388db0dae 0x201212cc51104b2 0x96612c87a1030e 0x243a18dc4370fd1))) (q (q (w 0x57e0af832182c2 0xd1621a843314ad 0x21721a5c9a918a9 0x9bc2c54355804e) (w 0x5c41ed426b84d6 0x106c2ab417187ba 0x1474733426f8aa6 0xe260c1880e86e7)) (q (w 0x189a1ccc303049d 0xe243e6409b8136 0x46c407439d8732 0xf662868c348797) (w 0x30921f9c3851701 0x203a207c49909fa 0x33cc407441f92ae 0x3b941c982da884b)))))) (q (q (q (q (q (w 0x4b466a42db8abe 0x98421586108853 0x10ce29281dc8857 0x69c438820d0c2d) (w 0x83421f41a790e6 0xaac15241a7834e 0x313c01c897a841b 0xce467c42a58cde)) (q (w 0x19dc53a8bac8557 0x4060808eaa886b 0x13bc2a484110d55 0x111e08d84c0887f) (w 0x115e01680330421 0xb6a149c5ed0525 0x148c2a442db8b4a 0x984541445b88b6))) (q (q (w 0x104e20989c088f3 0x164a24ec0271131 0x294c50e44a18a52 0x35f407c8592894b) (w 0x14a2253c4971556 0x3dc2c944cf825a 0x3f42c944d997fe 0x43c26644e7821e)) (q (w 0x148e1968b1c899b 0x164a2b8c4e90b65 0x26e04d81470122 0x1d622c6c3bd07cd) (w 0x24f40d3458f81ce 0x1c1c24f881e8b33 0x81453185930586 0xfa2102c12f0852)))) (q (q (q (w 0x164a035c06b00ba 0xc22214c1330262 0xcfc6c5459b8a1a 0x16ce24b89228b3f) (w 0x173602e805b05d9 0x4c4515871707c9 0x178c2cf45d18d02 0x362c12482d28bb3)) (q (w 0xd9449c45e7867a 0x18dc1c045ed86c6 0x2a9a2fcc4ab0e52 0x1826332849b026a) (w 0x22aa308c027115d 0x9c4564617804e 0x189e2778d8e8c4b 0x1a8a315c19d0f99))) (q (q (w 0x30dc64844e189c2 0x109c607462d8b46 0x157c75f899d073e 0x18e62c984278b46) (w 0x18fe16780e90df5 0x157c33b89f10c71 0x1a563078ba68c73 0x2d54161849f0b21)) (q (w 0x7462d1855f03a2 0x76a2aac6d70aa9 0x303c2f7825b0d92 0xe7c21445918012) (w 0x1c5c370469d8b22 0x299c172892101c6 0x165c34e85911366 0x168c33b8595078a))))) (q (q (q (q (w 0x28ec2ae40e38abe 0x15e45d381d1045e 0xb9600485a30abe 0x1a5413f822f1475) (w 0xb9421181030dae 0x1a7407189b30dc6 0x157c33b8c370b22 0x38e31680090b46)) (q (w 0x28ec05d8a230c71 0x1a5405dc22f0466 0x242d1855f0dae 0xa4370427f9366) (w 0x108c13f42e59156 0x9fc05d8ba684ff 0x26cc2af82e50dae 0x2ee00485a3186e))) (q (q (w 0x76a13fc6571789 0x24607825b084e 0x1b5c45542e58bde 0x1a8c31c44238052) (w 0xff420286950466 0x168c004855f079a 0x1eb21e6c2e50726 0x7f41e644279546)) (q (w 0xb9405d85970b2a 0x19dc61b89b30846 0x2ee00485a30abe 0x2ea0fec39d118d) (w 0x200205dc62d01c6 0xb9645580e39546 0x7442b384e1129d 0x17fc2bb8579008e)))) (q (q (q (w 0x7462af85a30466 0x17f4160897d1a65 0xd040e88ba7047e 0x168c5b880090cee) (w 0x18a441585070abe 0x141c0fe862905ca 0x2ee689862d0176 0xb520e8c4810ab1)) (q (w 0x8ce24b8b8d01f2 0x8cc67281091421 0x125c52380bb0a52 0x38608580e08467) (w 0x271c5ff8b9b0c6d 0xb0615d82fd0bca 0x3fc55484270f79 0x19dc34680e10582))) (q (q (w 0x348c05d801705fa 0x3fc6c681a681ff 0x89c544807681ff 0x3de15d810701ee) (w 0x22b4160caa31005 0xc0c00b8233079b 0x4bc1e644238176 0x3fc3e080bb0846)) (q (w 0x9fc16740ff8176 0x3ae2211c335079b 0x348c05d8ecf185e 0x18dc5ff44e181fe) (w 0xbf4622850d0222 0x13840d385078576 0x4d2294cd230176 0x289c4e741358d92))))))) (q (q (q (q (q (q (w 0x18222aec1a91442 0x44c4e385730d92 0x1674346855d00ee 0x291c09b86a50cee) (w 0x3fc69180bb05fa 0x30bc3f140ff8a52 0x3fc27081a68a53 0x1386632876e81ff)) (q (w 0x3fe05d80ff073a 0x2ca2b9caa31015 0xcd442c85718ae2 0x233c0d384e1073a) (w 0x271c09a8aa689c3 0x157407085930226 0x2f5c283859d0d1a 0xbf452380170cee))) (q (q (w 0x348c05d80ff09c2 0x291c026843481c3 0x2a9c09788b501ff 0xaec07a84d9020e) (w 0x41e3e4867705fa 0x41c089c19d1185 0x4d6523804c820f 0x233c26cc3350ae1)) (q (w 0x38408381a710b2 0x348c09a84e191da 0x10a425045078176 0x8ce09782328943) (w 0x21642aec4d911d9 0x2ec69184e08b23 0x8ce00b823289c3 0x145c35c8c310941)))) (q (q (q (w 0x1f240c787eb0b2f 0x22d427084970466 0xb0c42144e18a0e 0x202a283c4290942) (w 0x145c2ae459d830a 0x233c618818f0fd6 0x63c3f5455d892e 0x128448e8b8d01fa)) (q (w 0x157624b855d0852 0x157445a80ad0b21 0x69c27083030f92 0x2ec4678859020e) (w 0x1f32083c0e11a46 0x1f043de8c2f0052 0xc0c08380bb033a 0x348c0e682fd034e))) (q (q (w 0x318c3d544e18606 0x1f0461787cd0666 0x69c270877910fe 0x41c05d87c105fa) (w 0x39c69183030f66 0x164647487aa8abb 0x16442cbc4970b2d 0x1f0461787cd0aba)) (q (w 0x41c69180bb0f66 0x138417e81a70606 0x30bc45444e1833a 0x1b8449d455d913a) (w 0x262c27082328b23 0x17be3648b988b47 0x15722d1c19d0b45 0x25c22aec899009a))))) (q (q (q (q (w 0x1bc0a745ff809a 0x1fba0e9c10503a6 0x30bc3e681d3032e 0x13842d1855d0bfe) (w 0x67408380bb1a46 0x49c04a807683a7 0x414392814f17f6 0x15740cf879e8abb)) (q (w 0x74c3e081970fc6 0x41c05d84e1033a 0x21320e9c4e1148e 0x2a743c845ff826a) (w 0x73415587d50aba 0x17fc42e8a471096 0x214408384e10b46 0x73669180bb03a6))) (q (q (w 0x362421a86bb0bf1 0x3dc07a8d7714d2 0x3fc15d819d0f7a 0x168c0e681a7002e) (w 0x38469180bb09c2 0x4d446340f5820e 0x141a07bc8ab05ca 0x3dc24b8abf0bde)) (q (w 0x13461781fc81ef 0x69c42782331156 0x41c52388bb01ee 0x3d407080bb1a46) (w 0x69c617884e81ff 0x22ec0838d2301ee 0x4d607080bb01ea 0x22ac2cb88090fc1)))) (q (q (q (w 0x1efc09a88c70052 0x22ec07b81a701fe 0x38407a884f0176 0x1de443f40f79a46) (w 0x1f8207fc1a712de 0x3fc45541358b2e 0x69c61788c70052 0x3fc199813481ff)) (q (w 0x30bc46380291156 0x3dc18182fd034e 0x41c07a88bb109e 0x38605d8d2301c2) (w 0x18c455e84d9062d 0x16a405d88bb1a22 0x38c18b40f581c2 0x19dc44d8a090eae))) (q (q (w 0x3d445580e10c62 0x13407181fc81ef 0xf4c05d80f51156 0x2e2a05dc20101ee) (w 0x34640fe82e50602 0x2ee07080bb109e 0x2ec0d385a91305 0x16a433b8c7701c2)) (q (w 0xe940be40bb81c2 0x16a461b40f5937e 0x262c0ce80ba81ef 0x2ee07080f70176) (w 0x51c08080890701 0x1ae4087807681c3 0x1264391407798c6 0x3fe08581a681ef)))))) (q (q (q (q (q (w 0xaa2083c5170fbd 0x42e23d846f19c6 0x217209ac019165d 0xa6c10841cd9c1a) (w 0x84600f828283a7 0x842119cc0903f9 0x140427a82118046 0x1a6438041d183a2)) (q (w 0x296c1978c088507 0x147c6d342a98d26 0x44608881a68557 0x357a09ac01f0269) (w 0x144c10842e58c36 0x11ec10843178a06 0xcf471386ac865f 0x10d653f889e874b))) (q (q (w 0x11ee6128b011585 0xe1a270c1830ff9 0x1a3c689824f0dde 0x13843dd830b0356) (w 0x1b5c1dd41ab9266 0xe1e19a890e849f 0x30941f8849b0215 0x391a1ddc393081e)) (q (w 0xa9e23e8391054e 0x273227ac5171869 0x3082200c5030802 0x141e18b85019242) (w 0x144e03c80ef0281 0x32fa28fc5331a81 0x2f0405543b98772 0x43c44540ab8196)))) (q (q (q (w 0xc961c983248b2f 0x12aa217c42f0769 0xd1c0d3416582ca 0x380c2878cce868f) (w 0x14f423a45a394b2 0x16a627489e088eb 0x17be19a84f113c1 0x2f922fcc9d5034d)) (q (w 0x6143d945ff8606 0x182632e83a4830b 0x1fe1d4807f07b9 0x36ca174c60105d1) (w 0x186e0ea84c117e6 0x18a630e82670c75 0xcb415a8b150c7d 0x552316c6931402))) (q (q (w 0xadc07480d713ca 0x1c5429a852d096a 0x1cac396825f0dda 0x186c1ea86290c5a) (w 0x310403986931402 0x9c47340738882 0x5561248a9a81af 0x24e415884610525)) (q (w 0x104c22f83de84bf 0x3c06a84be896b 0xf5c376826b0862 0x1f646e6825307aa) (w 0x18741338e250c52 0x1d422086930456 0x3e041800700f6 0x359c12f845f1349))))) (q (q (q (q (w 0x1c220800f1abe 0x17940d1400f8106 0x1bcc06a865f134a 0xf54149872d0e56) (w 0x12ec54c81dd097a 0x3c1fc84930a5a 0x1c03d80750d26 0xce46fe400f8106)) (q (w 0xb740d340759c2a 0x68e17e81a681ab 0x452115c2e1034d 0x4340d34115858a) (w 0x3ee07d81a6821b 0x69a129c2f9034d 0xaec0d3425f85f6 0x7660ec81a68527))) (q (q (w 0x76a15dc2c50619 0xb140ef41db858a 0xb761a681a683bf 0x69a170c9d3034d) (w 0x29f40d342f98686 0xbf655381a685f7 0x69a186ca93034d 0x24440d343439642)) (q (w 0xf5660981a6869b 0x69a1ebcbab034d 0x29140d341a98352 0x10c664e81a687f3) (w 0x313a25eca5f034d 0x2fa40d344bf858a 0x18de54781a68c37 0x69a31cc2c51a89)))) (q (q (q (w 0x38740d3463f9c32 0x19de74981a68cbf 0x69a347c2c51be9 0xb140564397872e) (w 0x1a564aa81a6815b 0xd234ec2c51d19 0xb1427c4035858a 0x1a8616289ca89f3)) (q (w 0xa20b6c16d034d 0xb141e44029858a 0x1a8e1628e768793 0x69a355cbff034d) (w 0x240d346b18e22 0x2d616280b48013 0xfa0b4c2c502d1 0xb14063403f858a))) (q (q (w 0xd461628350818f 0x11218fc31f034d 0xb1416d4045858a 0xa9616282a485b7) (w 0x1a9a35aca51034d 0x2be40d346a7858a 0xb161628324834f 0xc9629b85310bd9)) (q (w 0x8422f6c1b705a5 0x3a9a35dc5050a2a 0x41407b46c981de 0xcbe237832e8dc7) (w 0x15f2237c1c519f9 0x12c433781090d46 0x4244f746a38952 0x842d985d08ddf)))))))) (q (q (q (q (q (q (q (w 0xc416a87848043 0x2de46bd87fb0306 0x2782010c021092e 0x1a4c6ae45b3867e) (w 0x125c34084648ba3 0x1a4c03a86ae88cb 0x142428684651bfa 0x84274850b09fa)) (q (w 0x23d427681428043 0x243a03ac90f156a 0x1d619c807509e6 0x243c6c582d70dcd) (w 0x82c1228d8a8287 0x203a105c1b7067a 0x1c5c4904245804e 0x119624b8d7918b6))) (q (q (w 0x377227ec4890155 0x398c2ac46f9836e 0x16dc2bb46fb94b2 0x76a1c8c3910bfa) (w 0x15dc256804304b6 0x17f633186651c9e 0xcd419981071171 0x17d620b85f4820f)) (q (w 0x8862db822107e1 0x22d46a783610ffd 0x362436b86db1172 0x1c0645b80bb115e) (w 0x22aa382c6151965 0x522380c70112e2 0x18de31b80ff044e 0x17d235ec6bd0c1d)))) (q (q (q (w 0x8a46d58dc1037e 0x1c1e0828c508beb 0x75c2be82610091 0x21341c383548093) (w 0x237432d8b0283af 0x6d470482cd085a 0x9c4c3860f0afa 0xa5412e42618ac6)) (q (w 0x196c54d835f0822 0x367c4878cb31b76 0x22d430a85850532 0x9862b18261115e) (w 0xcd4443850d118d 0x9840838027130e 0x75e27481d709d2 0x986274838711dd))) (q (q (w 0x75c130888300d9 0xe8c2db849107a6 0x19bc0248c9b07fa 0x16941de813d06fe) (w 0xe4c1f483f10b76 0x125c669881703e2 0x1af411541d7802e 0x1240eb81d902da)) (q (w 0xef409e837f1936 0xfa4337867307fa 0x5c40b83f10b6e 0xc7a024c39319a6) (w 0x1241e8806b0cca 0xfa41f885a5092e 0x334c00b88170726 0x1a4251814680d7))))) (q (q (q (q (w 0xfc42d2849707a2 0x5c40b839307d2 0x231a034ccd30092 0x9bc4438189079a) (w 0x39c13b85410dba 0xae42f1860b0c0e 0x2d40348c9b007e 0x16dc024813500d6)) (q (w 0xe4c0f883f10b76 0x205c24b84990cde 0x146a01fccd3002e 0x110c00c40498836) (w 0x1e6c601878a80d3 0xa6c54a406b833e 0x213c45e88c30f3a 0x110c16d806b016b))) (q (q (w 0x106c09a847108e6 0x42c22a849709d2 0x334c24c8017007e 0x223432d8b1e80d7) (w 0x22fc19f833b059e 0x213c45e88c30fc2 0x196c58f800482db 0xb4c16781b7037a)) (q (w 0x766146861883af 0x7c635485b11abd 0x1e2420584730269 0x18f4155829b1272) (w 0x1f7c47981d903e2 0x75c19f832d067a 0x1f543f584550922 0x5b406785ef0fca)))) (q (q (q (w 0x604407426188aa 0x12c13087ef118e 0xe0407385b70b4a 0x353464d82c50572) (w 0x4dc003839300d6 0x5c01f810b092e 0x4d2035ccd30932 0x246c1f6841d0886)) (q (w 0x126433783930b7e 0xfc6698017102e 0x12fc4d380688303 0x6e2034c66f07da) (w 0x4d418b841d0d46 0x1b12130c4990cd6 0x6543cd426f8d46 0x9de01386170fbe))) (q (q (w 0x9dc462819f0f4d 0x19ac1378517092e 0x22d435b879a84df 0x1e9a13bc027109a) (w 0x9dc42d88eb0d6e 0x984239826f0bc6 0x1ac03485bb0b6e 0x115440b84970726)) (q (w 0x126400b803f0216 0x2d2034c18119a6 0x1ae274845513d6 0x1694035825f0c6d) (w 0x11c4239844307da 0x1a4218841b026a 0x205c01f810b0302 0x334c1c980170932)))))) (q (q (q (q (q (w 0x22d408381d6807f 0xbd40138611109a 0x115420d80cf091e 0x1f7c2f788b880d3) (w 0x7c431e406b9156 0x116c233829b03b2 0x1f943ea87eb0f12 0x2d64f085ef065a)) (q (w 0x2d43d481950fdd 0x33e0b688c6816b 0xef418b806b016a 0x12c274806907d2) (w 0x338c57f821080d3 0x30941c9840f0a12 0xfac66985930122 0x11cc57f40b5807e))) (q (q (w 0xfa4032803c820f 0x203c19a89e0807b 0xf422a85490a4e 0x41c18b806b019e) (w 0x39c09b800700d2 0xf6048804b09d2 0x122032c5a509c9 0x131c1f4831709b6)) (q (w 0x24409683c10772 0x5c290803d00d3 0x2440328c5105f6 0x334c2c980b500d2) (w 0xfc3838c2507d6 0x25b4477403d8726 0x39cc032c8c50fda 0x1ae05788c480d3)))) (q (q (q (w 0x1b9403440af8606 0xc5c1cd80af146a 0x2d417d83e10886 0x106c01e83930e0e) (w 0x1aa034c03f184a 0x1a41f6806b8b76 0x164c05a803d0122 0xfc38383eb19a6)) (q (w 0x1ac1f840698726 0x24405a803d00d2 0x1c1c1c98cd30b26 0xdfa01ec03f07d6) (w 0x1a61f883e70122 0x6241a985b30fc1 0x158c048801f0a06 0x3144073870707a6))) (q (q (w 0x120c612841b09d2 0x16dc0348471090e 0xf400b8cd307d6 0x1ae1c9803f05f6) (w 0xfb428d80a50d1d 0x1ac1bf84070706 0x16dc034841b0906 0x1c1c61283eb007a)) (q (w 0x5c669803f05f6 0x17ec00d403d8726 0x1e2200dc51b1d5e 0x1f3201fc7ab0336) (w 0x1efa034c7a9031a 0x1ae3f0879d031a 0x1a401e89e90f8d 0x140c035803f007a))))) (q (q (q (q (w 0x120c24384710036 0xf41c983e70836 0x19fc616403f8b6e 0x126426e8c51035a) (w 0xf4477281a50a36 0xfc259802705ea 0xbac3f740698a86 0x32f42db83931de2)) (q (w 0x17ba035c75901ce 0x263400d409181ce 0x32f42db83931912 0x2bc0c887cc815f) (w 0xf43ac806b0122 0x6443de406b8a86 0xf4034806b0fbe 0x1ae285861680d3))) (q (q (w 0x3b94048c1b50bad 0x1f843df82f507a2 0x1ac01f803d118e 0x28c22e40b580d2) (w 0xe412d81db019f 0xe4c3318e4f0aee 0xdfa085c8910b6e 0x3b9461e80390046)) (q (w 0xbca0b6c0170abe 0x34ac0ed82170426 0x155c32280c88303 0x15fc23c80cf014e) (w 0x328c06c80db0302 0x59c01e801706fe 0xe4c2db848316b6 0x42c0b683d1089a)))) (q (q (q (w 0x2d4448840f0a12 0xa9462840a7807e 0x3261c9809d006e 0x328c3e680e705d5) (w 0x2244064837f014e 0xe4c00b806b016a 0x1a401f85b7007a 0x198c2ec857680d7)) (q (w 0x76a053c39312e6 0x24472340b5842a 0x29c048c4db0a36 0x1d642db80c90792) (w 0x1efc3f080af118e 0x1a40358021007a 0x1d6406c80a6819f 0x10c2ec857e814f))) (q (q (w 0x12426d80a7080e 0x231c3f080cf07e2 0x1ac3ac8021015e 0x16dc1c9801700d2) (w 0x190c55e806480d3 0xdc02183f10afe 0x843ac85b70726 0xdc10e8064806f)) (q (w 0xde0108759002e 0x19601080af0121 0x1a3416382a703b5 0x1fb2035ce470b6e) (w 0x1ac3e588ef00ca 0x12472383f10072 0xdc26d84c30a36 0xe4c01083bf015e))))))) (q (q (q (q (q (q (w 0x1a401f85b7007a 0xf42eb87ca806f 0x1a447781b50fda 0x34ac05a864a8073) (w 0x2e24021844b1c5e 0x19042fd85af015a 0x16dc1c98039131a 0x22dc01e87cb007e)) (q (w 0x16a201cc03700d2 0x3794477833f01da 0xe4c3e587ed0072 0x282201cc069007a) (w 0xf4c0d586db0bfa 0x191a021c5b70726 0x10c17a85fb0daa 0x38bc1e883e30896))) (q (q (w 0xfc01b80390176 0x146a01bc5b70726 0x19bc04983911122 0x31c62886410d4e) (w 0xe4c01b801306a2 0x45201bc5b7007a 0x12c4337849b1d7e 0xf41c980370952)) (q (w 0x323c00f40378b6e 0x12fc1c083910126 0x8f4184866f0932 0x16dc1c980170952) (w 0x11c41d84039806e 0x126c09a84bf0702 0xfe2db8393002e 0x10e00f84710b19)))) (q (q (q (w 0x1ee41f384870ca1 0x314407e837f0f0a 0x143401e8017007e 0xe428a85050086) (w 0xfe1c985b7006e 0x141401f80c90441 0x16dc1c980370072 0x10c1cb8402806f)) (q (w 0x314407b866f026a 0x16dc00b8111125a 0xe61c980370d62 0xf9c25484830035) (w 0xdfc1ff84030702 0xdc35885b7002e 0x37a00dc0390726 0xd3201fc04308fa))) (q (q (w 0x6a021c3970cde 0xdc0218393007e 0x1f1c3df401b8b6e 0x1f840c6879c807f) (w 0xe401e803f0312 0x101c06f8487081e 0x1ac400b85b70086 0x6e00d8393006e)) (q (w 0xde24d84990269 0x1f5a01cc08d020d 0x14743da403f8a4a 0x125c228885d13fe) (w 0x12624b83188087 0x592021c0430fe9 0x129442985e91592 0x147429e8a2d0746))))) (q (q (q (q (w 0x125c6668681025e 0x10e144804310b2 0x10c426834906a9 0x19632d8e4a8087) (w 0x213a034c5151751 0x10e3fa80430316 0x2092035ce6710b1 0xf5456487670792)) (q (w 0x2ec5558d7d0b2e 0x236021885b092e 0x234048cec5109d 0x2164295884e811b) (w 0x214c04687570042 0x10c42d86790176 0x1d5c035408d8fea 0x14743fa80bb10a6))) (q (q (w 0x216c33c808d18e2 0x214a053c4970086 0x31c428e80bb00d6 0x216c24b8679011a) (w 0x612035c7f50086 0x150c29f8c5b025a 0x125c33c808d18e2 0x216c36a87970fea)) (q (w 0x23603580a70086 0x1e5c04685a3109d 0x10c42d806b0daa 0x243c42e406b814e) (w 0x132c28681cd09d2 0x216c762884f1026 0x1fd2046c06b0086 0x2174046851d13fe)))) (q (q (q (w 0xd846a7406b80d6 0x29e33d8a08811b 0x380c425847700fd 0x153c22a8419065e) (w 0x2ec42986d7049e 0x1ac426804310b6 0x2be551885c815b 0x1fd4035884d015a)) (q (w 0x1154244807e815b 0x1b6c619854f1096 0x213405d8853015a 0x1fe021885b00d6) (w 0x1fc3d98b35015d 0x10c42d806b109a 0x142c057407f8fea 0x1ac42687f500fe))) (q (q (w 0x399c3fa407f8122 0x10c42d80bb10a6 0x191a048c07f0a3a 0x1edc76a8445089e) (w 0x1b5403f85b50bf6 0x10c42d809110b2 0x2b633d875680ff 0x24442c807f009a)) (q (w 0x10c42d806b109a 0x1ac1a4884c8087 0x1c6a021c04310ba 0xca427d404d80ae) (w 0x1ae1af8dde80af 0x18543148d010645 0x14c429b83fa80ff 0x99c13283228123)))))) (q (q (q (q (q (w 0x2d605d87da815f 0x2ae2063c53b11c9 0x142c26f86c30842 0x33e37b82308193) (w 0x204409885990f09 0x1d244dd87e681b7 0x1f5c6e6852d0a66 0x342a06fc6150d26)) (q (w 0x29fc6e68dbb06be 0x1a4c4dd86151a9e 0x41e21387cc81fb 0x42e3a6846d0e71) (w 0xd1430f85330875 0x4d64368dce825b 0x197a0b2c027020d 0x36e149825301b6))) (q (q (w 0x1a0428e82e712e5 0x4443de88f501aa 0xcd43d5829302ca 0xd5c35783270672) (w 0xd1c3df41678d26 0x1eac0b286270f7a 0x1c19c83350656 0x5fc0b2807482db)) (q (w 0x362c20b85471a82 0x187c0b384d102da 0x1c47a8ab502ea 0x1d634983570f8a) (w 0x36c1a1898f0085 0x1ef4088826704da 0xcdc0b287ab02b6 0x46419383390656)))) (q (q (q (w 0x23d455a8163087a 0x1f0c34987c5000e 0x1efa03ac35700ea 0x36f41a3893909de) (w 0x179460487ab0d2e 0x37243de87c10552 0x4643e181650012 0x2ad421e86150c3a)) (q (w 0x1f14003807511ea 0x1534065407586ae 0xbcc263806300ba 0xc4c49d8133143e) (w 0x68c149867b1472 0x56e0c187fe81b7 0x59e34187010f7a 0x10a0b6c2250085))) (q (q (w 0x23c02141819cae 0x2ec0948824811f 0x6ac56e80428253 0xee082803a830b) (w 0x1f4a0c4c30f16c5 0x7b417c418d88c2 0x94c1498d9105de 0x9447c82348323)) (q (w 0x1ad40cdc1270256 0x6ae0c7873e834b 0x1e2a0d6cc910205 0x1f3c3fd8193012a) (w 0x9404a87888327 0x49c0c9817f030e 0x3fc0a48bfb029e 0x97c0a4409584be))))) (q (q (q (q (w 0x97c0d280950f26 0x2540ae81370062 0x97c04a8793029e 0x64e25b87b8812b) (w 0x64c30d8c530015 0x25412f812b024e 0x25633d82fc8017 0x3fc12f800b0291)) (q (w 0x5941a387bc8017 0x2c0c18193835a 0x73633b880e834b 0x12f406f84fd1015) (w 0x19c13e8273100a 0x201c1778a6f0322 0x14340e6845d0ff2 0xa4c06a87f307ae))) (q (q (w 0xd1c3ff811105fa 0x19e0d2800b0f5a 0xd5c47a852d0a3d 0x243c6c5841700ce) (w 0xd1c06a87ff064e 0x150c0ae82930222 0x6940e687f9100e 0x199428681a680cf)) (q (w 0x6743ce406780ce 0x67c3df40df8f0e 0x2c0d641a58332 0xf5a033c067034f) (w 0xe2c3d841cd8526 0x73600581cd03af 0x356149811101a9 0x20145868d4f1015)))) (q (q (q (w 0x16c05541d98176 0x202c24489270196 0xa0413a81d91a9e 0x2ec402800b06ae) (w 0x13f4729880a8157 0x1aac3ff8a350ffa 0xa4c3fd80d90262 0x2ec402867b022e)) (q (w 0x121405a8d0c81b3 0x9f406c8bc1144a 0x6a4177819104e6 0xbe416e839d0156) (w 0x75c149818301aa 0x19c0d381e70cf6 0x31ac3e440ab8016 0x57434a839d1a9e))) (q (q (w 0xd8405d87c30cf6 0x12244b087c881ab 0x9d406540d98f86 0x7343de853501b2) (w 0x4cc030805b0352 0xd840f380bb01aa 0x19c0d380ab0f5a 0x2c0fc405b8016)) (q (w 0x16e02d845d00b6 0x1e9c030c1110129 0x2ae02d80670332 0x2c05580610f95) (w 0x2bd2030c05b00ce 0x122436d80cb181a 0x2ac3ae87c88157 0x17403181f305c2))))))))) (q (q (q (q (q (q (q (q (w 0x43431f81e105f2 0x1f0c179830d06ae 0x2ec33d85f9012a 0x2c14980310f96) (w 0x16c0d3806702ba 0x9343ff40ab80c2 0x36c3fe88051016 0x30c0658abb090a)) (q (w 0x17403181f3154a 0x4341ab80bb0b26 0x18e17c82e101f6 0x1b6c5868c0d07f1) (w 0x3b64179830d00c6 0xa4c33d85f9012a 0x60c030805b034e 0x2ac0c1880d0156))) (q (q (w 0x9c3ef405b80ce 0x2c02d828e80c3 0x17c42098b3c80b7 0x187c2b5814280c7) (w 0x1a4c36788f50c42 0x2d5c10d86ec80cf 0xdb41ad8d0b0e56 0x21b4031806706be)) (q (w 0x18e349818f164e 0x68c0f38193051d 0x1ff2033c00b00b6 0x36dc00d82491482) (w 0x25640588071006 0x1d4414383f509ed 0x18c4368dcf0e5e 0x243c6c58417012a)))) (q (q (q (w 0xd7c1b5836d06b6 0x60c34987f9100e 0x29040da834280c7 0x50c3fe832706de) (w 0x23d428e85330bc2 0x4441a387ff00c6 0x324412980430a1a 0x11740d5828f035a)) (q (w 0x19c0c187f9100e 0x200a031c00b00b6 0x6d4004822b1ac6 0x1ff407e8a41100a) (w 0x4441a387f70ffe 0x117414781ad0526 0x19c0c187f9100e 0x94c02182990016))) (q (q (w 0x68c03186310dba 0x1ffa004c6a500b6 0x244078027068e 0xa3c0f380670306) (w 0x2c02d81a3035a 0x2e01087fc8013 0x1ca02dc89710e9 0x5c1be406380f2)) (q (w 0x1ce00b82d480cf 0x1e0401380bf11c9 0x101c201859300e6 0x1e63b6801707fe) (w 0x19c25481b103d5 0x1db403c87850702 0x10a03cc0170806 0x120c19740958b8a))))) (q (q (q (q (w 0x30e0d280de8157 0x330a065c0bb1049 0x6c2fb40d58176 0x36e181855c81b3) (w 0x36da06fc67b0bfd 0x37426440fb8ba6 0x43600b881481bb 0xeea088c5d316d1)) (q (w 0x9a40574143802e 0x64630e82e4815f 0x387a00ac0150081 0xebc09640418d26) (w 0x64e010876e825b 0x10a0d1c30b0085 0x16f402141a58b86 0x6a62e38042834f))) (q (q (w 0x10a0d5c5b90085 0x16fc02141b18b4e 0x75e2d68042839b 0x10a0ecc3010085) (w 0xa8c02141e1855a 0x7b6150804283d7 0x10a04fc09f0085 0x29402140a38146)) (q (w 0x26604c8042814b 0x10a04bc0970085 0x24c021408b8116 0x7c617f80428127) (w 0x10a0f7c1ef0085 0x27402141f383ea 0x10e10f8042813b 0x76a0fac20103fd)))) (q (q (q (w 0x80415741db8402 0x7fe10085ca83f3 0x362a100c2010575 0xf9a108c33d0df2) (w 0x96c0ed42138156 0x1a3210ac5770af6 0xfb210bc6790346 0x28c5a6421f814a)) (q (w 0x87c3c28651012a 0x1dac04a82131a66 0xffc1bf859300ce 0x2a2051c403080e) (w 0x28c1e980bd05aa 0x29404a83ec8147 0x2960d5857a812b 0x31a2054c1370061))) (q (q (w 0x12a205ec5e304fe 0x6d405e42138d96 0x164c0d580a50aee 0x29603c838300ce) (w 0x12bc3c084e913d5 0x1e0205ec0670cfa 0x184c41086cd0a8a 0xe041c180bd0b2a)) (q (w 0x2f603c869306fe 0x77c0f880a302d9 0x309c11781eb0f02 0x1da42c986130c5e) (w 0x952051c7830806 0x41405e80a30dbe 0x1a942c98195004a 0x122c05280790d06)))))) (q (q (q (q (q (w 0xf4c201854307fe 0x1e02051c78f08c6 0x1e0c0f88c05040e 0x176a0b6c3d300f2) (w 0x2f422a80cd0856 0x27c4b68025020a 0x5b40eb80a303c2 0x29434186a50b26)) (q (w 0x9204fc0790a86 0x27c3dc82350472 0x19c1bf80950ed6 0x1e2012c5930152) (w 0x2c3c21140958ae2 0x6d42be85e31c0e 0xe0404a87690426 0xe0c0338031066a))) (q (q (w 0x960128079026e 0x4dc01883810959 0x96033802501fe 0x19ec1818c6b1b31) (w 0xffc1c086a500ce 0x164c09b8031080e 0x96012889300f2 0xc601283050f09)) (q (w 0x3bc0a0802b05a1 0x19e29e80c68057 0x357a037c06f0d81 0x13cc158407989da) (w 0xc204ac90f09da 0x27e6ac814d0256 0x28e04f85cd0061 0x4077888d0c59)))) (q (q (q (w 0x20c03140a5865a 0x1a4c0ea84b50972 0x18c3a48e2880c7 0x1fe440387ad0a5a) (w 0x1ff42208027101e 0x3074052893880c7 0x2f12052c6931402 0x1a4c22080a50bd6)) (q (w 0xcc1ef40a583ba 0x2f1407782d30c66 0x1cac22986ed066a 0x1c0c08e8b471402) (w 0x295c0ee821b014a 0x1fe43fe869300c6 0x9c3d6880f100e 0x1f32031caa30067))) (q (q (w 0x18c4ab80a5804e 0x19c418e40338066 0x45c17682f306ae 0x18e33f81f3016e) (w 0x1041ad80950dcd 0xcd44878119178a 0x9c40788070d26 0x18c29a852d13b6)) (q (w 0x4dc00384b303e2 0xeac5b040638882 0x17ac0be800f041e 0x1043d1835b0532) (w 0x1a4c19a8119178a 0x3e013880f100e 0x2d84379807b041d 0x47c0908e0b0662))))) (q (q (q (q (w 0x33d403582991b3e 0x2c245a2853506c2 0x228a007c00f0a6a 0x1c84078800100f6) (w 0x1c007806280d7 0x22a2007c033026e 0x3c3fe80271546 0x184455188dc801f)) (q (w 0x3e00788050966 0x295c54c80271151 0x201c07e40638c2a 0x18c29a8027101e) (w 0x3c0198137000e 0x28b462d807c801f 0x371a019c681092e 0x14c0a840638662))) (q (q (w 0x7a40a082b71b02 0x277c04181bf171e 0x29045ab80ce80a7 0x14402a814080f7) (w 0x1f63758c3480a3 0x87204ac1a7042d 0x6a434640a9821e 0xce0978032816f)) (q (w 0x19cc24d80df0061 0x31e19989e2817b 0x30da04fcbcd013d 0x358451640cd834e) (w 0x76405b40cf8cf2 0x3c6337821481bf 0x19e40998c6118e9 0x3fe36a8797092e)))) (q (q (q (w 0x318c35c810f0061 0x48624b8bf0823f 0x193c178827b03e9 0x22f2095c2c30262) (w 0x170446180bb01a2 0x11b2068c3031262 0x72c45e4131881a 0x346068889b0176)) (q (w 0x200455180bf118d 0x38c46340d181a2 0x12cc06888c50c2e 0x38e19684fa81a3) (w 0x546545817711e1 0x5b60f981b10e1d 0x226a0cac1a50df9 0x65405b88c30e12))) (q (q (w 0x2de05d88bd0cf6 0x6561af86211569 0x2da0d5c67b01bd 0x3c425440b783b2) (w 0xf92078c5bb0726 0x251c0188a2901ba 0x20ac24b8b791912 0x6ba0e5c0bb0ac2)) (q (w 0x1b3c48a8a570bba 0x6be349855b147e 0x7162f981c50ad1 0x6400f80230061) (w 0x8e28784ff0033 0x18bc30181f90c99 0x11e02381da83af 0x181432641dd93ae))))))) (q (q (q (q (q (q (w 0x1c2c00c41df88fe 0x30720f0ca59053e 0x23c432e84930d92 0x23c04c803083d3) (w 0x26606888aa811f 0x357a068c4d309a9 0x19642498bc517ea 0x9ac0a883590caa)) (q (w 0x18d461141eb8752 0x195432c8d6b178a 0x108a0a8c15103d6 0x1efa0f5c0e301f6) (w 0x391423441f58132 0x84e363800883f3 0x22e04580970b25 0x370204bc1f10065))) (q (q (w 0x9210bc2290222 0x252c36940258212 0x118438241098d9a 0x16ac4bb80fa8437) (w 0x1cec1c68438843f 0x25dc3b981bd0222 0x370419685f51b56 0x13bc3498229056a)) (q (w 0x4bc3d6411189d6 0x37e34080de837b 0x2062110c1a51579 0x76455f42258a86) (w 0xe84115c1a70453 0x158406e4225844a 0x6c42bc40dd8032 0x251c0828c908363)))) (q (q (q (w 0x8c627484f1048e 0x1f0a114c1a50451 0x2e5211cc7e5020a 0x41431542478176) (w 0x32346484249928e 0x30da124c4e90492 0x2ef2126c0bb03fe 0x15da118c2310492)) (q (w 0x2f6c3348c7b008e 0x9261f98c20808f 0x3fe39880ff023d 0x1b542da85fb008d) (w 0x9240f088ba808f 0x1b5473a822f008e 0x96445e4047802e 0x1b540238220823f))) (q (q (w 0x1d2a023c0bb023e 0x7fc12885070892 0x40a110c0bb157a 0x331c0e5422f8dae) (w 0x125c61886790042 0x72c11782208397 0x5c265894709ce 0x64c45d41cb9972)) (q (w 0x230c21480ce8443 0x30c411581930442 0x72c05d811f092e 0x11e11884e9008e) (w 0x25bc081831315ad 0x8a419a894701ce 0x29fc09141039972 0x2ec265851d0786))))) (q (q (q (q (w 0x7f4081801703fa 0x13a40238cb90207 0x120400c40478462 0x2343d6412388ee) (w 0xe3c06e408d8f92 0x4540908c5b198e 0x251c61883510792 0x19e405d84971842)) (q (w 0x18bc10681de81bb 0x18e40eb869f047e 0x180423f82e917aa 0x1b5c05d84750032) (w 0x37208ac0170aaa 0x72090c04709d2 0x155461080211242 0x4540e5c6d719de))) (q (q (w 0x75e36d8d88822b 0xe144908b81119d 0x132c610853d0a76 0x32c05141df802e) (w 0xc0c24b8c310042 0x77c6a78357025e 0x248446440a383ae 0x3084617853d0a76)) (q (w 0x75c05188d90996 0x3cc05d811503fa 0x23c5fb40a3802e 0x251c61880f90062) (w 0x28c065c1a3092e 0x8c427480470242 0x28e36c81e0808f 0x125c51783731019)))) (q (q (q (w 0x3ce46d88eb1afa 0x19a08ac04703cd 0x1b6437d855308fe 0x13a465c811480cf) (w 0x486510869c822b 0x125c25384cf01e5 0x4540fd406780ce 0x6343e04047808e)) (q (w 0x45619e85ec81e7 0x63629d853d0a01 0x75e76381a70325 0xf920efc0170995) (w 0x5c4a7420d802e 0x8a600b8e168443 0x159a117c0171c75 0x5c10e4231802e))) (q (q (w 0x4f600b813c843b 0xd2a11fc0170ec5 0x5c0704249802e 0xee00b803a81c3) (w 0x66a127c0171289 0x5c054419b802e 0xcd4023890e802f 0x94e07c808e8153)) (q (w 0x19e0f3850b00cd 0x11c033890f11dd 0x19e03687ed0666 0x95613c849f01c1) (w 0x79c033804900d9 0x78c057820e8093 0x1b60d3868680cf 0x5c08782250951)))))) (q (q (q (q (q (w 0x125c0248c630a2e 0xc5c0de8c5a802f 0x19e424b801701ba 0x1f0c3e4852b0092) (w 0x5e02480bb033a 0x1b843e6806d01e5 0x6743e187c9002e 0x150c02486790176)) (q (w 0x19e44db8a2c802f 0x39c5bb84ac815f 0x20c05781170282 0x2be2ce849708c2) (w 0x1f2405d821b0f85 0x2df40248017015e 0x2be0ec8180802f 0x1f8433a80ed018d))) (q (q (w 0x24ec61880770d66 0x76406784290266 0x15840c988bb117a 0x125c33c80bb0456) (w 0x33e33c81d6818f 0x33c3df80c71185 0x7f2063c0170092 0x5c06380cf870e)) (q (w 0x872063c049008e 0x2aac6be850b031a 0x6206ec4971416 0x3ce29e818d0a12) (w 0x5c06e80a903f9 0x20f445d40a98092 0x33a06ec0831186 0x2a40ff80dd1d8e)))) (q (q (q (w 0x31c00b8679008e 0x7f2054c0490176 0x143428587ab060e 0x31e3df80f303be) (w 0x31c3e081930465 0x2a43e487bf016a 0x5e0248017008e 0x5e00b84e10f75)) (q (w 0x288440c812115d1 0x28b462d8a39062e 0x4bc04b8207199a 0x25405d84971916) (w 0x12433c80170346 0x12400b81a30b22 0x35409e814e812b 0x1a2c065854b18ea))) (q (q (w 0x4a404781a30cf2 0x25600b8049012a 0x4844b2856f0d89 0x322c28383170cda) (w 0x316c0ff86e11472 0x30dc6c48033145a 0x125c0978303040e 0x72a019c0bb0cf2)) (q (w 0xe1c1ce40978a16 0x3cc6664097812e 0x25404b80328153 0x5e0238049002e) (w 0x43410684450509 0xe4c663898d062e 0x122019c4971602 0x1b8204ac01701be))))) (q (q (q (q (w 0x19e473985bb0066 0x1dc3e740338a86 0x202424b8b79101e 0x1eb40c583871006) (w 0x11c5db80330316 0xce0248017012a 0x5c01980211415 0x1dc01087be80ef)) (q (w 0x812019c033002e 0x12400b80330606 0x12407f87e0802f 0x5c0c780a3002e) (w 0x6740248047019e 0x12428681028067 0x256019898a80ef 0x28c03b82e30f99))) (q (q (w 0x5c01980950f7e 0x62c4074033808e 0x206468e8d94808f 0x81c6668c5b0026) (w 0x4bc33c80bb092e 0x1b6c0f040779346 0x170461b407780ee 0x5c0198077012b)) (q (w 0x1c445940178092 0x56445b4033876e 0x157c0d84049802e 0x243c37386ac80e3) (w 0x56447740778d26 0x9607c8024812f 0x2d60f381f1013d 0x3e424d8aab0539)))) (q (q (q (w 0x5c45b80b5011e 0x79c01788c5101a 0x31e093808e816b 0x236a065c3a302d9) (w 0xd41b085351afe 0xbc4068017116e 0x1244774035914e 0x114404b4035806a)) (q (w 0x3842554049916e 0x101400a819b0b36 0x25e082823502ba 0x1ae408289030135) (w 0x79c01a88ef09ea 0x20341b08212806b 0x2d447581fb006a 0x5c01788c50092))) (q (q (w 0xd60ec803e805f 0x11ea01fca4303e9 0x12634386610cca 0x26e3e6803d11a5) (w 0x2d63e1803d1191 0xfe00b8bbd007d 0x2ba067c7010f79 0x7645eb40af8cf6)) (q (w 0x37658a88c881ab 0x37e1288cef0d41 0x354285868703fe 0x2ec0fe86d7166a) (w 0x3ce017867b0a86 0x1f0c05d80cd01b9 0x376199802f0176 0xea40578b050581)))))))) (q (q (q (q (q (q (q (w 0x5c067802f01ba 0x614066889c81bb 0xccc01780dd0f76 0x2ec5518804819b) (w 0x13cc6858a7e81bb 0xd7c19089e1022a 0x2bb41998d4f06b6 0x5c067800701ba)) (q (w 0x3cc0668299005e 0xba066c18f007e 0x3343e485730732 0xfc00b818f019e) (w 0x10040558558819b 0x1b5c739850b01e7 0x3e601f802f0cf6 0xfc017854303fa))) (q (q (w 0x6ac06640ff819a 0x63c3de4103805e 0x2d2086c0170e02 0x2d661780bb031e) (w 0x2a8c40180c10119 0x43405a8c2f031e 0x40c07f802f019a 0x3062b988b4816b)) (q (w 0x2d600b80ff016a 0x7f2024c1a90091 0x1562066c54301aa 0x3b1c0ff82510246) (w 0x1b5c0cc867b0f12 0x1eac07c80bb0a16 0x150c0fe80cd166a 0xfe05a803f005e)))) (q (q (q (w 0x33622081bb00ed 0x1fac6a783610f9d 0x2d401f80bb0fca 0x2e5445e403f805e) (w 0xd405b40b58176 0x7b40214035816a 0x59a021c1a7045e 0xd600b802f006a)) (q (w 0x5c0b384250169 0xbc01a81fd1152 0xbc00b81670796 0x6ac01740b5806a) (w 0x11a05ac0b5016f 0x5c05a81f5006a 0x2d661a80f0806b 0x35605d8e531179))) (q (q (w 0x226c05a834f1175 0x59c43e829901aa 0x145c00b80bb117a 0x674506802f03fa) (w 0xbc00b8167007e 0x91c0174035806a 0x3c600b81f501ab 0x1eb408280bd1915)) (q (w 0xfc0c587fd09ea 0xd400b802f03ea 0xbc0b380f10296 0x3c600b803503ea) (w 0x3e606d819f0f51 0x4142558c350179 0x1f3407c802e81ff 0xfc01a81f501e2))))) (q (q (q (q (w 0x3c60898035802e 0x4140d1808f029d 0x2f437781fe811f 0x41405d8c3701fe) (w 0x1ae4645808f017b 0x23b428b80f10f92 0xd6017803f006a 0x12342ba808b0085)) (q (w 0x33bc2ac85190cce 0x7bc33086651226 0x12400e822900da 0x139c35c86d70a22) (w 0x144406f401d8476 0x3cc0ff40438dae 0x144433d8ec70086 0x7409b86d70176))) (q (q (w 0xbc01f8035073a 0x10c4ad87c08093 0x39c082867b1d8e 0x1b5c288823b003a) (w 0xbc01a8049073a 0x24c018401d807e 0x17ac4d24035813a 0x33c29281f48087)) (q (w 0x212024cef9002e 0xf7439e802d0dfe 0xc4025899f028a 0xc2423087c1047a) (w 0xb6184819f011e 0x2c441c28acb0951 0x13a4277802d0ab6 0x10d412385df0752)))) (q (q (q (w 0x33c01f802f0176 0x5c77c81f5003a 0xb601781ab0092 0xea423080430591) (w 0x36c3d04043985e 0x12605d87c3033e 0x13a4036c0bd0955 0x41400380430bbe)) (q (w 0x33c0fb80491316 0x7d4016802f003a 0x10e01f8ef9002e 0x10c0cf80db0f31) (w 0x3be400b81f51316 0x200a021c03f005e 0xe40614049807a 0x1aec28a80d909ce))) (q (q (w 0x1a943e08393016a 0x61c4014039985e 0xe401e80db0f3e 0xbc0168043185e) (w 0x2edc77c801d007e 0xb600b8ef903ea 0x29341af835b0099 0xe62378b051a9e)) (q (w 0x22c445780af115a 0x10e01780bb002e 0x216299852d00ed 0x32c406680af1195) (w 0xea42a1815d160a 0xfc19a804301ba 0x22e00e802f005a 0x228405780391139)))))) (q (q (q (q (q (w 0x7402180dd0116 0x5c0ad4039805e 0xbc05d80ea8087 0x154422a8cb28117) (w 0x143430a8a990a3a 0xfc021808b09c2 0x76a021c039005a 0x33bc342857904ae)) (q (w 0x19bc07b823d1242 0x1b2047c50d0956 0x57405d87c30472 0x934022808e80db) (w 0x143408282350076 0xe4021806d011a 0x1434017801d0d4a 0x2dc01cc03f005a))) (q (q (w 0x2d46178ece8077 0xbc01c801d0076 0x10e01f802d0a1a 0xec05a80ff0f81) (w 0xf4c0218335030a 0x1434017801d0072 0x302016c03f005a 0x7600e802d002e)) (q (w 0xb600b8167005d 0x69433d81d90d11 0xee017801d0073 0x7401d86db1df1) (w 0xb6422e403b805e 0xbc00e88010a16 0x223201fc19d0306 0x261447840438082)))) (q (q (q (w 0x21426083350272 0xfc0fe8335031e 0x22c0ce83a9005e 0xdd43064045805a) (w 0x1dc2036c03b005a 0x22fc15f88cb0db6 0xea40ce806d008a 0xb4017867b003a)) (q (w 0x31dc44d402d8116 0x2822022c01b0b6a 0x11444e88bb0db6 0x11426c803a808b) (w 0x7f400e867b005a 0xb6017819d007e 0x6940168c371315 0x33a01dc02f003a))) (q (q (w 0xfe00b802d19e2 0xb406786230f59 0x72022c0d5002e 0x366a036c02f017e) (w 0x65c08b87cf0606 0x354022818b007e 0x2b43e6403f805e 0xbc00e802d0f76)) (q (w 0x1b601f806d008b 0x11403680951151 0x11601f801d005e 0x2272036c02d1315) (w 0x15c461b85b50b82 0xbc022833500da 0xee01d803f003a 0x7d400e86db0071))))) (q (q (q (q (w 0xe60178017005a 0x1f0201fc6db15bd 0x324193802d0166 0x7436d850b007e) (w 0x7f46c4802f07a6 0x7d4017801d0db6 0x1f0201fc017005a 0x19ec34385b50ae2)) (q (w 0xb400e86db066a 0x1b6c01f8d89005e 0x7d401c802f003a 0xe600b802d0076) (w 0xe46c480a70f75 0xb401d81f50db6 0x5e00e802f002e 0x1efa00ec2431d45))) (q (q (w 0x184446e402d9316 0xe603087ee805f 0x1ebc14785e909cd 0x6b40c18805101e) (w 0x74422e403b82b6 0x1b7448787cf09d2 0x1a0c19a818f0306 0x6b40ad86a5002e)) (q (w 0x5cc18a403b8076 0xcb415a8b0906c6 0x1ebc407403f8d26 0xa0c4b0404581ce) (w 0xd7c76f845908be 0x554169406d80fe 0x6346b7407f8e66 0x1ebc3f788d30a1a)))) (q (q (q (w 0x115403f80e701da 0x18546e58241003a 0x16140268586810b 0xb3c1b58900809b) (w 0x36ec026865b0ca6 0x150c036808b8c2a 0x5c2022c085008a 0x4fc37983ad160a)) (q (w 0x1cec04580ef01d2 0x21630a8dbb0e5a 0x92c0d680450ffd 0x7403f40458076) (w 0x1160c18044803b 0x1a4c50081950109 0x11601d80450496 0x1fe1d681e50b15))) (q (q (w 0x20da00ec6150039 0xa646598a9b08be 0x1bd43ba812504e2 0x22340c4872d0e5e) (w 0x1fc0418141003a 0xf4c02d806d0c2a 0x3a44520401d8a86 0x3a437982991b76)) (q (w 0x150c036801d01de 0x185403f83d300b6 0x11401d81ad0306 0xf4c007401d857a) (w 0x7600b801d001f 0x178c37480710ad9 0x195c0da8a5b0d5a 0xee19a82cf05a6))))))) (q (q (q (w 0x125c6be86b90941 0x7600e8eca808b 0x17d420b83ef0ee5 0x105c1f7406d9b82) (w 0x243c1088d8b1b9e 0x2ad2038c3350232 0x179c51f893904d6 0xea40968db503aa)) (q (w 0x1140d0407f81c6 0x1ef43e181ad0f9a 0x242408c4045803a 0x740038045010b) (w 0x17ac065817c808b 0x1041ad89bb0f82 0x4643498b151b16 0x1f243e187c5000e))) (w 0x11427c87cd066a 0x8b803a 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,2150098844208105591415719610859524),(3,548888),(4,52),(5,123709487120414),(7,544997683157868597),(8,25994340227052891329839108),(10,990911778010669189),(11,983093),(12,14631420108),(13,16175112393),(14,1080947478352011289),(15,119860593524871),(16,15101255881),(17,139103322218702),(18,10268876934),(19,16979533911),(20,1139537709519003701),(21,238718269719232517),(22,15033630744),(23,1035945570361876582),(24,9798992004),(25,807167736100484485985459273753),(26,110510717607976),(27,14161658060),(28,963856090486743068),(29,386275075358325159890329477140),(30,15369576601),(31,68723436593183),(32,8389099567),(33,2535563663694277175256883812007942),(34,8855121758604810068021),(35,16912449633),(36,110511187066910),(38,272378848977474111987511558184),(40,39034340671495),(41,2150185503940344128653622616727572),(43,3959857172),(45,13422321705),(48,1139528363938881564),(49,62126568153133),(50,454900949316952085),(51,56628003282952),(52,923341288241266833),(53,982955222269371850474568097823),(54,170159794599751825648347211022227426451477),(55,86321931665417),(56,170158797800456872223588240964069210890248),(57,968358042323173508),(58,860271100101074968),(59,309517049897745085401991184412),(60,2535581007851997329148947311476765),(61,16783045080770114890841001898325196806),(62,113263187828869),(63,309517050155985988886263668756),(66,5608373204440647639064),(67,178283314408939000453610389508),(69,8855121758603937488936),(72,15053020597939398524959),(75,8302025738897310556305),(76,123159664861280),(77,1135017615338274840),(79,12349284488),(81,139104395993303),(82,684615321202122776),(84,1031448024357462169),(85,123709689569481),(88,9076653866060902113415),(89,990847447385677865),(92,4026925103),(98,307042075775538654741461844009),(99,84122774085672),(104,53882311630898),(105,7181492294),(107,68177841971287),(112,63776629951444050058035345),(113,68723436593172),(114,118207835963539),(122,93547249988152546743819540175493942333847352868454444),(123,14698127508),(125,33853944789819433645621292),(126,4612194983466309967938),(128,707149264204210309),(131,138548666359832),(132,60479448195092),(133,152464114680003253823326610698850307424272),(136,2535578528345141277026511919423529),(140,563006032944021557),(143,1139537160098857056),(149,74357424376948685458685993),(150,68726389661775),(152,2271892347914856037619194072154128),(154,14905532228588062679103),(157,391853304252145685),(161,8560320698225723515016),(168,309519165776170314487319404575),(171,986374640124461203),(173,14362001433),(175,8388845589),(177,37783064411067312673112124),(178,83571004596248),(180,623988277988702333652834582581),(181,463922444504342535),(183,16912310325),(184,11953940559863398596612),(186,68727664525357),(200,37783101327077308130410554),(202,8389451823),(205,1013394038932406300),(214,1835160),(215,2535563674878353806357027938058284),(217,98531513046213137300832328),(220,1139548160517578940),(222,118207633670168),(224,13503566162689428013134),(226,563005485335617581),(228,88255274419400942389723140),(230,128108474212392),(231,77380587498711402630520873),(233,508929300297293832),(234,68724644716614),(238,42540427889220429376047691204699529257),(244,144296839291685567187284862469377897078809),(245,309518863433985395795408814100),(248,12416393256),(249,15503515688),(251,8389484597),(252,6815169433920379027678899676250128),(256,1116994422614433833),(260,2213848006566183337993),(261,562979093499682854),(264,562979093499682824),(266,70126147164355527891656745),(267,2535578529251724983796537707946037),(268,277329399876705093782939549700),(271,20771459333908819869865572055300554793),(272,1040453574142902404),(273,302091223272141173928258773036),(275,84122774044758),(278,1769972931565568044),(280,118210721669252),(282,123708212748441),(283,9076883578784258318534),(287,127008023060677),(288,62129320009773),(290,68177841807390),(292,1139548160517324957),(293,16106971203),(295,968384434159108228),(297,84122639867944),(298,4990042279903524408282543578841233),(302,37480722248663321169739820),(307,8187682863),(312,29139474259987),(327,1278104),(350,107),(352,125352714993751),(363,68725852823612),(367,1107983376479207574),(392,68727060684848),(397,8389255239),(402,32040039443471537736613919),(416,1085494519158989007),(430,1783483730783207455),(435,1139543212379906212),(436,56630687965263),(452,16912449561),(464,1026932878649892996),(466,563017027187785773),(474,12027664488512367419398),(475,12027736546106405347334),(483,1013428127551135879),(487,83014805782536),(492,123708548292741),(503,8214613602077204696530230297436181),(505,887265758219247657),(516,175654130839355399),(519,125909182669001),(527,138546787311641),(529,68726724927508),(535,12028209428465325760518),(537,68725987008559),(543,563017030140936269),(547,423386198426509337),(552,16980517089),(553,14647043593583743614985),(555,37936372719621),(562,9335160512714548895894),(565,60480052248614),(566,2271892347914856037619194541916176),(590,1139528366891671624),(610,14499438108649850052614),(614,115462211084421),(620,68726255165481),(636,9334737104521325355032),(649,328791911534084101),(657,68725651234869),(660,68914527665196939723743260),(663,50033617788953),(696,563005482785480745),(711,125908511432725),(717,15100780691),(719,68726724927517),(725,562979093835259945),(740,138003138920510),(743,1010196854899879905402200621122),(744,309516142465402516294041174047),(755,68723033874452),(772,563017029201076269),(774,3800421132488487018521),(779,1139533865389334624),(786,1139536064412590180),(804,1040435979876712487),(860,16979828883),(863,30528181174660752589791238),(864,86321931665544),(867,563012079989465129),(881,14698127513),(883,269902968640626434001976442908),(888,1751958533056086060),(889,1823994134176776196),(890,3318039),(897,6107619350),(902,62569327638966539927036037),(905,2875675),(907,1108009218089869462),(909,32038674249289998237229062),(912,3252519),(917,1783483730447679532),(918,1819512527466643500),(919,1842030525603495980),(921,29140346839060),(922,391835709247488007),(925,3318085),(929,3252551),(930,3318087),(932,14942340130748496445506),(935,3318097),(937,3318111),(942,62129319690278),(958,68725987008574),(960,963850593599782998),(977,563012079385419817),(978,131951059410985),(983,139103322169492),(1000,139103322169365),(1016,123709487816852),(1036,15034212557),(1037,68177841807427),(1040,68726859505751),(1067,68725315878991),(1091,138548934582325),(1094,2150098844208105591415721020260358),(1140,454892702174257172),(1146,8389378110),(1150,463922444504735766),(1155,51682885394454),(1156,10201063448),(1159,8389361724),(1168,125908712800453),(1174,112713432014996),(1180,262470492037476332793191841836),(1192,15089571773478917521414),(1195,5838725145),(1208,14362091606),(1219,53332153090118),(1221,10201341976),(1224,2150190453584585897409895756611588),(1237,454917442998018089),(1244,360328107062009881),(1246,328801260268757017),(1252,563012082606833717),(1263,3726571094801937383449),(1270,1107989974287040563),(1280,563017031214342189),(1283,328789163828887577),(1285,15033171993),(1287,8560226109437798293637),(1292,463918595274170393),(1301,14430027923),(1302,135254360244374),(1312,328789163828871193),(1317,55528894341140),(1333,508946894631018513),(1340,68725315715103),(1343,68727060881502),(1350,1139533865858891804),(1357,62129655570480),(1359,56631627399206),(1361,8389320735),(1365,139103322128532),(1400,463893304023654407),(1412,6308716575),(1419,138546787393561),(1420,14765670421),(1435,56631425687559),(1437,59380540940324),(1442,876638),(1443,770107),(1444,56631627014151),(1468,118211594494087),(1469,262471701406026817888745537580),(1470,13422567496),(1472,463926291520200745),(1498,1067478469435760772),(1502,1278049),(1506,68727664902197),(1553,495452590436966473),(1564,10847149439983603220486),(1574,55529833930793),(1579,1062977070777835684),(1581,1108003719927685270),(1605,139102315061401),(1608,1245281),(1613,125908846977172),(1624,7584145475),(1625,62129789599785),(1626,15033098307),(1634,14765711381),(1638,14899929241),(1646,968378385436033174),(1652,122060220711065),(1667,60478978252825),(1669,262472003526792244406432153644),(1678,123160269398222),(1697,47834259382345),(1702,120959769190533),(1703,68727060881470),(1704,47834258989081),(1705,454892702644117512),(1719,123709957996701),(1724,139103322169540),(1726,139103322169477),(1733,8389492796),(1749,68723436593188),(1751,67077122302031),(1754,56630956449865),(1757,901179),(1760,68726724976693),(1766,563017031214809165),(1767,222108462866476),(1772,29140078370836),(1783,9297848146915528573052),(1785,1085497268072390852),(1789,8388993063),(1797,1819512527668027438),(1801,10847149441632870662150),(1814,7584186415),(1824,990895282651799685),(1837,262474421489161483201370275844),(1843,62129319952415),(1888,262473816140686350512724017158),(1895,15301640217),(1903,8188207151),(1906,127008962584740),(1915,15032631321),(1916,1835033)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2507701 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x35e46be823108c9 0x1f343e0808d8d02 0x23e00e87bd035a 0x1a442f18249051d) (w 0x1341318edf1c5a 0x36ec04782410ab6 0x1f2430a87c50f9a 0x1eb2047c08b003a)) (q (w 0x353c6e68a01064a 0x1c0478a7f0d26 0x743e486150f8a 0x5443d6408f8116) (w 0x22c3e480a5000e 0x22e00e808f002e 0x1f22047c01d0f59 0x7400b8045001e))) (q (q (w 0x5ec035835c801f 0x1d740f1872e808b 0x399c1b0809100c6 0x32cc6dd845f011e) (w 0x1f143e480070c2a 0x3e00e800f0116 0x3be41c4801d8146 0x18c22888b880c7)) (q (w 0x107a031c00f1df2 0x1ae00b8063004e 0x862045cb17118d 0x37ec107408f8a26) (w 0x148a049c69304ce 0x114c1e740958222 0x1cac15982b719ba 0xd6c58c85e7059e)))) (q (q (q (w 0x7cc3fc811906ae 0x60c0208805092e 0xaf419a890f09d2 0x3b0402883da813b) (w 0x3ec15b856508a6 0x179c16782d30e56 0x1a4c5e284170082 0x1ffa053c335121e)) (q (w 0x2760358183013a 0xd6c07d836d1aa5 0x2f1408c890f082e 0x20c1088093066a) (w 0x18c41e9809d00b6 0x24e0358693001e 0x23e08d8535011d 0x2762ea8821117d))) (q (q (w 0x23e6a88379011d 0x2b66e086e70a45 0x2be318808f1ded 0x19743818d4300ed) (w 0xfbc6e783a50272 0x4640c7835b014e 0xcd4487841703ee 0x150c3fc8693178a)) (q (w 0x24c318808f015e 0x2b2035c06b001e 0xcb458482d70a6e 0x1bcc1d68170811f) (w 0x28c0d640938e76 0x1c8470940a3801e 0x1cac07d8377001a 0x65407185e7014e))))) (q (q (q (q (w 0xcd44878d8b082e 0x60c66287fe814f 0x29c19a890f09d2 0x18c403582bd00c6) (w 0x4e447e4063801e 0x1fc12240a78a4a 0x5c1d480d31432 0xf742998130815b)) (q (w 0x4e409f88fd07b6 0x36d405680a70332 0x29e1d480d30c62 0x38c13685e70e35) (w 0x206c09d8c230b12 0x34c053800d06f6 0x1ac00780630752 0x1ccc5204063802e))) (q (q (w 0x1a6429c40a7836e 0x281c2c181090d9e 0x382c1b5836f0ea6 0xeb41d3888d0306) (w 0xf4c02d82bd014e 0x2b60ce808300ce 0x2234167865b166d 0x1cec22b8170815f)) (q (w 0x2b44de8e0b06de 0xaf403380af00a6 0x16c0418141014e 0x14e031806b07a6) (w 0x264439689df0125 0x3bc04183d300b6 0x1c4c0a9409381d2 0xc5430f84d70a72)))) (q (q (q (w 0x1a6c6dd8183033a 0xca415a8b4706b6 0x6dc1488a40814f 0x19c15e80a70126) (w 0x14c07480ed0106 0x11b2029c06300d6 0x18c46da85250332 0x16c306840d03d2)) (q (w 0x34c4dc836907a6 0x1ac03180530752 0x1efc4c58053801e 0x337200ec01d00b7) (w 0xb3c1b082b3037a 0x1c19a811900ea 0x28c3e64063802e 0x1f0c0f9806300d7))) (q (q (w 0x18e02987bd00a6 0x14c3de87af0059 0x1f32016c06301ce 0x14c003802d010a) (w 0x1a4c68580f4805b 0x14c27c810680c7 0x14c035402d805a 0x2dea035c0530f7a)) (q (w 0x1a4c6d784eb0a8e 0x5fc04785d080eb 0x1f1400387ad06c2 0x2f1419a890f082e) (w 0x2f1420b80750d26 0x1a4c19a8075921e 0x1f14003806b032a 0x712041c053005a)))))) (q (q (q (q (q (w 0x743de40858ab6 0x24240ba401d80a6 0x20c00e87cd0d26 0x18244c3401d80a6) (w 0x57c03b40838d26 0xcd40968db500fe 0xb400e80a51922 0x14c3e28007002e)) (q (w 0x37cc01181dc803b 0x157c2d083670bf6 0x1eba011c6d90682 0x8c3e0850b039e) (w 0x74029800f0db2 0x8e02987cd00b6 0x105c0de89ed043d 0x1041ab836106b6))) (q (q (w 0xcd40b18bc5121e 0x3c31886830402 0x19f400e87c5000e 0x5c3e180230d26) (w 0x65403a402380a6 0x8c3e28007066a 0x14c3de806b0d26 0xcc448483708047)) (q (w 0x7401180530522 0xd6c20b80628047 0x58c6c5890f0082 0x82c1598648805b) (w 0x58c01683a506ae 0x1f0c19a82010d26 0x1c00786310d06 0x8c02980a50f8a)))) (q (q (q (w 0x1cb2016c017003a 0x24e202dc433012a 0x42c10b808100ce 0x36ac0d7406383aa) (w 0x1d2402d8063037e 0xea46da812d03aa 0x20c040810a80b7 0x75402d80850422)) (q (w 0x16e1d48db5025a 0x7401180a5005a 0x18c402980070f8a 0x18f2007c017001e) (w 0x1f9200ec25d03f2 0x2a011c8dd023e 0x8a005c183001e 0x56a011c18f033a))) (q (q (w 0x22e2014c02f0052 0x2c44d402d883e 0x2e0078b7d001e 0x63c11f8a8d0951) (w 0x2c24b8021033a 0x84045400b8046 0x2e007800b1152 0x2c01680170052)) (q (w 0x8e06b88b08017 0x18840f1835f08d5 0x30e430f83b48053 0xac32d802f809a) (w 0xc0008183024a 0x1c7c39687450dea 0x615e8057045a 0x14459b84090b11))))) (q (q (q (q (w 0x196c15b86f30007 0x1bc438c80010392 0x602b82bd0e5a 0xc00880870281) (w 0xb4c32d82b70386 0xcc40c18199059e 0x1d1401740018002 0xe116871f0e5a)) (q (w 0x22ea000c4b30001 0x39c3d7889b0b1e 0x13c54f40018002 0xc5a480510282) (w 0x12cc15e80571496 0x1f4440040118ab6 0x67400080110306 0x1d92000c00f0016))) (q (q (w 0x10dc0d985390e86 0x60c32986990b0a 0x18841af86cf0da6 0xe52580028023) (w 0x67425980110001 0x50a000c00b001e 0x15c001402f839a 0x10bc70940038ab6)) (q (w 0x24b438f8741006e 0xc07384c51556 0xc4025802f115a 0x142c35c83d9006a) (w 0x8c44c818f0fbe 0x5c01380170c2e 0xc01380108007 0x2c0ce8001002e)))) (q (q (q (w 0x114445a4001801e 0x8443c4003804e 0x5c40d887510fa 0x133409580308023) (w 0x125c3408b790fc2 0x8e2c0889b031e 0x35e2017c08d1139 0x8c010802f07e6)) (q (w 0x18ec208801c8047 0xc14c86151536 0x1cb43a781990c2e 0xa415e8dd900ae) (w 0x326a001c0170046 0x1444312800301ce 0x127430b818f00c2 0x1ea001c0170046))) (q (q (w 0x2cec20a86bf018a 0x6fc5c08af104e2 0x80401480110006 0x67400886830002) (w 0x600780170016 0x840164003808e 0xc00788c71152 0x73462b40018002)) (q (w 0x2e27785ce8007 0x1ffa008c9070055 0x4741db401d8042 0x14b424987030976) (w 0x2722011c4f707ea 0x326c2588803070a 0x3b3a014c7cf0a1a 0x178c2f281b50006))))))) (q (q (q (q (q (q (w 0xa4073842305a6 0xe0c187fd066a 0xc0ae80ed0075 0x3f2001c1831002) (w 0xa631881f70496 0xfbc09a40038006 0x7dc3fc88030232 0x362c20b8aa30d26)) (q (w 0x13a464d8335121e 0xae0738335121e 0x8a016caa30ffa 0x179c39787470ec2) (w 0x1040fb802d00ae 0xcd44878d8b082e 0x3c000819d031e 0x156c03280d08047))) (q (q (w 0xcd43fc880300ee 0x326c258838503ee 0x2a8c016c0e709d2 0x3b419a890f025a) (w 0x1dc09c8702805f 0x7dc076802f10ea 0x12017c335025a 0x161fb852d02d6)) (q (w 0x24e472d800d1871 0xadc0e3871f000a 0xb4c11680fb0cb6 0x7dc02b85e7059e) (w 0x362c20b812d032a 0xc0178335121e 0x3c000819d0046 0x60c00e87fc8007)))) (q (q (q (w 0x282c0018005801e 0x1477c4003833a 0x3619a8042800b 0xb200ec5e703d5) (w 0x105c00e802b025a 0x243c5e28041031e 0x150c34984d9066a 0x280439a800c8047)) (q (w 0xa4015402d8d26 0x8e011802d0a86 0x157c2d28a0f0429 0x2ac65888851dca) (w 0x6c1c9840f111e 0x8c00dcc4d1102 0xb2c6c54023900e 0x1cd40e081910066))) (q (q (w 0x1d14379877f0766 0x16ac396872f0636 0xd8c1b28b45088e 0x341c0088907092a) (w 0x354453c85350a5e 0x1a4c00d80230236 0x1cd42f3800c8023 0x1c0c42b8076801b)) (q (w 0x6e10f81390cba 0x8e014813f00e1 0x10403684170035 0x1a4c19a890f178a) (w 0x443fe401b81da 0x3c0008003000a 0x32008c00512ae 0x27400d400d813a))))) (q (q (q (q (w 0x8a006c00d033a 0x2740168cb5013a 0x440ce8cb5001a 0x60018001000a) (w 0x3c00080210f75 0xc0c587be8007 0x43de87ad0002 0x5c00081648007)) (q (w 0x1c5c05440018006 0x160bf87fe8007 0x40a482530299 0x7c4000809f018e) (w 0x5d4397400d8002 0x1c1b08091007e 0x23d43498001026e 0xcd4357841706c2))) (q (q (w 0x1f82007c693178a 0x394127401182fe 0x14fc68e84e31a9a 0x28b45bc8025199a) (w 0x4097849718b6 0x1b8c5de401b8d02 0x125c62d80010a7e 0x46668681025e)) (q (w 0x55c1e280188047 0x88403988191456 0x1a040a382550112 0x414000812f0202) (w 0x200400881870f3a 0x46011801b0002 0x66006828b0171 0x409b8007111a)))) (q (q (q (w 0x16200dc00d1bb2 0x5e40bb8ce90746 0xdc436882030a3a 0x1fc4008402386c2) (w 0xb4c01180008053 0xb3c32b82bd0036 0x414014401b801a 0x3c3f740238002)) (q (w 0x3e443801902fe 0x2cc401812f0005 0x3c407890f09d2 0x400888870d02) (w 0xe00682bd0046 0x35e40548bb50371 0x1c5c00983c7003e 0x94000812f0d02))) (q (q (w 0x1ebc09785c90042 0x6a009c00106c2 0x4c19383710412 0x341b087af01ce) (w 0x200a009c0110006 0x1ebc07388e9011a 0x3400180130f9e 0x1ffa001c0230022)) (q (w 0x460018017048a 0x215c02a89510015 0x197415b8907130e 0xd6c2758191043e) (w 0x14944878d8b087e 0x10cc349877d1042 0x409b80070316 0x42005c335001a)))))) (q (q (q (q (q (w 0xc00080990316 0x660c380108027 0x5411380e10f36 0x8d42cd8c8b01ee) (w 0x22e42858001020a 0x4200ac0130006 0x543ef801182fe 0x1c3403e40158006)) (q (w 0xc4b8401b872a 0x7e00080030132 0x1b040b4805d05bd 0x1994339878101c2) (w 0xe7c255859b044e 0x143411a81050006 0x136400640218002 0x8c01088ac8047))) (q (q (w 0x7c3ef80150d4a 0x1600180050006 0x51c093801b1bdd 0x1ea200ac1050142) (w 0x5c00280270032 0x6e07b89208033 0xcc432986590445 0x234c05989ab1702)) (q (w 0x35bc454851d0036 0x642448015012e 0x4c11a850d070a 0x14013800d11da) (w 0x5c0018039020a 0x1bc0e940198002 0x26c1ec81bf0336 0x9c0068001026e)))) (q (q (q (w 0x5c0018039000a 0x7c53588a8803f 0xe140028027001a 0xc01c8001046a) (w 0x143404b401f802e 0x1a472083a08043 0x6c46980b3064e 0x7c3d480150042)) (q (w 0x6400982350a1a 0xc0008039020a 0x5c0028027001a 0xc04c800b0027) (w 0x5c002802702de 0x8dc3d040038002 0xa5c3d2879900b6 0x17417b835706e2))) (q (q (w 0x199433986c100be 0x12ac0cd80310042 0x166c07b839f1242 0x1c08282350a1a) (w 0x9c006816f026e 0x4c19a8017000a 0x2e000803d0006 0x5bc005800f0f9d)) (q (w 0xb0400b8005004e 0x4c006800509b2 0x19cc05886c08017 0x12ac0cd80310cca) (w 0x8d4082839f0b36 0x2272007c50d0002 0x13640c3804914d6 0x3c0008235070a))))) (q (q (q (w 0x4c00586c706ae 0x1b0200ac003001a 0x41ec80a10336 0x1c0a880448033) (w 0x1b1c3d18001026e 0x200c00dc005001a 0x543cf8019113a 0x1364013816f001e)) (q (w 0x2c36383570006 0x340098017000a 0x1f7400d87ce8007 0x2c0018529007a) (w 0x34000816f0026 0xe00b8005004e 0x58400e40058022 0xcfc487804109e6))) (q (q (w 0xc002833f0ae2 0xd6c03c400b801a 0x167c48780410622 0xcfc0008137000e) (w 0x2c00682990d8e 0x48003000a 0x0 0x0)) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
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
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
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
  intro h16 h28 h32 h44 h52 h58 h59 h63 h64 h79 h91 h96 h106 h108 h122 h127 h188
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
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
  have u131 := (R Z3340 u205 205)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2507701 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3972 u79 79),(R u1 Z3 1),(R u1 Z3 1)⟩,Z989,(R u101 Z1891 101),Z2793⟩,⟨⟨Z160,Z4087,Z160,Z160⟩,(R u85 Z1169 85),Z2052,(R u121 (R u91 Z3041 91) 121)⟩,⟨Z496,(R u91 Z1429 91),Z2359,Z3385⟩,⟨(R u16 Z781 16),(R u101 (R u65 Z1703 65) 101),Z2594,Z3854⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3993,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1039,(R u101 Z1936 101),(R u63 Z2824 63)⟩,⟨⟨Z185,Z4108,Z185,Z185⟩,Z1214,(R u121 Z2109 121),(R u121 Z3150 121)⟩,⟨Z530,(R u85 Z1490 85),(R u63 Z2385 63),Z3501⟩,⟨(R u16 Z799 16),Z1761,Z2674,Z3911⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4012,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1077 21),(R Z1983 u167 167),Z2895⟩,⟨⟨Z372,Z4136,Z372,Z372⟩,(R u121 (R u91 Z1274 91) 121),(R (R (R Z2195 u44 44) u59 59) u171 171),(R Z3206 u122 122)⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),Z1520,(R (R Z2434 u79 79) u127 127),Z3644⟩,⟨Z899,Z1800,Z2690,Z3932⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4037,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u85 Z1112 85),Z2028,(R u121 Z2935 121)⟩,⟨⟨(R u65 Z446 65),Z4155,(R u65 Z446 65),(R u65 Z446 65)⟩,(R Z1339 u122 122),(R u101 Z2316 101),(R (R Z3314 u96 96) u127 127)⟩,⟨(R u16 Z684 16),(R u63 (R u32 Z1563 32) 63),Z2537,Z3749⟩,⟨Z936,Z1850,(R u101 (R u85 Z2746 85) 101),Z3952⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z3976 u79 79),(R u1 Z9 1),(R u1 Z9 1)⟩,Z1001,(R u101 (R Z1904 u69 69) 101),Z2797⟩,⟨⟨Z172,Z4092,Z172,Z172⟩,Z1182,Z2057,(R Z3100 u122 122)⟩,⟨(R u106 Z500 106),Z1436,(R u106 Z2366 106),Z3424⟩,⟨(R u16 Z786 16),Z1728,(R (R (R Z2618 u52 52) u59 59) u179 179),Z3896⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3999,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u21 Z1046 21),(R u101 Z1940 101),Z2842⟩,⟨⟨Z189,Z4112,Z189,Z189⟩,Z1221,(R (R (R u106 Z2164 106) u108 108) u122 122),Z3178⟩,⟨Z542,(R u32 Z1501 32),(R u63 Z2390 63),Z3519⟩,⟨(R u21 (R u1 Z847 1) 21),Z1773,Z2678,Z3916⟩⟩,⟨⟨⟨Z87,Z4021,Z87,Z87⟩,(R u21 Z1083 21),(R u101 Z1995 101),Z2907⟩,⟨⟨(R Z403 u80 80),Z4141,(R Z403 u80 80),(R Z403 u80 80)⟩,Z1296,(R Z2219 u108 108),(R u63 Z3227 63)⟩,⟨(R (R Z614 u80 80) u108 108),Z1543,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3661⟩,⟨Z906,Z1810,Z2695,Z3936⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4042,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 Z1133 21),Z2033,(R u121 Z2939 121)⟩,⟨⟨Z462,Z4159,Z462,Z462⟩,(R u91 Z1375 91),Z2329,Z3318⟩,⟨(R Z719 u80 80),(R u32 Z1608 32),(R (R (R Z2563 u52 52) u58 58) u178 178),Z3756⟩,⟨(R Z960 u27 27),(R Z1866 u108 108),Z2766,Z3956⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3981,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R (R (R Z1015 u28 28) u52 52) u148 148),(R u37 Z1908 37),Z2804⟩,⟨⟨Z176,Z4096,Z176,Z176⟩,(R u32 Z1193 32),Z2064,Z3105⟩,⟨(R u106 Z504 106),(R u21 Z1452 21),Z2371,Z3441⟩,⟨(R u16 Z790 16),Z1750,Z2636,Z3900⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4003,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1061 85),(R u37 Z1959 37),Z2859⟩,⟨⟨Z288,Z4127,Z288,Z288⟩,(R Z1230 u96 96),(R (R (R u106 Z2169 106) u108 108) u122 122),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R u91 Z554 91),(R u32 Z1511 32),(R u63 Z2398 63),Z3550⟩,⟨(R u85 (R u65 Z873 65) 85),Z1783,Z2682,Z3921⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4026,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1104 85),(R u101 Z1999 101),Z2911⟩,⟨⟨(R u1 Z408 1),Z4145,(R u1 Z408 1),(R u1 Z408 1)⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),(R u37 Z2278 37),(R (R (R u63 (R Z3234 u59 59) 63) u64 64) u191 191)⟩,⟨(R Z639 u5 5),(R Z1547 u96 96),(R (R Z2483 u80 80) u108 108),Z3668⟩,⟨Z924,Z1817,Z2699,Z3941⟩⟩,⟨⟨⟨Z149,Z4047,Z149,Z149⟩,(R Z1154 u151 151),Z2043,(R u121 Z2943 121)⟩,⟨Z476,(R u91 Z1390 91),Z2345,Z3323⟩,⟨(R Z723 u80 80),(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),Z2580,Z3814⟩,⟨Z969,(R Z1870 u108 108),Z2770,(R Z3961 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3989,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1033,(R u101 Z1932 101),Z2813⟩,⟨⟨Z181,Z4104,Z181,Z181⟩,(R u32 Z1200 32),(R u121 (R u106 Z2096 106) 121),(R u63 (R u57 Z3117 57) 63)⟩,⟨Z516,(R u85 Z1481 85),Z2375,Z3488⟩,⟨(R u32 (R u16 Z794 16) 32),(R u106 Z1755 106),Z2643,Z3906⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4007,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1068 85),(R u37 Z1970 37),(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨⟨Z333,Z4131,Z333,Z333⟩,(R Z1256 u27 27),Z2188,Z3198⟩,⟨(R u16 Z566 16),(R u32 Z1516 32),Z2404,Z3635⟩,⟨Z895,Z1796,Z2686,Z3927⟩⟩,⟨⟨⟨(R Z113 u131 131),Z4030,(R Z113 u131 131),(R Z113 u131 131)⟩,(R u85 Z1108 85),Z2017,(R u57 Z2926 57)⟩,⟨⟨(R u65 Z434 65),Z4150,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1328,(R Z2299 u173 173),Z3304⟩,⟨(R (R Z668 u69 69) u79 79),(R u32 Z1556 32),(R (R Z2487 u80 80) u108 108),Z3694⟩,⟨Z929,(R (R (R Z1839 u44 44) u52 52) u164 164),(R u37 (R u21 Z2720 21) 37),Z3947⟩⟩,⟨⟨⟨Z156,Z4083,Z156,Z156⟩,(R u85 Z1159 85),Z2047,(R u121 Z3028 121)⟩,⟨(R u106 Z489 106),(R u91 Z1422 91),(R Z2354 u42 42),Z3328⟩,⟨(R u16 Z733 16),(R u37 (R u1 Z1677 1) 37),(R Z2589 u122 122),Z3821⟩,⟨(R u91 Z980 91),(R u37 Z1885 37),Z2778,(R Z3967 u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3973 u79 79),(R u1 Z5 1),(R u1 Z5 1)⟩,Z990,(R u101 Z1894 101),Z2794⟩,⟨⟨Z161,Z4088,Z161,Z161⟩,(R u85 Z1170 85),Z2054,Z3052⟩,⟨Z497,(R u91 Z1430 91),(R u106 Z2361 106),Z3412⟩,⟨(R u32 (R u16 Z783 16) 32),(R u101 (R u65 Z1704 65) 101),Z2613,Z3866⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3994,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1040,(R u101 Z1937 101),Z2829⟩,⟨⟨Z186,Z4109,Z186,Z186⟩,Z1215,(R u106 Z2150 106),(R Z3155 u127 127)⟩,⟨(R Z533 u27 27),(R u85 Z1493 85),Z2387,Z3505⟩,⟨Z830,Z1765,Z2675,Z3913⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4013,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1078 21),(R u101 Z1985 101),Z2899⟩,⟨⟨(R Z400 u80 80),Z4137,(R Z400 u80 80),(R Z400 u80 80)⟩,(R u121 (R u91 Z1277 91) 121),Z2213,(R Z3207 u122 122)⟩,⟨Z593,Z1532,Z2435,Z3645⟩,⟨Z900,Z1801,Z2691,Z3933⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4038,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1129,Z2029,(R u121 Z2936 121)⟩,⟨⟨(R u65 Z447 65),Z4156,(R u65 Z447 65),(R u65 Z447 65)⟩,(R Z1340 u122 122),(R u101 Z2317 101),(R (R Z3315 u96 96) u127 127)⟩,⟨(R Z696 u142 142),(R u63 Z1569 63),Z2541,Z3752⟩,⟨Z943,Z1851,Z2753,Z3953⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z3977 u79 79),(R u1 Z10 1),(R u1 Z10 1)⟩,(R (R (R Z1011 u28 28) u52 52) u148 148),Z1905,Z2798⟩,⟨⟨Z173,Z4093,Z173,Z173⟩,(R u32 Z1187 32),Z2059,(R (R Z3101 u108 108) u122 122)⟩,⟨(R u106 Z501 106),Z1440,(R u106 Z2367 106),Z3427⟩,⟨(R u32 (R u16 Z787 16) 32),(R Z1734 u42 42),(R (R (R Z2619 u52 52) u59 59) u179 179),(R Z3897 u79 79)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4000,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 Z1052 21),(R u101 Z1941 101),Z2851⟩,⟨⟨Z191,Z4124,Z191,Z191⟩,Z1224,(R (R (R u106 Z2166 106) u108 108) u122 122),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u91 Z546 91),(R u32 Z1504 32),(R u63 Z2392 63),Z3521⟩,⟨(R u21 (R u1 Z849 1) 21),Z1774,Z2679,Z3918⟩⟩,⟨⟨⟨Z88,Z4022,Z88,Z88⟩,(R u21 Z1085 21),(R u101 Z1996 101),Z2908⟩,⟨⟨(R Z404 u80 80),Z4142,(R Z404 u80 80),(R Z404 u80 80)⟩,Z1305,(R Z2220 u108 108),(R u63 Z3231 63)⟩,⟨(R Z615 u108 108),Z1544,Z2464,Z3663⟩,⟨Z920,Z1811,Z2696,Z3937⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4043,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1140 21),Z2034,(R u121 Z2940 121)⟩,⟨⟨Z465,Z4162,Z465,Z465⟩,(R u91 Z1384 91),Z2332,Z3319⟩,⟨(R Z720 u80 80),(R u32 (R u16 Z1609 16) 32),(R (R (R Z2565 u52 52) u58 58) u178 178),Z3769⟩,⟨(R Z962 u27 27),Z1867,Z2767,Z3957⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3982,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1018,(R u37 Z1910 37),Z2806⟩,⟨⟨Z177,Z4098,Z177,Z177⟩,Z1195,(R u57 Z2076 57),(R u63 (R u57 Z3106 57) 63)⟩,⟨(R u106 Z505 106),(R u21 Z1455 21),(R u106 Z2372 106),Z3443⟩,⟨(R u32 (R u16 Z791 16) 32),(R u106 Z1752 106),Z2639,Z3901⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4004,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1062 85),(R u37 Z1960 37),Z2862⟩,⟨⟨(R Z296 u69 69),Z4128,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1235,Z2170,Z3187⟩,⟨(R u91 Z558 91),(R u32 Z1512 32),(R u63 Z2399 63),Z3560⟩,⟨(R u85 (R u65 Z875 65) 85),Z1785,Z2683,Z3922⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4027,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1105 85),(R u101 Z2000 101),(R u57 Z2923 57)⟩,⟨⟨(R u1 Z417 1),Z4146,(R u1 Z417 1),(R u1 Z417 1)⟩,(R (R (R Z1314 u28 28) u58 58) u154 154),(R u37 Z2281 37),(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191)⟩,⟨(R Z640 u5 5),(R Z1548 u96 96),(R (R Z2484 u80 80) u108 108),Z3670⟩,⟨Z925,Z1818,(R u37 (R u21 Z2710 21) 37),Z3942⟩⟩,⟨⟨⟨Z150,Z4048,Z150,Z150⟩,(R u85 Z1156 85),Z2044,(R u121 Z2944 121)⟩,⟨(R Z481 u42 42),(R u91 Z1391 91),Z2349,Z3325⟩,⟨(R u16 Z728 16),Z1659,Z2583,Z3816⟩,⟨(R u91 Z970 91),(R u37 Z1873 37),Z2771,(R Z3962 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3990,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1035,(R u101 Z1933 101),(R u63 Z2814 63)⟩,⟨⟨Z182,Z4105,Z182,Z182⟩,Z1201,(R u121 (R u106 Z2100 106) 121),(R u63 (R u57 Z3118 57) 63)⟩,⟨Z519,(R u85 Z1482 85),Z2379,Z3495⟩,⟨(R u16 Z795 16),(R u106 Z1756 106),Z2644,Z3908⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4008,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1069 85),(R u37 Z1971 37),(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z4133,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,(R u121 (R u91 Z1265 91) 121),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3200⟩,⟨Z567,Z1517,Z2409,Z3639⟩,⟨Z896,Z1797,Z2687,Z3928⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4031,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1109 85),Z2019,(R u57 Z2927 57)⟩,⟨⟨(R u65 Z440 65),Z4151,(R u65 Z440 65),(R u65 Z440 65)⟩,(R Z1336 u122 122),(R u101 Z2304 101),Z3307⟩,⟨(R (R Z670 u69 69) u79 79),(R u63 (R u32 Z1557 32) 63),(R u57 Z2490 57),Z3742⟩,⟨Z930,(R (R (R Z1842 u44 44) u52 52) u164 164),(R u101 (R u85 Z2736 85) 101),Z3948⟩⟩,⟨⟨⟨Z157,Z4084,Z157,Z157⟩,(R u85 Z1166 85),Z2048,(R u121 (R u91 Z3029 91) 121)⟩,⟨Z491,(R u91 Z1423 91),(R Z2355 u42 42),Z3351⟩,⟨(R u16 Z734 16),(R u37 (R u1 Z1678 1) 37),(R Z2591 u122 122),Z3823⟩,⟨Z981,(R u37 (R Z1888 u5 5) 37),Z2790,(R Z3968 u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z3974 u79 79),(R u1 Z6 1),(R u1 Z6 1)⟩,Z992,(R u101 Z1895 101),Z2795⟩,⟨⟨Z162,Z4089,Z162,Z162⟩,(R u85 Z1171 85),Z2055,Z3096⟩,⟨(R u106 Z498 106),Z1434,(R u106 Z2362 106),Z3420⟩,⟨(R u16 Z784 16),Z1712,(R (R (R Z2615 u52 52) u59 59) u179 179),Z3868⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3997,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1041,(R u101 Z1938 101),Z2838⟩,⟨⟨Z187,Z4110,Z187,Z187⟩,Z1218,(R u106 Z2152 106),Z3158⟩,⟨(R Z538 u27 27),Z1496,(R u63 Z2388 63),Z3506⟩,⟨(R u21 (R u1 Z836 1) 21),Z1770,Z2676,Z3914⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4014,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 Z1080 21),(R u101 Z1986 101),Z2900⟩,⟨⟨(R Z401 u80 80),Z4138,(R Z401 u80 80),(R Z401 u80 80)⟩,Z1288,(R Z2217 u108 108),(R Z3209 u122 122)⟩,⟨(R Z612 u80 80),Z1533,Z2437,Z3649⟩,⟨Z901,Z1808,Z2692,Z3934⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4040,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u21 Z1130 21),Z2030,(R u121 Z2937 121)⟩,⟨⟨Z455,Z4157,Z455,Z455⟩,(R u91 Z1369 91),(R u101 Z2320 101),(R Z3316 u96 96)⟩,⟨Z702,(R u63 Z1573 63),Z2560,Z3753⟩,⟨Z946,Z1860,Z2764,Z3954⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z3978 u79 79),(R u1 Z11 1),(R u1 Z11 1)⟩,(R (R (R Z1013 u28 28) u52 52) u148 148),(R u37 Z1906 37),Z2802⟩,⟨⟨Z174,Z4094,Z174,Z174⟩,Z1189,Z2060,(R (R Z3102 u108 108) u122 122)⟩,⟨Z502,(R Z1446 u96 96),(R u106 Z2368 106),Z3428⟩,⟨(R u16 Z788 16),(R Z1737 u42 42),Z2626,Z3898⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4001,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 (R Z1059 u5 5) 21),Z1957,(R Z2856 u127 127)⟩,⟨⟨Z284,Z4125,Z284,Z284⟩,Z1227,(R (R (R u106 Z2167 106) u108 108) u122 122),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨Z547,Z1507,(R u63 Z2394 63),Z3524⟩,⟨(R u85 (R u65 Z862 65) 85),Z1775,Z2680,(R Z3919 u79 79)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4024,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 Z1086 21),(R u101 Z1997 101),Z2909⟩,⟨⟨(R Z405 u80 80),Z4143,(R Z405 u80 80),(R Z405 u80 80)⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),(R Z2221 u108 108),(R (R (R u63 (R Z3232 u59 59) 63) u64 64) u191 191)⟩,⟨(R (R Z616 u80 80) u108 108),Z1545,Z2469,Z3665⟩,⟨Z922,Z1813,Z2697,Z3938⟩⟩,⟨⟨⟨Z139,Z4045,Z139,Z139⟩,(R u21 Z1142 21),Z2035,(R u121 Z2941 121)⟩,⟨⟨Z471,Z4163,Z471,Z471⟩,(R u91 Z1388 91),Z2339,Z3321⟩,⟨(R Z721 u80 80),(R u32 (R u16 Z1614 16) 32),(R (R (R Z2567 u52 52) u58 58) u178 178),Z3773⟩,⟨(R u91 Z967 91),(R Z1868 u108 108),Z2768,Z3958⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3983,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1027,(R u37 Z1911 37),(R u63 Z2811 63)⟩,⟨⟨Z178,Z4099,Z178,Z178⟩,(R u32 Z1197 32),(R u57 Z2080 57),(R u57 Z3111 57)⟩,⟨Z506,(R Z1470 u157 157),(R u106 Z2373 106),Z3447⟩,⟨(R u16 Z792 16),(R u106 Z1753 106),Z2641,Z3904⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4005,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1065 85),(R u37 Z1961 37),Z2863⟩,⟨⟨(R Z298 u69 69),Z4129,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u57 Z1242 57),Z2181,Z3192⟩,⟨(R Z560 u79 79),(R u32 Z1513 32),(R u63 Z2401 63),Z3613⟩,⟨Z883,Z1787,Z2684,Z3923⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4028,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1106 85),Z2011,(R u57 Z2924 57)⟩,⟨⟨(R u1 Z420 1),Z4148,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1325,(R u37 Z2284 37),Z3301⟩,⟨(R Z642 u5 5),(R Z1550 u96 96),(R Z2485 u80 80),Z3689⟩,⟨Z927,Z1825,(R u37 (R u21 Z2716 21) 37),Z3943⟩⟩,⟨⟨⟨Z151,Z4079,Z151,Z151⟩,(R u85 Z1157 85),Z2045,(R (R u121 Z2945 121) u122 122)⟩,⟨(R Z484 u42 42),(R u91 Z1392 91),(R Z2350 u42 42),Z3326⟩,⟨(R u16 Z730 16),(R u37 (R u1 Z1666 1) 37),Z2586,Z3817⟩,⟨(R u91 Z971 91),(R u37 Z1879 37),Z2776,(R Z3963 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3991,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1037,(R u101 Z1934 101),(R u63 Z2815 63)⟩,⟨⟨Z183,Z4106,Z183,Z183⟩,(R u32 Z1202 32),(R u121 Z2102 121),(R u121 Z3137 121)⟩,⟨Z521,(R u85 Z1487 85),Z2382,Z3498⟩,⟨(R u32 (R u16 Z796 16) 32),Z1757,Z2645,Z3909⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4009,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u85 Z1073 85),(R u37 Z1972 37),(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨⟨Z353,Z4134,Z353,Z353⟩,(R u121 Z1268 121),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3204⟩,⟨(R u16 Z570 16),Z1518,Z2413,Z3641⟩,⟨Z897,Z1798,Z2688,Z3930⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4032,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1110 85),Z2022,(R u57 Z2928 57)⟩,⟨⟨(R u65 Z441 65),Z4152,(R u65 Z441 65),(R u65 Z441 65)⟩,(R Z1337 u122 122),(R u101 Z2310 101),(R (R Z3312 u96 96) u127 127)⟩,⟨Z671,(R u32 Z1561 32),Z2511,Z3746⟩,⟨Z932,(R (R (R Z1843 u44 44) u52 52) u164 164),(R u101 (R u85 Z2742 85) 101),Z3949⟩⟩,⟨⟨⟨Z158,Z4085,Z158,Z158⟩,(R u85 Z1167 85),Z2049,(R u121 Z3039 121)⟩,⟨(R u106 Z492 106),(R u91 Z1424 91),(R u106 Z2356 106),Z3357⟩,⟨(R u16 Z778 16),(R u101 (R u65 Z1692 65) 101),(R Z2592 u122 122),Z3824⟩,⟨(R u91 Z982 91),(R u101 Z1889 101),Z2791,(R Z3969 u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z3975 u79 79),(R u1 Z7 1),(R u1 Z7 1)⟩,Z995,(R u101 Z1898 101),Z2796⟩,⟨⟨Z164,Z4090,Z164,Z164⟩,Z1180,Z2056,(R (R Z3099 u108 108) u122 122)⟩,⟨Z499,Z1435,Z2365,Z3422⟩,⟨(R u32 (R u16 Z785 16) 32),Z1724,(R (R (R Z2616 u52 52) u59 59) u179 179),Z3895⟩⟩,⟨⟨⟨Z35,Z3998,Z35,Z35⟩,(R u21 Z1044 21),(R u101 Z1939 101),Z2839⟩,⟨⟨Z188,Z4111,Z188,Z188⟩,Z1220,(R u106 Z2161 106),Z3168⟩,⟨(R u91 Z541 91),Z1500,Z2389,Z3517⟩,⟨(R u21 (R u1 Z842 1) 21),Z1771,Z2677,Z3915⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4020,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1081 21),(R u101 Z1987 101),Z2906⟩,⟨⟨Z402,Z4139,Z402,Z402⟩,Z1293,(R Z2218 u108 108),(R Z3210 u122 122)⟩,⟨(R (R Z613 u80 80) u108 108),Z1536,(R u16 Z2439 16),Z3651⟩,⟨Z903,Z1809,Z2693,Z3935⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4041,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u21 Z1131 21),Z2031,(R u121 Z2938 121)⟩,⟨⟨Z459,Z4158,Z459,Z459⟩,(R u91 Z1373 91),(R u101 Z2322 101),Z3317⟩,⟨Z715,(R (R (R Z1603 u79 79) u96 96) u127 127),(R (R (R Z2562 u52 52) u58 58) u178 178),Z3755⟩,⟨(R Z957 u27 27),(R Z1865 u108 108),Z2765,Z3955⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z3979 u79 79),(R u1 Z15 1),(R u1 Z15 1)⟩,(R (R (R Z1014 u28 28) u52 52) u148 148),(R u37 Z1907 37),Z2803⟩,⟨⟨Z175,Z4095,Z175,Z175⟩,(R u32 Z1191 32),Z2061,(R (R Z3104 u108 108) u122 122)⟩,⟨(R u106 Z503 106),(R u21 Z1449 21),Z2369,Z3430⟩,⟨(R u32 (R u16 Z789 16) 32),(R u106 Z1749 106),Z2630,Z3899⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4002,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1060 85),Z1958,(R Z2858 u127 127)⟩,⟨⟨Z287,Z4126,Z287,Z287⟩,(R Z1229 u96 96),(R (R u106 Z2168 106) u122 122),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R u91 Z548 91),Z1510,Z2395,Z3525⟩,⟨(R u85 (R u65 Z868 65) 85),Z1782,Z2681,Z3920⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4025,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1103 85),(R u101 Z1998 101),Z2910⟩,⟨⟨Z406,Z4144,Z406,Z406⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),Z2222,(R (R (R u63 (R Z3233 u59 59) 63) u64 64) u191 191)⟩,⟨(R (R Z617 u80 80) u108 108),Z1546,(R Z2482 u108 108),Z3666⟩,⟨Z923,Z1814,Z2698,(R Z3940 u79 79)⟩⟩,⟨⟨⟨Z141,Z4046,Z141,Z141⟩,(R u21 Z1144 21),Z2042,(R u121 Z2942 121)⟩,⟨⟨Z473,Z4165,Z473,Z473⟩,(R u91 Z1389 91),Z2343,Z3322⟩,⟨Z722,(R u32 (R u16 Z1620 16) 32),Z2579,Z3810⟩,⟨Z968,(R Z1869 u108 108),Z2769,Z3959⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3984,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1029,(R u37 Z1913 37),Z2812⟩,⟨⟨Z179,Z4100,Z179,Z179⟩,(R u32 Z1199 32),(R u121 (R u106 Z2093 106) 121),(R u57 Z3112 57)⟩,⟨Z512,(R u85 Z1475 85),(R u106 Z2374 106),Z3475⟩,⟨(R u32 (R u16 Z793 16) 32),Z1754,Z2642,Z3905⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4006,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1066 85),(R u37 Z1969 37),(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨⟨(R Z322 u5 5),Z4130,(R Z322 u5 5),(R Z322 u5 5)⟩,(R u57 Z1245 57),Z2185,Z3193⟩,⟨Z565,(R u32 Z1515 32),(R u63 Z2402 63),Z3632⟩,⟨Z894,Z1788,Z2685,Z3926⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4029,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1107 85),Z2016,(R u57 Z2925 57)⟩,⟨⟨(R Z429 u137 137),Z4149,(R Z429 u137 137),(R Z429 u137 137)⟩,Z1326,(R u37 Z2291 37),Z3302⟩,⟨Z651,Z1553,(R (R Z2486 u80 80) u108 108),Z3690⟩,⟨Z928,Z1831,(R u37 (R u21 Z2719 21) 37),Z3944⟩⟩,⟨⟨⟨Z155,Z4080,Z155,Z155⟩,(R u85 Z1158 85),Z2046,(R u121 Z3027 121)⟩,⟨Z488,(R u91 Z1393 91),(R Z2351 u42 42),Z3327⟩,⟨(R u16 Z731 16),(R u37 (R u1 Z1672 1) 37),(R Z2588 u122 122),Z3820⟩,⟨Z972,(R u37 Z1882 37),Z2777,(R Z3964 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3992,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1038,(R u101 Z1935 101),(R u63 Z2823 63)⟩,⟨⟨Z184,Z4107,Z184,Z184⟩,Z1205,(R u121 Z2106 121),(R u121 Z3138 121)⟩,⟨Z525,(R u85 Z1488 85),Z2383,Z3500⟩,⟨(R u32 (R u16 Z797 16) 32),(R u106 Z1758 106),Z2646,Z3910⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4010,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 (R Z1075 u69 69) 85),(R u37 Z1974 37),Z2888⟩,⟨⟨(R u16 Z371 16),Z4135,(R u16 Z371 16),(R u16 Z371 16)⟩,(R u121 Z1271 121),(R (R (R Z2194 u44 44) u59 59) u171 171),(R Z3205 u122 122)⟩,⟨(R u16 Z576 16),Z1519,(R (R Z2432 u79 79) u127 127),Z3642⟩,⟨Z898,Z1799,Z2689,Z3931⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4036,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1111 85),Z2023,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨(R u65 Z443 65),Z4154,(R u65 Z443 65),(R u65 Z443 65)⟩,(R Z1338 u122 122),(R u101 Z2311 101),(R (R Z3313 u96 96) u127 127)⟩,⟨(R u16 Z683 16),(R u63 (R u32 Z1562 32) 63),(R u121 Z2516 121),Z3747⟩,⟨Z934,(R (R (R Z1844 u44 44) u52 52) u164 164),(R u101 (R u85 Z2745 85) 101),Z3951⟩⟩,⟨⟨⟨Z159,Z4086,Z159,Z159⟩,(R u85 Z1168 85),Z2051,(R u121 (R u91 Z3040 91) 121)⟩,⟨(R u106 Z495 106),(R u91 Z1428 91),Z2358,Z3359⟩,⟨(R u32 (R u16 Z780 16) 32),(R u101 (R u65 Z1698 65) 101),(R Z2593 u122 122),Z3825⟩,⟨Z985,(R u101 Z1890 101),Z2792,(R Z3971 u79 79)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
