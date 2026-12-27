import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s2739529 : Store4 := (node (node (node (node (node (lf 57349) (lf 12685025453) (lf 12839492374438441861148) (lf 3211601)) (node (lf 24740957888517) (lf 1499191) (lf 110016824881924623630434348) (lf 9663963152)) (node (lf 12550643867) (lf 12819325111) (lf 68726792364093) (lf 1925283)) (node (lf 1368103) (lf 5436465223) (lf 3375385) (lf 16644636744))) (node (node (lf 1155205) (lf 91277957943850287122137102) (lf 139653010940110) (lf 3490145)) (node (lf 927837190414786694) (lf 101717107875993) (lf 69826572574799) (lf 10939990040)) (node (lf 12617752716) (lf 15369609417) (lf 1720444884026638398) (lf 126455112319016)) (node (lf 127004935774343) (lf 16040714383) (lf 3424553) (lf 131956428636256))) (node (node (lf 13355901063) (lf 7583703085) (lf 1603340847750594596) (lf 3211631)) (node (lf 29138736029701) (lf 12819341499) (lf 9372026984762365821102) (lf 10940022812)) (node (lf 794653) (lf 56630687883271) (lf 141304224686305) (lf 131953475846196)) (node (lf 1333088032240467976) (lf 114912858284177) (lf 3506485) (lf 16107044971))) (node (node (lf 110510650499207) (lf 3557187603) (lf 130857387475110) (lf 3219847)) (node (lf 1253401) (lf 139100906021045) (lf 1153054011731607728) (lf 11275624488)) (node (lf 55528088969221) (lf 114362699792520) (lf 3350935) (lf 13422362691)) (node (lf 1433773) (lf 52232641372183) (lf 3522881) (lf 1433773)))) (node (node (node (lf 1335429) (lf 11611185293) (lf 53332690034775) (lf 3473751)) (node (lf 112710479126669) (lf 1396146124410372118) (lf 139104396091597) (lf 100065222246416)) (node (lf 6241361947) (lf 140200551833775) (lf 1711436585126035516) (lf 2031779)) (node (lf 56628540153895) (lf 5302181903) (lf 3195163) (lf 15301640278))) (node (node (lf 2617319431) (lf 16040468655) (lf 1585320401457348688) (lf 3391845)) (node (lf 792713258540826760) (lf 136901614280873) (lf 110620845065368920025317422) (lf 10201096216)) (node (lf 14966546575) (lf 1876173) (lf 140754603065534) (lf 16644374568)) (node (lf 127005875298439) (lf 62127843434569) (lf 3162411) (lf 126459138850916))) (node (node (lf 22541666164743) (lf 7583703057) (lf 15839568036) (lf 3408241)) (node (lf 1237015) (lf 1548349) (lf 62129856716849) (lf 10469531676)) (node (lf 1335331) (lf 127007083520135) (lf 1157564759124345056) (lf 12214362166)) (node (lf 101716705222823) (lf 123709085556937) (lf 3424567) (lf 16912449643))) (node (node (lf 84122371432581) (lf 33538661834789) (lf 1007723) (lf 3441021)) (node (lf 1261021641035644936) (lf 139100905971869) (lf 203417839222834) (lf 12215148598)) (node (lf 99517413531813) (lf 15705161932) (lf 3547567) (lf 15435874371)) (node (lf 1433763) (lf 1540282755446259734) (lf 3408201) (lf 1433763)))) (node (node (node (lf 872488965) (lf 8707709976289488437388) (lf 69825498701903) (lf 3178845)) (node (lf 918828892453707908) (lf 104465954168998) (lf 130307497500845) (lf 125353990062096)) (node (lf 6241361933) (lf 4228358193) (lf 17181941948) (lf 17046986878)) (node (lf 88858040197222780681601030) (lf 14966989007) (lf 3178789) (lf 16107044950))) (node (node (lf 4765048839) (lf 16040583343) (lf 17181712606) (lf 3359079)) (node (lf 936845489248256136) (lf 1116994424628740264) (lf 140203907735759) (lf 125354526933016)) (node (lf 104463940632718) (lf 125358017413252) (lf 141304359002361) (lf 12080144436)) (node (lf 8486322024707295297670) (lf 62128917192781) (lf 3326251) (lf 138553766936676))) (node (node (lf 40133852209157) (lf 132503030849681) (lf 1612349146651181094) (lf 3506545)) (node (lf 47832446984211) (lf 4094074925) (lf 1657386792527724592) (lf 125354795368476)) (node (lf 811043) (lf 1646665) (lf 3187075) (lf 125356540198966)) (node (lf 828759099802173604) (lf 123709085556881) (lf 3359035) (lf 16644964464))) (node (node (lf 110511187370117) (lf 1387137825643986964) (lf 68727060930661) (lf 3383707)) (node (lf 12349284502) (lf 1135011022429847708) (lf 2039992) (lf 704547)) (node (lf 125906229469349) (lf 7315628109) (lf 3244303) (lf 16912449603)) (node (lf 1417261) (lf 12765696389844770185242) (lf 3539273) (lf 1417261)))) (node (node (node (lf 9463472261) (lf 7449485359) (lf 140202833862863) (lf 3211615)) (node (lf 13892722831) (lf 104465886920854) (lf 1957999) (lf 138548129792016)) (node (lf 103364630364300) (lf 175926021685296) (lf 69826438225983) (lf 109962437656616)) (node (lf 96218610196615) (lf 16040714439) (lf 3227943) (lf 125359358771296))) (node (node (lf 13355786375) (lf 3288719401) (lf 6913040483) (lf 3506535)) (node (lf 10109040946669330530323) (lf 4228358203) (lf 140203773452463) (lf 131951596797976)) (node (lf 122058542596238) (lf 56630687899719) (lf 141304358969569) (lf 125356405981236)) (node (lf 26940786663433) (lf 62128917192721) (lf 3375413) (lf 131956831289446))) (node (node (lf 40134926082057) (lf 1080961229026328744) (lf 15973802182) (lf 3539315)) (node (lf 10268893319) (lf 8389107741) (lf 141303419363505) (lf 16644276252)) (node (lf 29140078370853) (lf 1477224663142154248) (lf 3260675) (lf 131953610063926)) (node (lf 828759099802157192) (lf 132505178546321) (lf 3375425) (lf 17047683198))) (node (node (lf 110512261177481) (lf 12617973941) (lf 68727060930605) (lf 3506559)) (node (lf 1269787) (lf 4228309039) (lf 8389615675) (lf 15301640227)) (node (lf 6641602578041397330052) (lf 1941709) (lf 3293461) (lf 125357748158536)) (node (lf 4094009381) (lf 68725987057693) (lf 3260747) (lf 4094009381))))) (node (node (node (node (lf 155653) (lf 11879686285) (lf 12839492372788972978204) (lf 3359063)) (node (lf 86321394720901) (lf 34638307581975) (lf 110016824868412175078228012) (lf 10939924496)) (node (lf 12483526811) (lf 140200551866551) (lf 1711436586065690716) (lf 16107044899)) (node (lf 30239724216359) (lf 6376005711) (lf 3408153) (lf 138551887888456))) (node (node (lf 1351813) (lf 11879702695) (lf 1843297) (lf 3514795)) (node (lf 1140973577) (lf 136901614297257) (lf 69826572574767) (lf 92369177608216)) (node (lf 10403111055) (lf 1876169) (lf 14093884496544365527102) (lf 11275165736)) (node (lf 100617059360903) (lf 8781650092566125265038) (lf 3457321) (lf 16644833376))) (node (node (lf 13356032135) (lf 3288670225) (lf 195719848542244) (lf 3285391)) (node (lf 29139004465157) (lf 12685107355) (lf 1974385) (lf 92369446043676)) (node (lf 204817) (lf 98531217785703672605851654) (lf 141303956250849) (lf 16644472884)) (node (lf 1333091880732508168) (lf 132506252353743) (lf 3522869) (lf 16108052592))) (node (node (lf 92919001325703) (lf 3959873587) (lf 893035) (lf 3375485)) (node (lf 1677910037) (lf 139100906021021) (lf 1007715) (lf 12080021539)) (node (lf 55528894341157) (lf 745549) (lf 3416479) (lf 704579)) (node (lf 1417379) (lf 188022797295686) (lf 3547567) (lf 1417379)))) (node (node (node (lf 1335431) (lf 15906218149) (lf 69825498701915) (lf 3490135)) (node (lf 95118293049477) (lf 1396149973036613654) (lf 139104396091565) (lf 109960827043856)) (node (lf 51129237069845) (lf 17114325175) (lf 141304224653501) (lf 16912449571)) (node (lf 56627600613383) (lf 7449862223) (lf 3293467) (lf 15435874390))) (node (node (lf 4764803079) (lf 12819226791) (lf 141302345490641) (lf 3424613)) (node (lf 936828446616682632) (lf 136901614280857) (lf 140203907735783) (lf 109961363914776)) (node (lf 14966841499) (lf 1679493) (lf 140754602934462) (lf 138549740404776)) (node (lf 6715398561535624495238) (lf 62128917192783) (lf 3195179) (lf 15772450916))) (node (node (lf 40133852209159) (lf 91882494582086001678942224) (lf 1892455) (lf 3441009)) (node (lf 47830433718291) (lf 4094124085) (lf 1657386792662171728) (lf 109961632350236)) (node (lf 303139) (lf 127007486173319) (lf 1157564758855909600) (lf 109963377180726)) (node (lf 101716168335497) (lf 132505178579145) (lf 3473719) (lf 16913358972))) (node (node (lf 92918464454789) (lf 33538661720085) (lf 1941739) (lf 3473789)) (node (lf 101715094462601) (lf 139100905906333) (lf 2097401) (lf 1335363)) (node (lf 95119098552453) (lf 1679437) (lf 3383707) (lf 1925187)) (node (lf 1532079) (lf 1540282755446259734) (lf 3424585) (lf 1532079)))) (node (node (node (lf 1409359877) (lf 1433647) (lf 69825364451415) (lf 3195229)) (node (lf 1216014781417381894) (lf 104465954168982) (lf 8855504637150434525356) (lf 126453501706256)) (node (lf 6241624093) (lf 516157) (lf 16980476092) (lf 98967321215016)) (node (lf 88859811084653856798556166) (lf 16040730831) (lf 3227941) (lf 2031702))) (node (node (lf 9597689991) (lf 16040452239) (lf 140752589668560) (lf 3408231)) (node (lf 936845489248239752) (lf 1116994424628740248) (lf 140203907735727) (lf 126454038577176)) (node (lf 122056126677134) (lf 1630279) (lf 141304359002353) (lf 109963242962996)) (node (lf 1384489) (lf 62128917192777) (lf 3457325) (lf 139653278580836))) (node (node (lf 40134925950981) (lf 97318390276241) (lf 1612345298024710182) (lf 3539313)) (node (lf 47832446984199) (lf 4094074909) (lf 141303419363565) (lf 126454307012636)) (node (lf 1351843) (lf 180325276262470) (lf 3195139) (lf 126456051843126)) (node (lf 792726454291169416) (lf 132505178579089) (lf 3391803) (lf 138554572243056))) (node (node (lf 110512261111941) (lf 1387141674136010772) (lf 62129722662989) (lf 3408255)) (node (lf 101165338640520) (lf 1564735) (lf 17181909176) (lf 1335382)) (node (lf 99517413499013) (lf 1712333) (lf 3490067) (lf 17046683715)) (node (lf 3288703013) (lf 68725987057755) (lf 3162443) (lf 3288703013)))) (node (node (node (lf 11074084997) (lf 4228243495) (lf 15101321423) (lf 3318163)) (node (lf 11745222791) (lf 101717107974313) (lf 69826572574823) (lf 139647641436176)) (node (lf 10537353356) (lf 581699) (lf 1720444884832075870) (lf 11274993704)) (node (lf 127005338443943) (lf 13893165199) (lf 3309863) (lf 126458870415456))) (node (node (lf 11208351879) (lf 7583703087) (lf 106993846205060452603936802) (lf 3539303)) (node (lf 29138736029715) (lf 4094124083) (lf 131407143362735) (lf 16644243480)) (node (lf 237593) (lf 47833655336967) (lf 141304358904033) (lf 126455917625396)) (node (lf 26940786647049) (lf 101553310987325458780586000) (lf 3391797) (lf 16644882534))) (node (node (lf 79791760533807327459983364) (lf 1080961229026328720) (lf 15973802150) (lf 3252619)) (node (lf 12282175639) (lf 68723570810925) (lf 141303419347121) (lf 138548935098396)) (node (lf 55528357437477) (lf 180325276262408) (lf 3293443) (lf 16644489270)) (node (lf 385069) (lf 132506252353681) (lf 3408193) (lf 139654889193596))) (node (node (lf 110512261243017) (lf 12349513892) (lf 68726792429645) (lf 3539327)) (node (lf 1270046982634954770) (lf 8523341879) (lf 8523833435) (lf 15302156388)) (node (lf 8412490009117514285188) (lf 1679501) (lf 3211543) (lf 126457259802696)) (node (lf 7315234853) (lf 68725718491165) (lf 3293515) (lf 7315234853))))) (node (node (node (node (lf 9518817198302440767492) (lf 15906250925) (lf 12839492374438441746460) (lf 3408215)) (node (lf 95117487743109) (lf 1396149973036711974) (lf 139104396091621) (lf 92368640737296)) (node (lf 1286173) (lf 17114325179) (lf 1711436586065690684) (lf 16107462768)) (node (lf 56628003282983) (lf 6375989319) (lf 3490073) (lf 139651399532616))) (node (node (lf 1105927) (lf 12819243183) (lf 53332690051153) (lf 3228003)) (node (lf 97316510998665) (lf 136901614297241) (lf 69826438291535) (lf 98966247473176)) (node (lf 14966546583) (lf 1646725) (lf 141304358887647) (lf 15771959336)) (node (lf 127005875364007) (lf 1712209) (lf 3506473) (lf 138553498501216))) (node (node (lf 7305658333200028598407) (lf 7583703081) (lf 195720318328868) (lf 3342703)) (node (lf 10182728842672787832836) (lf 12819325083) (lf 62129856946257) (lf 98966515908636)) (node (lf 794649) (lf 127007486189767) (lf 1157564759124410608) (lf 138550545711156)) (node (lf 1333091880732491784) (lf 123709085573265) (lf 3359031) (lf 2031723))) (node (node (lf 110511187370119) (lf 3691405331) (lf 909419) (lf 3391869)) (node (lf 1677910025) (lf 103915996946589) (lf 1007667) (lf 12080930868)) (node (lf 55528894275589) (lf 12175328519692063703106) (lf 3449251) (lf 15033172035)) (node (lf 1532077) (lf 188022797295638) (lf 3293511) (lf 1532077)))) (node (node (node (lf 10872733828) (lf 15906349229) (lf 53332690001999) (lf 3539287)) (node (lf 112711552966797) (lf 105015777091751) (lf 139104127590605) (lf 9664380944)) (node (lf 4093878293) (lf 17114325167) (lf 17181941996) (lf 16912769148)) (node (lf 56628540203047) (lf 100949364644900102929432590) (lf 3326235) (lf 876630))) (node (node (lf 2617434119) (lf 11745419407) (lf 140752589668560) (lf 3457381)) (node (lf 7674638247921714299016) (lf 136901614182553) (lf 132507192058063) (lf 10201251864)) (node (lf 12819030159) (lf 15369609349) (lf 1153061708313116862) (lf 139649252048936)) (node (lf 8486322024707362447522) (lf 53331750395977) (lf 3244331) (lf 131956697071716))) (node (node (lf 40134925950983) (lf 97318524493969) (lf 61029808136231) (lf 3457393)) (node (lf 47830433718279) (lf 8389107771) (lf 1657386792662171696) (lf 10469687324)) (node (lf 319523) (lf 126457663258823) (lf 1157563659344281824) (lf 12214517814)) (node (lf 101716705222821) (lf 114912724066449) (lf 3506487) (lf 17046683755))) (node (node (lf 110510650499205) (lf 1387141674136125476) (lf 1958123) (lf 3539325)) (node (lf 101165338640520) (lf 851282596235411612) (lf 17181909176) (lf 13422362659)) (node (lf 125905692598437) (lf 6241787981) (lf 3293449) (lf 16107044931)) (node (lf 1925295) (lf 6376104027) (lf 3457353) (lf 1925295)))) (node (node (node (lf 2483101701) (lf 3288719399) (lf 69825364418639) (lf 3277149)) (node (lf 9731956871) (lf 101167352037526) (lf 9298240007368015970476) (lf 131951059927056)) (node (lf 85837127663780156267462668) (lf 516145) (lf 140754468831420) (lf 100066832859176)) (node (lf 88859811120685952352403462) (lf 14027448463) (lf 3309861) (lf 16912449622))) (node (node (lf 10134560903) (lf 8781505959783715618958) (lf 140752589668560) (lf 3424615)) (node (lf 1543675923) (lf 1116994424628641944) (lf 132507191861423) (lf 10201423896)) (node (lf 122058542629014) (lf 47834058006599) (lf 141304359002337) (lf 12080300084)) (node (lf 26940786663461) (lf 53331750363153) (lf 3457327) (lf 15435915366))) (node (node (lf 40133852274697) (lf 132503030833297) (lf 1612349146650951718) (lf 3359091)) (node (lf 10256632912558071889926) (lf 8389107765) (lf 132507192107217) (lf 10469859356)) (node (lf 1368227) (lf 1477224663142154248) (lf 3227907) (lf 12214689846)) (node (lf 828755251310133384) (lf 132506252353737) (lf 3522875) (lf 139654083887216))) (node (node (lf 92919001391241) (lf 103916265447589) (lf 62129722662957) (lf 3441023)) (node (lf 101165338640520) (lf 4228341815) (lf 8523849851) (lf 15033172003)) (node (lf 125906229502117) (lf 15906513101) (lf 3178773) (lf 13422477384)) (node (lf 4094042157) (lf 68725718605853) (lf 3195211) (lf 4094042157)))) (node (node (node (lf 1122437) (lf 7449468967) (lf 17114603743) (lf 3375457)) (node (lf 13892706439) (lf 101717107974297) (lf 62129856897103) (lf 85772107743256)) (node (lf 12617752730) (lf 811075) (lf 1720444884832075838) (lf 123156577386536)) (node (lf 100616656707719) (lf 16040845519) (lf 3375401) (lf 15033262176))) (node (node (lf 13355835527) (lf 3288703017) (lf 1876069) (lf 3178861)) (node (lf 29139004465171) (lf 8254873627) (lf 140203773255855) (lf 138548666662936)) (node (lf 6509797401) (lf 56629748359175) (lf 141304224751857) (lf 12080472116)) (node (lf 10920688686960707141640) (lf 123709085573321) (lf 3424565) (lf 138553901154406))) (node (node (lf 84122371432583) (lf 3691421747) (lf 15503769766) (lf 3449251)) (node (lf 100615582834823) (lf 68723570810909) (lf 1153054011731837104) (lf 139648446742556)) (node (lf 29139809902597) (lf 14027399367) (lf 3318163) (lf 138550679928886)) (node (lf 483373) (lf 8855446076609906966728) (lf 3440961) (lf 483373))) (node (node (lf 7379454313395251101828) (lf 12617949348) (lf 68726792429613) (lf 83572547584016)) (node (lf 1270064574820999186) (lf 8523341871) (lf 8523833403) (lf 15436374118)) (node (lf 8412526037914533249156) (lf 15906480269) (lf 3277079) (lf 13422649416)) (node (lf 90673421238059478307602444) (lf 12839492374438441861196) (lf 3342667) (lf 90673421238059478307602444))))) (node (node (node (node (lf 1106053) (lf 12684992677) (lf 1826911) (lf 3424599)) (node (lf 95118293082253) (lf 1396149973036711958) (lf 132507057823917) (lf 98965710602256)) (node (lf 1946378261) (lf 12819292335) (lf 1711436586065559612) (lf 2031651)) (node (lf 30239321546759) (lf 7449731143) (lf 3522841) (lf 15033172054))) (node (node (lf 1543577607) (lf 11879702671) (lf 6510338141) (lf 3375461)) (node (lf 114908697043081) (lf 101716973658265) (lf 69826438291503) (lf 100065759117336)) (node (lf 12819062927) (lf 15369576581) (lf 140754603065566) (lf 131952670539816)) (node (lf 127005338427527) (lf 53331750412361) (lf 3522857) (lf 139653010145376))) (node (node (lf 1122313) (lf 62125695639569) (lf 15906676901) (lf 3375473)) (node (lf 10182836931262867980292) (lf 104466222637210) (lf 62129856946225) (lf 100066027552796)) (node (lf 794641) (lf 113812943986823) (lf 1157564759124410592) (lf 139650057355316)) (node (lf 101716168335525) (lf 132505178595473) (lf 3408183) (lf 2031851))) (node (node (lf 110512261111943) (lf 1482805) (lf 876643) (lf 3416479)) (node (lf 1677893641) (lf 139100905971885) (lf 811059) (lf 12214255651)) (node (lf 88255274378863047984037892) (lf 1695949) (lf 3514795) (lf 15301640259)) (node (lf 1925293) (lf 188022327394326) (lf 3375433) (lf 1925293)))) (node (node (node (lf 1089541) (lf 15906218125) (lf 69825498701911) (lf 3440987)) (node (lf 918828891648401540) (lf 101717107859607) (lf 139104127590573) (lf 123154966773776)) (node (lf 6241361941) (lf 1144019321196298414) (lf 140754468831420) (lf 17046683683)) (node (lf 56628540137479) (lf 14027448519) (lf 3490077) (lf 1925206))) (node (node (lf 4764917767) (lf 16040452263) (lf 15101313232) (lf 3539301)) (node (lf 936845489248256140) (lf 833265998702641304) (lf 132507192058031) (lf 123155503644696)) (node (lf 14966841487) (lf 1876101) (lf 140203706269886) (lf 100067638165556)) (node (lf 8486285992611741450374) (lf 62127843418185) (lf 3309867) (lf 16644866148))) (node (node (lf 22541666164741) (lf 132503030849705) (lf 1612349146651181126) (lf 3482023)) (node (lf 47832447000599) (lf 68723570860085) (lf 1657386792661942320) (lf 123155772080156)) (node (lf 417827) (lf 113263121064070) (lf 3162371) (lf 123157516910646)) (node (lf 101716168319113) (lf 132506252353741) (lf 3522871) (lf 17047576702))) (node (node (lf 92919001325701) (lf 1387141674136125460) (lf 1941613) (lf 3359103)) (node (lf 10268885128) (lf 1135011022429913260) (lf 17181909176) (lf 13423108168)) (node (lf 99517145063557) (lf 7315529805) (lf 3326217) (lf 2031683)) (node (lf 1053944579064430754) (lf 8255135771) (lf 3490121) (lf 1053944579064430754)))) (node (node (node (lf 2483200005) (lf 4228259887) (lf 12913288357932669026382) (lf 3293533)) (node (lf 11745239183) (lf 855785096552431766) (lf 9298226494919463764140) (lf 16644177936)) (node (lf 103914386186381) (lf 499761) (lf 2089087) (lf 11274838056)) (node (lf 100617059377319) (lf 14966972615) (lf 3211559) (lf 17046683734))) (node (node (lf 11208302727) (lf 1450033) (lf 17181712592) (lf 3457383)) (node (lf 3422724115) (lf 1116994424494424216) (lf 140203773452495) (lf 15771828248)) (node (lf 122058542629006) (lf 56630151028807) (lf 141304358969585) (lf 123157382692916)) (node (lf 22542605918217) (lf 62127843385361) (lf 3211569) (lf 15772467302))) (node (node (lf 40134926016521) (lf 132503030800529) (lf 131407143297191) (lf 3391859)) (node (lf 10256777027746147745798) (lf 8389107757) (lf 141303419363537) (lf 131951865233436)) (node (lf 1351717) (lf 180324806475784) (lf 3252619) (lf 15772074038)) (node (lf 828759099802173576) (lf 123709085524113) (lf 3350935) (lf 16913465468))) (node (node (lf 110511187435657) (lf 103366442524836) (lf 68727060930637) (lf 3473791)) (node (lf 12349284488) (lf 8523341883) (lf 8389615707) (lf 15033720928)) (node (lf 125906229436549) (lf 14027432077) (lf 3277077) (lf 123158724870216)) (node (lf 7315267629) (lf 68725987057741) (lf 3244363) (lf 7315267629)))) (node (node (node (lf 11074117765) (lf 7449600047) (lf 17114587343) (lf 3408225)) (node (lf 13892968591) (lf 136901614297269) (lf 62129856897071) (lf 10200834072)) (node (lf 103364630364300) (lf 1679561) (lf 1720444884831944766) (lf 125355600674856)) (node (lf 127005875314855) (lf 14966972559) (lf 3408169) (lf 15772418144))) (node (node (lf 11208417415) (lf 62125695672361) (lf 195720318328930) (lf 3309933)) (node (lf 29139004497941) (lf 94905178124558541550665754) (lf 8855513644349823500462) (lf 139648178307096)) (node (lf 237585) (lf 56630687948871) (lf 141304224751841) (lf 15772057652)) (node (lf 1333091880732508196) (lf 132505178595529) (lf 3473717) (lf 139653412798566))) (node (node (lf 92918464454791) (lf 3959857203) (lf 130857387475110) (lf 3187075)) (node (lf 12282159239) (lf 103916399665309) (lf 1085498367919390896) (lf 11274616867)) (node (lf 55528894308389) (lf 13490512009) (lf 3326211) (lf 139650191573046)) (node (lf 10994736881380318609442) (lf 8855378520966094717072) (lf 3473729) (lf 10994736881380318609442))) (node (node (lf 7379454317793297612932) (lf 103366442524836) (lf 110016382146554406048989228) (lf 85771570872336)) (node (lf 1270064576834265106) (lf 69823216672815) (lf 2072701) (lf 1335403)) (node (lf 8412526040113556504708) (lf 1695823) (lf 3293463) (lf 131954818023496)) (node (lf 11879686309) (lf 12839366271999406604316) (lf 3359055) (lf 11879686309))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xf8a3eec33907c5 0x144a3efc33f081a 0xb9413f47e18592 0x5bc13f47e382e6) (w 0x1f9e27a851e8fcb 0x106c09c80410745 0x18a23f4c2250452 0x1fae32486298cce)) (q (w 0x180a3f6c37b011d 0x1fc62f387ef8ce2 0x1fce19c835707d2 0x19923fac6710b89) (w 0x187e30f87f78cce 0x60c14247f98a06 0x16b40b381df05fe 0x15542a885570b22))) (q (q (w 0x14722c8c0050a9e 0x139414347fb8936 0x19d42e6851f0ffb 0x181c30585650ace) (w 0x1a5c12187288fff 0xda2400c05d00c6 0x19c433748038836 0x32403c663100b)) (q (w 0x1fdc324480981b2 0x2036298850c9017 0x113a407c2a909e1 0x199c2ed48118872) (w 0x205633085f49027 0x19562b5865509d1 0x205e15382ab0e51 0x16f240cc53109d5)))) (q (q (q (w 0x193c30445bd8cba 0x1fd42dc481b8c6e 0x207e1858292903b 0x16ea310c6230c41) (w 0xaf407f48219026 0x159c33c40ff87de 0x1c4c1568742857b 0xbec28f43ef902e)) (q (w 0x208e15484f2902f 0x1622412c6710bb1 0x19c433145898cc2 0x15ee2bd80d4904f) (w 0x191a414c3d5086d 0x20b6318882b8ce2 0x15fa417c4850a29 0x159c2c7455d8aba))) (q (q (w 0x163e3f584d08aff 0xd942d7861b0bf5 0xe241f1483183be 0x77c2b085b08713) (w 0x20ce27384428b63 0xd8241ac2e90a21 0x199c2dd483786e6 0x20ee384800c9073)) (q (w 0x20f615082ad0eb5 0x7ba41fc2e904f1 0x209433743038606 0x210629884ec904b) (w 0x210e0a9815503a9 0x189c422c6710c61 0x212627d851e908f 0x77a425c84708a5))))) (q (q (q (q (w 0x107421a45af8b5e 0x1c7415687a2909b 0x20ae415866e909f 0x214e2908851899e) (w 0x75a42ac82b0a39 0x1bcc40448578342 0x1d7c06e800c90b3 0x16f62de866890b7)) (q (w 0x141a42ec65d0cd1 0x217e13985bd8b7a 0x3ba430c31f06d1 0x11c07b486380ee) (w 0x2c4075813890cb 0x1412433c1470d1a 0x1fd43314869900e 0xbec283828510d7))) (q (q (w 0xa7c353486d89ea 0xaac397486f8d4a 0xa12437c86f054a 0x50434e487185f6) (w 0x204e409866490e7 0x21d62dd86670b3d 0x57c122826d037e 0x4e41cb842090ef)) (q (w 0x21ee1a2886090f3 0x9b243ec5690cd9 0x1adc43d487f8b7a 0x220e06481389103) (w 0x12a41b288150c81 0xfdc1f982fd0c83 0x19d428387e70a36 0x181c2b585650cc6)))) (q (q (q (w 0x13d426183e30c06 0x14bc35f8549081e 0x1ab41a7837f072e 0xccc16a82af051a) (w 0x1aa435a80430846 0x6fa2b2c6a50d7a 0x10c1a7481582ae 0x221e15784f0910b)) (q (w 0x179c1a948898366 0x1ae430183b30ad6 0x1afc29e840f07c6 0x2224146852f0aca) (w 0x115c22583330366 0xe5c27584f10d56 0xa3644088850d5a 0x15962b3860b07c5))) (q (q (w 0xbec20782850b9a 0x924058867c8acf 0x17142b585d90632 0x1ae417982d5050a) (w 0x14c429b852f0d7a 0x1a9c12e85670d7e 0x1a8c0e5819f0392 0xe3c1cb86ad051a)) (q (w 0xccc35288850736 0x13c444084570302 0xe5c297428d89d6 0xa7c0d5822b110a) (w 0x10c0aa84f10552 0x180e32e86068ad7 0x222e1f186078cea 0x103c2b384e5102e)))))) (q (q (q (q (q (w 0x15ac35f86ad0acf 0x13c4146826710de 0x220422b81810666 0x15ae32e85ea851b) (w 0x21f62e7887d0a09 0x19d42e4c65d0b91 0x223e28f8285111b 0x142d6865b0aa9)) (q (w 0x224e17381ee9123 0x224a2d0c65d0b41 0x1fe4214489385c2 0x199428347f987ee) (w 0x187c28348958ac6 0x225e12e826c8c3f 0xf8a44cc4e30881 0x974142489b881e))) (q (q (w 0xb8c17581ee913b 0x227e0af844285c7 0x4e409982c5061d 0x157e2b0855e9143) (w 0x9e4180820703dd 0x10a22b0c29304f6 0x1fbc33148a38c42 0x229e311860a914b)) (q (w 0x57c0df48a98b9a 0x22b617d889c9157 0x141a457c2fb111d 0x11c43ac48b189ea) (w 0x7240d548b38ea2 0x22a414441c98446 0x33c12e83e91153 0x22de23c8504916b)))) (q (q (q (w 0x169445cc6230bdd 0x22f60e183591177 0x141245fc2450766 0x15a42c348c1898e) (w 0x155c2aa80048b0f 0x155e08081348aab 0xd5a461c02302f1 0x16c432248c580b2)) (q (w 0x169e2b485a68c8b 0xa142e7c5690b9d 0x170e2b485c2918f 0x9ea448c89103bd) (w 0xecc1a948c9853e 0x16b62d681de9197 0x10fa466c4e70509 0x17dc1b248cf89c6))) (q (q (w 0xb9416f81ee8bef 0x1936327864c85bf 0x23463d885310f65 0x234e29885370fa5) (w 0x234c3ed853d0fa9 0x235631485e891a7 0x194a46bc2451155 0x15a62f084d10ad2)) (q (w 0x9e246cc01b00fd 0x193c2f648db840e 0x237609480a88bdb 0x237e1d983b90d15) (w 0xa4a13bc29f04ed 0x123c22448e1853e 0x2396272851e91c7 0x153e2a8854f0009))))) (q (q (q (q (w 0xf9a2a8c64f0b45 0x33c12e88e79152 0x7260aa81c891d3 0x87c25482f70c89) (w 0xa22254c51b0a3e 0x514146464584ba 0x23ae14f84f0851b 0x14ba476c54909d5)) (q (w 0x57c0e048ef8616 0x10c430834e91e3 0x23ce04380ae90c3 0x9bc47ac4e50a0d) (w 0x158e2b185bb0cca 0x2ba2ddc0c90511 0x103c396466584aa 0xc1429748f78e36))) (q (q (w 0x23ee09e86c491f3 0x22fa47ec0690155 0xa9427848ff80ae 0xf72481c28d1203) (w 0xdde05880a906ee 0x1714482c6710b39 0x1c542b3871a8b8b 0x1e442b38758920f)) (q (w 0x242e15684f09213 0x2c4344490d851a 0x243e45f804700ae 0x13c2488c5670e96) (w 0xccc484891110ce 0x219e1cd838f072e 0x8ac433853d09c1 0x24340d589070446)))) (q (q (q (w 0x115c19981550302 0xd3c1c78903051a 0x2c434d48678086 0x22fc0238057120f) (w 0x24340d5872d0446 0x60429888d30f0a 0xe3c481833302aa 0x13ac021834f0736)) (q (w 0x7b443d486790ce 0x13c4484c2ad0356 0xa34021815510ce 0x159c3ca48679206) (w 0x24363ae81810666 0x1a62488c7cb10f5 0x23fc1c780470162 0x24443c1834f117e))) (q (q (w 0x7240d5872b045a 0x5540c084f1055a 0x243446980430666 0x13ac4338903051a) (w 0x23fe15684f290cf 0x4e2486c4710a05 0x6ac488c22d0456 0x10c0aa84f1055a)) (q (w 0xe5c21184209227 0x245e48581aa922b 0xa3448189151225 0x55419788089207) (w 0xd9c1c784df092e 0x10c0e484ff069e 0x6ac2a481e110f6 0x55427882a5055a))))))) (q (q (q (q (q (q (w 0xa3421184570086 0x219e481886709fe 0x219c0f680db122d 0xa3402181551206) (w 0x11e416d850490cf 0x244e04188fc9207 0x804161c2c305dd 0x1ec07b42ef8236)) (q (w 0x18141f34915855a 0x6ac115852e922f 0x115c0218155055a 0x13c41408867051a) (w 0x1d2c1c7890e88af 0x1c54116887b069e 0x7243ac87570356 0x115c27882a5055a))) (q (q (w 0x10c19981550302 0x115e4338537051a 0xd3c0aa82a51211 0xa340218457072e) (w 0x1414327866a851b 0x21dc46b84e50b46 0x13c222bc47105aa 0xaac278428d851a)) (q (w 0x146c41584cc8b47 0xa3614684ea90cf 0x13b243dc81d04dd 0xe6c1b44909853e) (w 0x1122487c8030272 0xc841a7491986f2 0x230c224491b86ce 0x10ba461c91b092a)))) (q (q (q (w 0x218448dc397071e 0x247614687a70f9e 0x1e6248fc46f0999 0x60439b84571186) (w 0x1e943cf804302aa 0x6fa22bc7a10366 0x168c22b48c38b4e 0x55448081ab03c2)) (q (w 0x14dc0d985310086 0x13ac48e8539051a 0x188c2f7835688af 0x91402c81c30b4a) (w 0xd143bb85370f42 0x60419984570d5e 0x13ac48e8539051a 0x14e43cf886088af))) (q (q (w 0x115c14684eb123a 0x115c42784f088af 0xa34275891d0a72 0x1abc47487368bdf) (w 0x17bc407874f0f0e 0x1c740cf83330302 0x13ac48e853908ae 0x4ec3674457851a)) (q (w 0x213e33886268bdf 0x218615280db0525 0x9c4474c4e70881 0x13841ba84dc923b) (w 0x248e02c81c29243 0x148a42ac8550999 0xd62291c44f09c6 0x25c0584925876e))))) (q (q (q (q (w 0x24a624d851a924f 0x146a337c84f0cdd 0x197433a484f90a2 0xaf615e87e690a3) (w 0x482276c54309d9 0x2174315492b810e 0x14aa496c50510bb 0x209c318492f883a)) (q (w 0x10e423884510a0a 0x24c61cc84c0904f 0x20c2499c2090241 0x113a49ac4a5094e) (w 0x192a49bc4cd105a 0x18d426689398cba 0x24f632384ce9277 0x11c449dc93b08a1))) (q (q (w 0x250601b80f4927f 0x209e27a849b104d 0x24fe21c849b127d 0x250e07b801b04f5) (w 0x113a4a2c7eb0999 0xf2421b494789c6 0x18ae32e862a9293 0x18d24a5c46f0a1d)) (q (w 0x101c21a485190a2 0x213e27a884e929b 0x18da401c73f1005 0xf0c21a46378c9e) (w 0x18c64828630929f 0x1412482c07101ed 0xccc230495188e2 0x25560c089538932)))) (q (q (q (w 0x17aa316c64f0c59 0xd6c26885eb9272 0x8d249cc057076e 0xccc22e4957812e) (w 0x256e0d2829092b3 0x472163c101058d 0xe422e495d8202 0x2586203813892bf)) (q (w 0x258e281880b09a1 0x258a2afc55f0009 0xf5c058496589ea 0x25a619c845492cf) (w 0xc0a4b5c0970271 0x7ac17843038612 0x5de0bb827a85e3 0xc24294822f0521))) (q (q (w 0xa4c115829492db 0x133c2f5835892df 0x11424b8c3b70936 0x236c13d49738872) (w 0x25d624d84cc91b7 0xa422f0c5e30bc1 0xedc268497785e6 0x25ee1ed80b292f3)) (q (w 0x114a4bec01f0241 0x15824bfc3390872 0x91c35c456192de 0x2641d149818cfa) (w 0x25b64b688929307 0xa4215ec2bd0c15 0x2144290460b807e 0x18d632e8634930b)))))) (q (q (q (q (q (w 0x3c232ec8690fcd 0x13d428e486981b6 0x1ef416c86d2930f 0x262e06d881e9313) (w 0x26360f783050a55 0x263e00f820902f5 0x263a3f6c0210fd9 0x5540d6498f82a6)) (q (w 0x12fe23684be835b 0x6c20d5c1550355 0x5540d741b182aa 0x130623684c0835f) (w 0x1252249c46b0925 0x11ac24b449588d6 0x5ee0a9817a892f 0x5f20bcc15302f1))) (q (q (w 0x54c0bf417d82a6 0x262e14e898a82ff 0x120a498c46d1261 0x118c240448388c6) (w 0x11fe231847e8903 0x6520c8c14d0321 0x5340c94195829a 0xd0e18d83428327)) (q (w 0x59a21dc4670875 0x19c42b41678296 0x216e388885a90af 0x13ba4c8c2a309e1) (w 0x10541c449938a7e 0x24e612389388713 0x1fa249ac4651269 0x52c2c847e9844e)))) (q (q (q (w 0x156e2ad80048b23 0x122a9c5530009 0x15cc05c40058ab2 0x15662d481de8173) (w 0x7f20efc5ab03bd 0x16d411041fd8b66 0x15ce2e882be8443 0xafa2d4c5d3057d)) (q (w 0x17cc1b242bf8baa 0x16ce2fa83648b57 0xd922dac5f906c9 0x17f41b245d18bf6) (w 0xe362ff838c86cb 0x10ea1f8c60f07e1 0x195c274443b8c4a 0x13a632c84e88ba7))) (q (q (w 0xe322b9c6710ae5 0x199c2d4438d8ce2 0x174e33385d28b53 0x8820fec64f03f9) (w 0x188c2c242218c9e 0x2e631180b88b0b 0x156215fc5e3057d 0x197c2d545598cbe)) (q (w 0x175633086128b57 0x77a2a9c6610aa5 0x19842d941df8cc2 0x164e32d85928b67) (w 0x10ea2ccc65b0b31 0x190c002443b8cb6 0x16d632185b4800b 0x15e22b6c61b0ad9))))) (q (q (q (q (w 0x186c2c545798c36 0x178e30d85e48b17 0x156a2f2c61b0c2d 0x186c2e8455b8c36) (w 0x16362eb858c8ba3 0xda22b7c5d70add 0x52400645d78e02 0x17ce375800c8293)) (q (w 0x3221dc1510875 0x1bec00645f58dc2 0x17ee377800c8bf3 0x322fec70d0019) (w 0x1c1400645ff8e22 0x184e379800c8c1f 0x3230bc6e90019 0x1a84006461b8dfa))) (q (q (w 0x189637b800c8c47 0x32321c6e50019 0x57c48e464f8d06 0x19660af84448caf) (w 0x196e0af883304d9 0x1b6a32fc3250019 0x2242330c2d305aa 0x574333c26104be)) (q (w 0x5ea338c27304de 0x1a0e13d88db0036 0x196e41c86290cb5 0x9b2380c7c706d1) (w 0x170c31588e991d2 0x11c4282866d0cd2 0x67c22e491d82be 0x265e2e78286932b)))) (q (q (q (w 0x124c4ccc20d0a21 0x267628683791337 0x215c0ea81ff02fd 0x11c44bc48578342) (w 0xce439d49798492 0x126c39d499f8e66 0x5bc13d49a18e82 0xb5416c86c49347)) (q (w 0x266e4cd850c934b 0x25424d3c419129d 0x192431487f7119e 0x26ae4bc89a988e2) (w 0x116a4d6c0dd0c85 0x18b422049af833e 0x247413684e30b7e 0x2474272847102be))) (q (q (w 0x26c61d9835a923b 0x22424d9c20b0925 0x6fa4dac1850316 0x62422849b78302) (w 0x21224dcc4390936 0x263c13e440b8816 0x11cc26548498242 0x26f60c489729377)) (q (w 0x26fe23184650999 0x27060a6814b037d 0x120e2e8863f0905 0x4e24e1c265050d) (w 0x142bb49c5812a 0x271e0c48452800b 0x10e44e4c49b089d 0x273627282849397)))))))) (q (q (q (q (q (q (q (w 0xda24e7c1870511 0x21c05449d18f9e 0x11c421f49d3812a 0xc743b3877113ab) (w 0x11a428287c893af 0x13d44a849d988c6 0x85c10c851c93b7 0x16ac31e848093bb)) (q (w 0xc1c4ab448188c6 0x277e185852a92af 0x114a4f0c4670881 0x1406349e389ce) (w 0xb40178452800b 0x279e21c843e93cb 0x11124f4c0590381 0x119428d49eb86e2))) (q (q (w 0x13f428f49ed88d2 0x11bc28649ef85ee 0x278623189e093e3 0x32467c8cf0a09) (w 0x5c0e049f38046 0x14bc255854c93eb 0x13c0e249f78a56 0x54c4f9404f82c2)) (q (w 0x27e627e851c93e7 0x27ee04c83c7015d 0x11fa4fec5330a21 0x116a4ffc5d10c7e) (w 0x1e3c1b44a01834a 0x1764402851e8f1f 0x27be4f788309407 0x1c02502c85d087d)))) (q (q (q (w 0x149a1dfc3bf0796 0x281e29b83cb8956 0x13aa504c5cf0c75 0x14c42874a0b8a6e) (w 0x283623884d08a1f 0xf72507c3990a5d 0x9440574a11871e 0x28563e183689427)) (q (w 0x285e2ec87f5050d 0xd8250cc4f70a05 0x8bc0d54a1b80c2 0xd8250ec45d08b2) (w 0x252a50fc06107b2 0x2824145494b8592 0x288e27a851a9443 0x1432512c0890241))) (q (q (w 0x25c0574a278912 0x14a2515c2511453 0x28be2598a2d861a 0x9e2518c30712b5) (w 0x14f42774a3385be 0x28de04a80a8946b 0x130251cc53d09d5 0x11ec21f4a3b8726)) (q (w 0x28fe1bc8330947b 0x290617c818d0509 0x1d82521c33306a5 0x2ba522c31b06a6) (w 0x116a523c0b10032 0x145c22bc45908ae 0x292e16a85049493 0xa5a2bec57d01a9))))) (q (q (q (q (w 0x174c3394a4d8192 0x126c27a8866949f 0x294629c84ee90cf 0x215623884f510a9) (w 0x1432529c0d90be9 0x12142864a558a82 0x296619c897094af 0x17d24afc03712bd)) (q (w 0x250414a4a5b803a 0x13d444a867294bb 0xfe61fc82dd0fce 0x134244ac06901ed) (w 0x1940064a5f8772 0x298e06c80f494c3 0xcdc2274a6580ba 0x126c2904337893a))) (q (q (w 0x3c401a80f694cf 0x9ec46d817a94d3 0x29b604380b294d7 0x116a537c82d08a9) (w 0x2182146c459051a 0x1a40764a71860e 0x25c11180a894e7 0x29de06f85f494eb)) (q (w 0x238253cc1a908b9 0x25b4288460b8c16 0xe241c6496d8a62 0xe263f784a1066a) (w 0xfa41c6c81b089d 0x275621c89d494f7 0x132a53ec81b08a5 0x15452c482b9056)))) (q (q (q (w 0x2a063f783e694ff 0x1472541c223035d 0x8040544a8590a2 0x2a2621c8440950f) (w 0x10d2545c1250235 0x33c1f34a8d87aa 0x2a4616a891c951f 0x2a4e20782fb0ffd)) (q (w 0x198c18c88c10a39 0x174c32a85db0ce6 0x13d418e825d05aa 0x12cc296465585f6) (w 0x2a5611981389183 0xf6c2194a978a5a 0x12dc1a284589533 0x2a7604f81389537))) (q (q (w 0x213254fc3c306d1 0xe5409c4aa18a76 0x2a9625b84609547 0x2a9e18e831b138d) (w 0x2a7254fc3cf153d 0x107c2964a9d8836 0x1fbc5474aa98962 0x265e4cb860c9557)) (q (w 0x10dc20d837506d1 0x1dac29f850d0862 0xf9c32d8604955b 0xb2406487310e2e) (w 0x48407782ab055a 0x843b3831b01ee 0x2abe3b1832f003a 0x2abc558c1410d91)))))) (q (q (q (q (q (w 0x2ab43b281450d52 0x230c3174aad8be6 0x48400c80ee9187 0x2ab6556876e8033) (w 0x1d9221ac3c50869 0x2abc2f94ab19562 0x5143544aaf8ede 0x1d945588aaf1567)) (q (w 0x2ac624c844e955f 0x205a54fc76b153d 0x2a7c2174ab589ea 0x1cc454fc6550eda) (w 0x293c55a4ab78556 0x101c20e877309ea 0x13aa527c25d063a 0x2aee3b98ab98a72))) (q (q (w 0xaac3988a4f156e 0x1fec428844e949f 0x2ade18e831b0936 0x1dc45578a4f09e1) (w 0x293e3a4876f155a 0x147255ec54309d5 0xe942174abf85f6 0x18a432484d11583)) (q (w 0x1dc43b3847113ae 0x2b0c19785f29587 0x1cc41548717048a 0x2af43b684f1153e) (w 0x1dbc5568771155e 0x33c1f545f38e92 0x2ad433a86030ec6 0x17cc20387710636)))) (q (q (q (w 0x2ab43a48a4f0d52 0x17ce3b78aaf1576 0x275e4eb8aab0c4d 0x1302527c2fb156d) (w 0x117422c81a7073a 0x2aae2428448953f 0x2ab621f87eb0995 0x168c38b8a910e61)) (q (w 0x275c3544aaf855a 0x1dc418d8767155e 0x12dc19483688ecf 0x1dac2788767051a) (w 0x2ae43b287630e92 0x13ac505876d0a62 0x2abe24c828c93af 0x229c33c82fb0a42))) (q (q (w 0x2ade18d889b081e 0x11640d38a3b06c1 0x2aee1a4845d12be 0x1fc61ab87f1151d) (w 0x1c5c3548ac380b2 0x13c418d82a90556 0x19543988abb0ec2 0x14fc2a187710eda)) (q (w 0x13ac3b98ab70eca 0x1d8c2f9874913ae 0x1db427a8a4e8be7 0x14fc2a187730ee2) (w 0x1d943b484eb0a72 0x18ec2e7887093af 0x1d242f989d6949f 0x2ade2078ab493af))))) (q (q (q (q (w 0x226c30385370ee6 0x14dc29e87730ee2 0x242c5594abb8636 0x2b1612e826e9567) (w 0x1d9e27883230ecd 0x1d9c3b083b31489 0x229c44d87730a62 0x1db455386391172)) (q (w 0x13ac55987171576 0x1d8c2f9876913ae 0x17ce3b787490636 0x10ba3a4c20f0929) (w 0xb5c45b47618836 0x1da617d82868ecf 0x22de067877384ba 0x275e12483b7099d))) (q (q (w 0x2912553c20d0929 0x291622786391172 0x133a559c2ab09dd 0xb541364abb848a) (w 0xc6c24d8a44958f 0x6242b34a45863a 0x2b2604480b28acf 0x14cc5174acb87a6)) (q (w 0x17cc152876e945f 0x2b34278876e959b 0x297606e8a5c959b 0x2b3e289846f09a1) (w 0x20ba568c30b0531 0x14d4286482f8a82 0x2b5600e80f295a7 0x272256bc2370631)))) (q (q (q (w 0x65218dc31d0636 0x8240bc49c98b32 0x2b6e18282c695b3 0x95412881ef05be) (w 0x2b7e044811a95bb 0xa2417a80b51121 0x223a570c2851482 0xbec27a886d084e)) (q (w 0x8a611484c095c7 0xb8c257824f09b9 0xfb41b244dd8a2a 0x8c0bc4ae586e2) (w 0x13ca574c20715cf 0xf044c14aeb8546 0x2bbe171851295db 0x40a578c6b706d1))) (q (q (w 0xf241b44103858a 0x33c1f242c5877a 0xb040f74af38fde 0x2bd6288850d041a) (w 0x141400b855f15c9 0x2b96136850704de 0x3ba333c66704dd 0x40c0994af781b2)) (q (w 0x34c4e781668207 0x16bc2d6855b0b26 0x2bee0fd850895f3 0x2bf611983a1097d) (w 0x20e416d8afb04d9 0x17144e04afb8fee 0x1c0c387824510e2 0x53c0a685430a72))))))) (q (q (q (q (q (q (w 0x2c0620783e495ff 0x2bfc581c1450de9 0xa7c37382ab0d3e 0x2b1a57fc2a90dbe) (w 0x3c2563c14b029e 0x103c3784b05854a 0x2c1437382fb111e 0x223e27a814f029a)) (q (w 0x6f4583c04701dd 0x91443885cb0aa2 0xab415286df0dce 0x3c40a5814f029a) (w 0x1a0403a86de9613 0x1c0a340c249048a 0x223c385853d1612 0x6f443a8ac6911f))) (q (q (w 0xaac15686e30dbe 0x1a04078814b029a 0x1c2c29b8703008e 0x3bc447870f0a62) (w 0x1c0c584870e911f 0x223c37a85430a72 0x2c262ec8318911f 0x22be06d88af0dcd)) (q (w 0x172c36f85510379 0x1b9c0a4828900de 0x52c0a7814d01b6 0x52601a80470192) (w 0x13d4378840f115d 0x14dc38586f50e1e 0x1a04381853d0a86 0x5260a7814d0292)))) (q (q (q (w 0x2b1c37182ab01ed 0x1c3c29886818e16 0x229c2e388391602 0x53c0a682890b9a) (w 0x1bd429f8680915f 0xa242e38839115e 0x53406d86e70de2 0x223c0a480c9029e)) (q (w 0x25fc40d83e88293 0x9144e046818672 0x223e19983e88deb 0x22be0a5814d13d1) (w 0xf924d1c29b1345 0x110c37c49c1880e 0x52e0a8814b0646 0x14a20a8c0cf0511))) (q (q (w 0x11bc3f046f98956 0x2c2e54f8a1c93d3 0x13aa4c2c98508a1 0x223428e4aff95fe) (w 0x2bfc2784b0d85f6 0x13d4207851a95ff 0x2bfe57f8706961f 0x116c588c399069d)) (q (w 0x1b8c41c8ac69627 0x2c4c4ca4b1595fe 0x6841a4845c962f 0x22bc0a586ec9633) (w 0x2b1c2df862d0b3e 0x1b7c58a8aff0dc6 0x1b9a0a5c7070546 0x53c0a6814b02a2))))) (q (q (q (q (w 0x1c0a0a5cb150b8e 0xab436f8a0b0dea 0x1b8c456870f0e0e 0x52c34f859f15fe) (w 0x53458a85c70dce 0x5341528706829b 0x1c1c278814b0d3e 0x5362558a488297)) (q (w 0x53e1be820f0925 0x1c2c0a8c53f09d5 0xce445a414b8296 0x52c58146df881e) (w 0x52c0a4869e8297 0x934493414989d6 0x1a7e03d80ee8297 0x174a371c391086d))) (q (q (w 0xdb420146e789f6 0x1bc40a487068ddb 0x1bc602381c08293 0x1aa237ac8511251) (w 0xc7421d46a9959a 0x10ee1be8748863b 0x1be2305c29f0c15 0x14ec4d346f98a66)) (q (w 0x1c1e00388568e07 0x25b2241c4630905 0x10541c4470b853e 0x1c3e29885108713) (w 0xe22383c0670e0d 0x1e434b43898752 0x10e444f47498e52 0x53e0a7812090af)))) (q (q (q (w 0x279444848af8a2a 0x9b410b82b9016a 0x227414481bf04e2 0x9742e785a70b86) (w 0x9b210bc1490312 0x170c10b81bf03ea 0x7d60c4825d0b4e 0x167c10bc6290885)) (q (w 0x9c215cc15f0872 0x9742e181f50026 0x110a0fac2810be6 0x7040fac1f50c5e) (w 0x57c21c81890572 0x7d215cc9bd08ca 0x6240e089bd08ca 0x59413841f58872))) (q (q (w 0x62c02481c09123 0x25b629a8526916b 0x11424d3c53b1531 0xce422748cd919a) (w 0x3a254cc439089f 0x1eac1b44ac7819e 0x2bfe06583e4959b 0x2c0e2d98619082d)) (q (w 0xa2258ac33907cd 0xa2258dc97f1412 0x1c0258ec0d104ca 0x12e42974b1f883e) (w 0x2c8e44c89509643 0x1dfa592c4990469 0x2b8a593c3b9076a 0x10c2594c25d05aa)))))) (q (q (q (q (q (w 0x14c429346e38dc6 0x2cb61e784329657 0x2cbe10a821d099d 0xc6232bc6290cad) (w 0xbec12e8a17942e 0xa1401680d69663 0x104c28d40d7850e 0x10544184b3389f6)) (q (w 0xc6259ac1490826 0xda259bc66d0bc2 0x277a59cc3d1078a 0x5242544b3b8a6a) (w 0x24d60a489348953 0x26d2338c1490ce1 0x5242a749b58292 0x154e0a485528a9f))) (q (q (w 0x15522afc1490abd 0x5242ad45558292 0x16be0a485ae8ab7 0x16b22d8c1490b61) (w 0x5242ac45ad8292 0x77e0a481de8ab3 0x20c24f7c14913dd 0x52400248318292)) (q (w 0x2b860a48ae0800b 0x2b92333c1490ccd 0x52457c4ae58292 0x156c2cd81928293) (w 0x18562da86148b37 0x156c2d746ed8dda 0x2cf619e845295f3 0x2cfe21c849b1309)))) (q (q (q (w 0x2d060b3855b0b29 0x6462d685990321 0x133a5a1c3b310a5 0x103c2904b458766) (w 0x2d263cf8368968f 0xe9e1d3833506a5 0x9c25a5c4e708a1 0x6c0e84b4d82be)) (q (w 0x8340904b4f83ae 0x18441ff4b51841e 0x5c5a045ab8b56 0x15ea308c26d04de) (w 0x7ac176457b8aa6 0x10242fb42ed83c2 0xa8c1494b41881a 0x6fc2d0867496a7))) (q (q (w 0x13d424d81890a3a 0x974067828696ab 0x2d6601c834e96af 0x11625adc15f0389) (w 0x11b45aec45b0086 0x2d860c4889c96bf 0x21525b1c4f50ff5 0x11e44184b658936)) (q (w 0x2da6273844e96cf 0xae2328c8a30ca1 0x1102451c59d108a 0x228c0df48c39186) (w 0x2db619c835296d7 0x21d60e2887504d9 0x11225b7c4710999 0x11ac0f38ae795ce))))) (q (q (q (q (w 0x2dc606883e483cf 0x25025b9c03f0355 0xa7413d4941807e 0x2dde23689ae96eb) (w 0x1f725bcc1450d6d 0x208418c4b7b8fde 0x2df60a2879e9043 0x2dfe17d89910ead)) (q (w 0x2dae0c4815f16d5 0x2e061a080d307cd 0xa12497c30b125d 0xbcc52649e393c6) (w 0x2e0e0ab826c949b 0x13ba5c2c49f1061 0x11ac2244b87854a 0x22ac318897288d7))) (q (q (w 0x116c5af81aa9713 0x2a2442382b896bf 0x11b45af484782be 0x11c442341ed83da) (w 0x1c9439f81e70f56 0x9145b587aa96bf 0x1d5c39281e70e7e 0x13c415282ad0556)) (q (w 0xa343db853d0f86 0x11b4275853f0f3e 0x2a4e54983e49717 0x2de25c6c40f019e) (w 0x13ac29f879f1716 0x2ca429b87ce9717 0x1cfc5af81890f86 0xab415587570e4a)))) (q (q (q (w 0xa343db84f1054a 0x2e2c3e584eb08da 0xa1c05a861096bf 0x63c12e8b6104de) (w 0xb54456876712a2 0x19ec2e185cf09ea 0xbec5b186730fee 0x1d5c0c088ac971f)) (q (w 0x2dde2368b7708b6 0x2ddc3db8b7f16c5 0x198c402866d0b9e 0x14e43e784f512a2) (w 0x1f0c2d1873f05aa 0x1f2c5af879f0a86 0x1c925bfc4eb1716 0x150c3e18b7f123a))) (q (q (w 0x168c39f82d509d6 0x2e2c3e58b5f0f3e 0x1eac48581e696bf 0x2a4a5afc5a316be) (w 0x14e45be4a93881e 0x1ade2758b5f0d6e 0x2de25bec3f31269 0x9145b24b5f96be)) (q (w 0x7b439282fb0f6e 0x1f2c14f82a90eae 0x1adc3e784f11716 0x2d7c3cf85430f86) (w 0x2e3c3db4b6589d6 0x173c3ab8b7716f3 0x2544392866d0546 0x2d9439f82d5123a))))))))) (q (q (q (q (q (q (q (q (w 0x1f3c27a84f10ed6 0x1f0c5c587cb0d6e 0x13ac5af879f0a86 0x1edc1228b5496cb) (w 0x1d5c0f6872505f6 0x2e2c3e5829f0552 0x1f0c35b87cf09e2 0x13ac5af879f0a86)) (q (w 0x2d943d5846b02ae 0x1d5c22d8b7883db 0x1cfc0f382a3038e 0x2d943d5846b03da) (w 0x2d7c3cf85430f86 0x1f2c27886b70f9e 0x1dac23684eb1716 0x19d430187dc83cf))) (q (q (w 0x10a20f6c40f161e 0x1fea235c3b3081e 0x19dc4a884cd0622 0x211431b87f70c8e) (w 0x13d424d84710c66 0x11b6416844e8623 0x1ade21f88d506a5 0x20c2392c0db15a9)) (q (w 0xf9239fc47508e6 0x1dae06787578ffe 0x222c494479f85f6 0x57c13647ab8672) (w 0x1f0e59b89508f6f 0x2d8c3e5c8250631 0x1ffe164826e8f9f 0x146a412c25f04d9)))) (q (q (q (w 0x18f2208c411094a 0x8f40e245598ab2 0x10542fb463d82b6 0xbdc4fc482d8826) (w 0x23561eb842e9117 0x2b562d681870aa9 0x157a5aac2450631 0x14125afc0cb019a)) (q (w 0x24a25b2c4f9059e 0x7dc2654b7789ea 0x77c2cb4b79899e 0x16ba5c5c19316ff) (w 0x1f1a5c8c2fd05ee 0x17457b41e783ce 0x2e4e27184508f8f 0x16b25cac0d30aa9))) (q (q (w 0x15d40624b9785ea 0x87c228454f8a9e 0x6d4136421b8436 0x173c2e18319113a) (w 0x61c2ad45758bc2 0x12406680e89733 0xe2c1c184ce9737 0x2cee20e8b3a973b)) (q (w 0x6ba086c10d0631 0xc2c09c803b045a 0x288a5cfc41d15a2 0xe1e20a83e3070e) (w 0x14b25d0c41d134d 0x14125d1c30b0a76 0xc40e04ba588fa 0x2ea627c8504974f))))) (q (q (q (q (w 0x70a5d5c4cb0f81 0x58c1394bad848a 0xb5c5d24baf85a2 0x2ec614e883e974b) (w 0x16b25d9c2cd1751 0x4c4fa49c99392 0x4c00b81c493eb 0x5641688272976b)) (q (w 0x7de0fb81c4976f 0x16425dcc4a30a41 0x16460af825d02b2 0x11625ddc0950089) (w 0xb3c4124bbd8956 0x20960158ba6859f 0xf9c01680270381 0x7c56c4027904a))) (q (q (w 0x2b660aa8290904b 0x116a05cc0d10171 0x1341ab4ba78956 0x62422a4bbf8676) (w 0x25b625c896c9783 0x7ba4e1c0d11385 0x79c2b041ef83ce 0xb8e0f382e28ac3)) (q (w 0x243a16fc1e705bd 0x79c181490f83ce 0x224e0f388928607 0xda24c6c1e71319) (w 0x79c519436983ce 0x1c2e0f3870a9467 0x137257ac1e715e9 0x79c56e44dd83ce)))) (q (q (q (w 0xb160f382c495bb 0x2ce2577c1e715dd 0x2d42bd41e783ce 0x914268457b8d52) (w 0x2f0e17c85ae9673 0x144c1be8b510925 0x2f1609089fd0927 0x69412884af12ad)) (q (w 0x124e2498120978f 0x27425e2c2e91789 0x11225e4c3c9077a 0x3c25e5c16d090e) (w 0xc344604bcd8192 0x2f4618681ee979f 0x36404e81030271 0x2f4e16a85088207))) (q (q (w 0xc625eac4e504d9 0x7ce136861103e6 0x2f5e16582d10b5d 0xf9a5eacbd50a0d) (w 0x54c13d4bd98676 0x2f7621c844297b7 0x2a5a5efcafd0271 0xc345904a97861a)) (q (w 0x2f660698bd89643 0x11125f0c07501ed 0x9340544be388e2 0x46c090812305c6) (w 0x25c0544be58106 0x21c08081ee97cf 0x2fa61718121023a 0x2fae183830103dd)))))) (q (q (q (q (q (w 0x1125f6c4991021 0x14425f7c1990136 0x107c5a44bf19126 0xb440b1826c97e7) (w 0x2fde11d831897eb 0xb8c4aec95d03dd 0x2fee06f862497f3 0x1fea5fec4a30a39)) (q (w 0x24c44d74bff89c6 0x7ec13649af932a 0x253e2a0894e9803 0x155e5f5855703dd) (w 0x13324eec9dd0631 0xc1c54a4c038946 0x2a564ca845b1262 0xd4a602c31304e5))) (q (q (w 0x37c41d4c0786da 0x2c4e589845c9813 0x2c52605c93108b5 0x3342ad481b9036) (w 0x303e0b688e2981b 0x20ea608c80b12a1 0xf443804c1381b2 0x2b6c0f74c15878a)) (q (w 0x305e53e8a8e95b7 0x253a60cc41b0e01 0xdd4219494f8836 0x14d420e899b0a1a) (w 0x274e02f89d29837 0x298a4a3c49b128d 0x2e042af4c1d80c6 0x12523efc7df06ca)))) (q (q (q (w 0x7425c0c44906f2 0x1ada60fc19b049a 0x156a35bc3b308e2 0x274a610c625004a) (w 0x1fbc3ef49d384a6 0x2d9e23b8b668fbf 0x148a25ec4bd0a5d 0x182445386370cf2)) (q (w 0xcfc20a84a507c6 0x290e1d28a428a47 0xa1a611c4190e01 0x18242e7863716d2) (w 0x27725b4cb150c1a 0x8ec60149dd85fa 0x33402580e8984b 0x309e06c85fc8097))) (q (q (w 0x29ea614c3391395 0x1a5a615c415067e 0x170c0f94c2d8286 0x2fac5a941f38bc2) (w 0x30be06c861696a7 0x25ca618c0d90bfd 0x88c0d84c33950a 0x19ea0d8c1d903aa)) (q (w 0x37c2fe41f383e6 0x30de21d8120986b 0xe322acc55908fd 0x1eac19c87dd09c6) (w 0xf0e1e18700871b 0x26bc3d5c3070531 0xf3c21b4c39833e 0x30f615684ec9877))))) (q (q (q (q (w 0x218261fc41d0861 0x5540e848618616 0xee42674c4182a6 0x15a62b483189887) (w 0x19ca622c5eb0995 0x9340f746e78dce 0x50c1dd4c4784a6 0xbd417c8af89893)) (q (w 0x31361a784609897 0x2f0a52fc24914bd 0x12e45164bc385ea 0x313e5f58298945b) (w 0x1d43748be5185d 0x314e1248a5898a3 0x14421c6c49b0719 0x315e3508c5585c6))) (q (q (w 0x31660a98aab0e09 0xf922c8c15d0b21 0xccc47348a99152 0x316e22d84590302) (w 0x228262ec03d069d 0x317e25d839d0742 0x3186119887908b9 0x318e260822f0462)) (q (w 0x3196294839d0a55 0x2872631cc5f18c5 0x8bc22e4b119622 0x7ba633c4c1069e) (w 0xe742ab42c7858e 0x31860d28c6098d3 0x2fac6308c690981 0x31a604d81ee98c3)))) (q (q (q (w 0x31ae06981871151 0x20ea636c0c907c9 0xfc22e4c6f80ca 0x210e03d884298e3) (w 0x302c22e46ef8dde 0x31ce04c80aa9817 0x31d614c81a5058d 0x31de25584ad13a1)) (q (w 0xd3a63cc251124d 0x253c22f8c4f01be 0x31ba63dc2e3034a 0x23941384c6f80e2) (w 0x31fe58f89de98fb 0x1122640c14700b5 0x24d20ffcae703fe 0x146e28f851b05ee))) (q (q (w 0x159a182c30517a1 0x12bc63d4bd18672 0x3ba63dc2e305d6 0xf040554c8381b6) (w 0x321e32484cc990b 0x2a2225fc4bf0a51 0x89c12c4945928a 0x31ca113c0b30156)) (q (w 0x28ec0f784c1010e 0x31ce5f582929477 0x19be4f6866f13c1 0xa94644c0db01e9) (w 0x60c2ad8bd69917 0x235c2e2889c991b 0x9a2e2c2f90306 0xc62013c59f0c0a))))))) (q (q (q (q (q (q (w 0x277a647c65b0bb6 0x2fac16349df97e6 0x1432163c513091e 0x7941874bf3891a) (w 0x126c14686b283cb 0xbf43384c918932 0x32564468a669927 0x16441364c9796c2)) (q (w 0x3266631828c8b23 0x8840de80a30125 0x60c45685cb0aa2 0x15545eb85710946) (w 0x24e17d82450ab6 0x28e21889491005 0x88648289ad01e9 0x15c62888a2d05c5))) (q (q (w 0x12fa4a4c3751335 0x252428644bf98ca 0x1eae0d287aa9293 0xa6425d80df18cd) (w 0x26b60d283071402 0x1ed2633c1e7148d 0x119423389bf08da 0x1fae3f58b3888db)) (q (w 0xea41c484a11279 0x2ed445d89b08713 0x12e450048bb8026 0x280624e8b84937f) (w 0xc2c06d8bdf11dd 0x11bc24c894491df 0x9b25c2c50d0a52 0x20841394bdf82b2)))) (q (q (q (w 0x327625b85269937 0x201441c88e504dd 0x239618c85d90bb6 0x97417d882104dd) (w 0x328602e883a993f 0x27c04d82331899 0x27e06d8c2e8137 0x2e2617c5431519)) (q (w 0xb7c56d40b984ca 0x277e59d89de84cb 0x317a56dcbdb0ac1 0x118c5b34c4d896e) (w 0x1cfe231873e96cf 0x26a500c4651401 0x57c0fa409b845a 0x8b64f684a883eb))) (q (q (w 0x3142254c00917c9 0xb8c1634be581b6 0x14ac4b68af4858f 0x2b1e02c8ac692db) (w 0x261433d84e7118d 0x1ee2463c49b14ce 0x1a9a4c2c7a117a2 0x1afa628c2ad0546)) (q (w 0x318c22d4c5f9572 0x1dcc45680c90302 0x20745b04c638a2e 0x21142a881f49947) (w 0x329e0418c08994b 0x315254ac19f1529 0xe542604bcf979e 0x1145f7836108be))))) (q (q (q (q (w 0x155a5f7c3490342 0x31f24b5cbeb12d6 0x167c2ce88051072 0x1a72654c15f18fb) (w 0x239a655c141028a 0x305e0678c1709ce 0x26e60c48a211371 0x171446b8b9917ad)) (q (w 0x2e660c488be9443 0x482656c2e91091 0x175c4c64caf86f6 0x14c429384b10966) (w 0x107c18684bc8963 0x12f603480ee8967 0x29224c6c0991909 0xba42494c85896e))) (q (q (w 0x10c41e78c189963 0x30642194cb3886e 0x173c31b89e2996b 0x1fea4f1c60d0c12) (w 0x8ec2d847fb9726 0x173c3b94cb78482 0x32ee1de87609973 0x226a574cae90891)) (q (w 0x137265ec7ef12b2 0x15042618c59090a 0x32fe06f85fe98b3 0x190a660c83f0d39) (w 0x1ec3bf4cc381b2 0x28e43d14cc58d72 0x332651c8708998f 0x514665ca390d75)))) (q (q (q (w 0x33344148cc6999b 0x15040a28cc6999b 0x1e02666cccb199a 0x31ec2884ccf89d6) (w 0x33465e38c5498f7 0x1b62669c68f0d9e 0x4ec66984eb18f6 0x15043d14c7b8286)) (q (w 0x51463d853d19a7 0x332e6658cc9199a 0x332c3ad82af1469 0x9cc0b28666946b) (w 0x20e432b4ccb975e 0x1f440a887a08caf 0x1ebc0a88798999b 0xd84301888e99ab))) (q (q (w 0x214c29083a50cea 0x223c25189c8911f 0xb441898ca911ae 0xf92447c2450596) (w 0x9cc2dc8cd78fde 0x11c02480e5111e 0x20e4602488f82be 0x30160e2859f1952)) (q (w 0x223e0af8245111e 0x144a643c657190d 0x245a66ccc8708de 0x1cfc2f186570686) (w 0xb2c66c84a317ae 0x321a1a1c2450592 0xbdc17e85190e7e 0x3941a145e3848a)))))) (q (q (q (q (q (w 0x13945fe40498092 0x195c40282710e7e 0x7142cf859d1072 0x178c64d82cb0092) (w 0x1e9c4478413082a 0x112c0a8879d0eca 0x1260af824506a2 0xf5c2178407111d)) (q (w 0x1f143d187d90d2e 0x1260a1844b0092 0xd0e40c8b3b0f45 0x1266668cd50092) (w 0x178e3bb853f199d 0x20e4314883304e1 0x178c02c81c50b3e 0x2cd2419c24502be))) (q (q (w 0xc4c28fc51f17fa 0x9cc23984e504be 0x195c4028bb704e2 0x7142cf859d1072) (w 0x1dbc3c087d900b2 0x9140af88330f8a 0x335466680490686 0xd0e0a8871c8093)) (q (w 0x54439b48338e52 0x51441980490e86 0xb8c3874049946a 0x14c437b86cf145a) (w 0x10c41b98802911f 0x65248bc53f086e 0x22041b040298052 0xa2440c853074a)))) (q (q (q (w 0x874643c1df0b2e 0xc4c65488d71102 0x1ad422582cb05a2 0x32f210ec047048a) (w 0x16fc2a888d70302 0x22060af82730b72 0xc4c10e8ca90389 0x206435f840f1102)) (q (w 0x71210ec24502be 0x32a425188d7190e 0xb2c16883131686 0x57c225840f1102) (w 0x14c42b84881848a 0x1a7444086bf190f 0x1a8410e86ab0282 0x544357421d8d6a))) (q (q (w 0x272446b421d843a 0xc4c5a18ca90946 0x220612282cb05a2 0x2ce4014847516fd) (w 0xbf42a8864d11ae 0x9cc64d85bf05ee 0x9140af804d1102 0x57c2078c050766)) (q (w 0x87435c4029848a 0x1aec35286a30d62 0x1d3a024ca350092 0xabc4c9821d828a) (w 0x126024875b0d4e 0x3152440c33306ad 0x238c63049ad935a 0x3240c0815708b6))))) (q (q (q (q (w 0x167c0748923038a 0xd5a4e4c0590b06 0x22e40748c7d07c2 0x1640e285a50b0a) (w 0x2fac5fd8c74946b 0x55c471832f16ff 0x1bdc1648313146a 0x28d63d3813b0d9e)) (q (w 0x238c197850b16fd 0x28d413981570892 0x1b3c4d689c91072 0x91409d874f0dee) (w 0x333409d8151111e 0x51419185e31472 0x2ba4417450b8092 0xcbc604482f890a))) (q (q (w 0x26b61e2842e911f 0x1a5c1948c190e02 0x142c0a287a30286 0x514419450b8092) (w 0x51439b450b8a16 0x1d0c4e4c1511067 0x3182285c50b146b 0xf9406482c703c2)) (q (w 0xa3435086bf081e 0x315a574c1510d5e 0x1a7457489bf0a62 0x133c32387ef0282) (w 0xa3412283b30932 0x1aac51c86af0d72 0x1a8c353832302a2 0x126024850b0d76)))) (q (q (q (w 0xd2406f80611775 0x2664286450b8352 0x26fe0aa82949333 0x20c0904ae998e6) (w 0x301604c813896ff 0x26409c83910161 0x2d3c105817e98af 0x8940f7420b83a2)) (q (w 0x5144c887a2969f 0x2baa630c21d0092 0x8346274c738a7e 0x1c240cf85110a1a) (w 0x2cec54a4c7598e6 0x2241268a28952b 0xf4409d86d905c6 0x50c34b8a951832))) (q (q (w 0x20a463d4a958a22 0x20a663987090846 0x31d459dc3251811 0x1c2454a4c7598e6) (w 0x67c58b4a9598e6 0x31ee09d86d8962f 0x2a5464dc0df162d 0x132a414c82918ea)) (q (w 0x2cec61c4a95875e 0x1c58b4b3b98e6 0x20ec4e98c4e9873 0x31ec384819f1872) (w 0x326c63981430d2e 0x20a42a085351676 0x67c0a8875a833f 0x12a20cfc04918c2)))))))) (q (q (q (q (q (q (q (w 0x1eac17144a980d6 0x2cee5eb8cca9053 0x2a521f8c4fb07e1 0x2a56599836508e6) (w 0x295261cc3730661 0x10744b64a558912 0x3ec1f8496d8a6a 0x17942e88b35080a)) (q (w 0x13445eb83af0b16 0xc5c289846f184a 0x13fc16482d10596 0xb46197800c81f7) (w 0xc5e1648317159d 0x67c35389910d75 0x68441d40498092 0xb240ab8b7f03aa))) (q (q (w 0x1b640a8826f04e2 0x20e40a882b30d2e 0xa043b9813b0b8e 0x33c074804704ba) (w 0x33c07480550092 0x1fd43b9419f8092 0x33c0cf83f18b02 0x934605419f8092)) (q (w 0x6840e9825703a6 0xb240ab8b7f0c4a 0x1b3c41c826f04e2 0x51409d85c70d1e) (w 0x11c28b825d0ee6 0x154567c0cf01d2 0x67c1f880cf01d2 0x1f62074c049019e)))) (q (q (q (w 0x5440cfc70912da 0x1bdc64387a687e3 0x4ec0a286cf0f46 0x313e0a287a292db) (w 0x3a44b6c3f112d9 0x1e9c3ff870e81d3 0xc7c60c470f828a 0x1e0434b83d7085e)) (q (w 0x50c0748acf02a2 0x313a074c96d0092 0x16043fa877307e2 0x1c3c02480cf01d2) (w 0x20e43fa877307e2 0x33c07485830b02 0x3a651a804904ba 0x1e041918b4d0f5d))) (q (q (w 0x173441c8585158e 0xfc6394825d0b8e 0xfc42c0c773033d 0xabc2788c4f019e) (w 0xfc607480490502 0x20ca2c1c88108b9 0x1d0c14082af1326 0x3a602480e907e2)) (q (w 0x161627583f18d76 0x1c3e17d8c910a41 0x173c3b980c91931 0x14f435c870f0cf6) (w 0x145c35282810b0a 0xfc40a886af081e 0x21ca024c0e90092 0x14c43508a2d18aa))))) (q (q (q (q (w 0x1abc02486bf0b0b 0x12607483f102a2 0x26ba074c4bb08c1 0x20a2176c6c705da) (w 0x1d6c384832f1812 0xbb6176851087e3 0x267417683f10a21 0xbb60248517017e)) (q (w 0x1434244894f06d1 0xbb63d182ed07e3 0xda2244c15f11d1 0x28c462a470f8652) (w 0xadc36c875b0e12 0xbb61768049017e 0xbb2105c24f0415 0xe941ad42ed828a))) (q (q (w 0x220617184928fff 0x23a632f83491329 0x1c1e19187070cbd 0x9344b58c671811) (w 0x253e0f08709012e 0x10ac60c837b015d 0x30b404b824d129e 0x2fc36c87091102)) (q (w 0x25b61a5870e929f 0x23a44a78995162e 0x152c024875b0e12 0xb1a474c2ed0a2e) (w 0x28c444042c79462 0x2fc36c8709058e 0x12447482b70eb6 0x1d0c0a282ed19a6)))) (q (q (q (w 0x16a42c680fc858f 0x2cd41b282cb09fa 0xd6c5fa8213075e 0x1c243e287af1102) (w 0x1e0441c86d90fa2 0x307a176c4150826 0x303c5fc80fb1706 0x97414085f305da)) (q (w 0x20e42e487090f8a 0x172c32685ed0b8e 0x1a5c36c8773082a 0x1f443c080cf0286) (w 0x30540a5804705f6 0x50c34b87a317d2 0x1c1c1f287090db2 0x1dcc2e688a70e12))) (q (q (w 0x17344538b01019e 0x323207dc0cf0ee6 0x9ac07381bd030e 0x9142e58b310aa2) (w 0x1f143e887290ee6 0xa042f980cf01f6 0x3ee05d80c1017e 0x315426e819b0415)) (q (w 0x2c020dec54118b2 0xb24288420b819e 0x1ebc0af826d04d7 0x15040de8729105e) (w 0x20e4453820b0f46 0x1b643b985c70b9a 0x97405f80fb0e12 0x61c00240fb819e)))))) (q (q (q (q (q (w 0x3ec3a14005976a 0xb1c14080490566 0x57c0ac814881f7 0x5444c8874e837b) (w 0xf9a105c0fb028a 0x1a3c5f481a512b2 0x2fc36786f70286 0x160a159c7ef02a2)) (q (w 0x1c7449182c78302 0xc8c5ad8cd485db 0x122176c2ed0bc6 0x39c17644dd81c6) (w 0x1374159859d0bce 0x1d3c3d0871d048a 0x82c07d804902a2 0x32105c0fb1472))) (q (q (w 0xd24192831f0bae 0x32159c361068a 0xd7c22e895f02aa 0x82a159c2b3003a) (w 0x25641ac420b828a 0x13244fc883085db 0x1e7412082ed075e 0x3082176c4150826)) (q (w 0x1e741648bd716fe 0x2cc407382ec868b 0x2fa4109819b068a 0x2ec06081430d1e) (w 0x1b3c37b82810be6 0xf942e585ed017e 0x173445385cf0cf6 0x84e06782fb0ee6)))) (q (q (q (w 0xc7c62d83931691 0x33c10987770566 0xa043d0888704ba 0x12407d81510416) (w 0x28e410580cf1526 0x29e4006420b81f6 0x84e159832506ba 0x3ee10589c901f5)) (q (w 0xa042f9825d0379 0x3ec0cf87a2837b 0x5143d3419f828a 0x3ec0cf81510417) (w 0x1b3c37b857085db 0x2fc0a88531028a 0x2fe0cf804905da 0x14c4372857111f5))) (q (q (w 0x67c0a887370e8e 0xf9205fc0fb017e 0x1aa42a740fb8826 0xbb619186b0833f) (w 0x22fa1a2c0bf0d75 0xcec02683e9005a 0x13262bd83e486bb 0x22ec20787ef06ba)) (q (w 0x324455d44dd848a 0x1ae41d984dd0c8e 0x54435789910d46 0x1241a286bf0502) (w 0x254c44d44fd817e 0x201443885210302 0xbec20787f50fde 0x67c009835a8a9f))))) (q (q (q (q (w 0x2d42a785e70282 0xecc35f8a9301a6 0x97435c81510d5e 0x5040cf40138d4e) (w 0x2a4c45d80d3016a 0x13f4009457b848a 0xd1405f86a50092 0x84e35082128027)) (q (w 0x67c5f7800f0019 0x2d433e814100f2 0x2a4c0a380c901a6 0x13c410986a7055e) (w 0x1abc35080130d56 0x1afc024834502a2 0x4e1a28a39017e 0x1aba024c70f0d61))) (q (q (w 0xd1400981510b0a 0x324c4724013817e 0xe7c21740bf976e 0x840f3836911fa) (w 0x257c07742138656 0x320a1cfc0dd068b 0xe7c41d44fd803a 0x924342439f89fa)) (q (w 0xe7c00944fd848a 0x160e04a80aa873f 0x340aa869f1625 0x163603780ee8b0b) (w 0x16342c2806301dd 0x3c41cf82b10026 0xc5c59845858026 0x1a5c3268249076e)))) (q (q (q (w 0x197c10985cb0f02 0x1f443ad883b0b02 0x4c06487090fb2 0xdcc1c98368862f) (w 0xe7c06c8316876f 0xc5e3a185850026 0x1e8a1cfc0d3139d 0xf3c1b44317862e)) (q (w 0xf3e2a084370dc6 0x3ba18bc7a3062e 0x23c22e805d007e 0x18945a48b510696) (w 0x484010837b0a26 0xfe16482d30d9e 0xc642ec87f518c5 0xfc480874f05f6))) (q (q (w 0x1e84485871d048a 0x54439b87a71472 0x1eda047c013062e 0x9743db43179042) (w 0x154431b81f48b03 0x108409c41f58b96 0x1e022c2c09718ae 0xda202ac69700aa)) (q (w 0x107c258458d9552 0x26642c68af50bae 0x2bd2258ca2f144e 0x1fbc44d430d861a) (w 0x252c3db458d8c4e 0x23c22e4c25d108e 0x2c6a2ebc97f0c62 0x1afc3c2825d019e))))))) (q (q (q (q (q (q (w 0x1b7c35845e38ebe 0x1b7e3a887790f66 0x277a383c14d0df9 0xc3437c4821944e) (w 0x20843a788470f36 0x1cdc37b850d08de 0x20860c4897e8df3 0x305a417c189182d)) (q (w 0x1182440c1890672 0x12ec0d388e58696 0x23ee440878091d3 0x1be243dc87b16ad) (w 0x2bac38e86f70e16 0x1c2e65185c88df3 0x23f61928a6101dd 0x7ba404c3251012))) (q (q (w 0x2dc40cf494b84a2 0x18a44f88488929f 0xa7406d85608913 0x68e0d18bba8ac3) (w 0x23f2201c6150805 0x14c4d848fd98da 0x1b0447e86ca92ff 0xf041b446c18926)) (q (w 0x27424cac3cd11fb 0x20224d7c3cd0782 0x6a422f49c98e0a 0x277e1288584939f) (w 0x2cca516c0690bf5 0x5c0cf4a2f8936 0x27264e4877e9463 0x2eaa51ac0d11729)))) (q (q (q (w 0x157a530c46308ca 0x2f3a554c0c10176 0x542224acf8a66 0x11161b983dc802b) (w 0xa62575c3391189 0xdbc2404b0181be 0xd5a240c9e706a6 0xd041f4405180a2)) (q (w 0xd045404b17819a 0x2ffc2274b1b819a 0x113e428844e96af 0x126c422880516ad) (w 0x1fbc19c8a8e90a3 0x1164442845a96af 0x196c4f48658910b 0x144c4d9827c93d3))) (q (q (w 0x2bc01988d89367 0x6a458040338166 0x2c0605a819e91b3 0x1b0a223c44704f9) (w 0x2f443a34b838282 0x18ec2e185c8972b 0x1ca43dd87431042 0x1c2a5d5c7810f5e)) (q (w 0x1c64399878505f6 0x2eaa385c77b0ef2 0x235c3e84bcf89d6 0x1f6431d85330b4e) (w 0x1d0c5e888210312 0x1e043d787290f76 0xe343964bef8f46 0x1c7439088f70e4e))))) (q (q (q (q (w 0x208431888d691ef 0x2ffe0c487b311a6 0x1e6446bc8a311ad 0x6245ff8bd1130a) (w 0x7140298092930b 0x3441c48c9f0127 0x15ec1228c7d01a6 0x103c0af82fb1526)) (q (w 0x1ed43d487bf0f72 0x261635489850f36 0x261439d8b950e6d 0xbec64b498591ee) (w 0x1ccc3c2877f081e 0x2e563bd87770e32 0x2fbc298853d130a 0x261607084ff179e))) (q (q (w 0x2e125e7ca2718fd 0x2f3c3e88245061a 0x1ca43dd815f0e12 0x163619c858c861b) (w 0x110a5c2c1410db1 0x16363ec84438b1a 0x57c21c875b061a 0x2a22186c7290f76)) (q (w 0x1740d147eb8fd6 0xcac41d41a381b6 0xb8c259834d0346 0x23bc58f84930e12) (w 0x5040a386d90d2e 0x57c186858d0a66 0x1eec3a1875b0872 0x1e8c3c087af0e52)))) (q (q (q (w 0xe3451c87588347 0x1d4c3a5875f081e 0x68c48088190e9e 0x1b9c20541a3930a) (w 0xd360a086dc861b 0x20143168899102d 0x1b1a2c6c5b90b7e 0x220438946e78282)) (q (w 0x205e39d86a50e66 0x21024c2c40f0719 0x68c5d58281055e 0x2ffe0a286a29757) (w 0x6245e885e30dbd 0x2e3435945e38502 0x178e5ff85e30f7e 0x1e6c38e88810d5d))) (q (q (w 0x2eac38585e38bc6 0x178c5ca46df8346 0x1b7c5f785310a7a 0x178e0d188170346) (w 0x12c62588bcf0eb5 0x1faa36fc1450d75 0x1ae40af83b313e2 0x1c2e5ff81450d62)) (q (w 0x1c2c40bc1450d65 0x12c62f181a30962 0x1e8c3a786f91339 0x12c62f184b10f32) (w 0x1afc21c815f0885 0x2ffc40b81450d62 0x1afc4c286b88887 0x291c26a850c8df3)))))) (q (q (q (q (q (w 0x1a3c04b8251046a 0xc1c14c8bfb0286 0x175c0c086f718aa 0x135602c813b0d9e) (w 0x91461486310389 0x16426a8631999a 0x1e9c3a786af02be 0x110c3cd87990e3a)) (q (w 0x110e2f181a30962 0x1aec298853d0df1 0x110c0d181450963 0x1e9a26ac1a3102e) (w 0x164298853d0c62 0x1c743d186af02be 0x110c26a879b0f32 0x51435544438346))) (q (q (w 0x68c221877709ab 0x110c41986a48887 0x252421b41a38346 0x18cc31488568887) (w 0x1ca43ec87d11852 0x306c221853f0f5e 0x1eea2f1c1a3079e 0x178e0d185e302a2)) (q (w 0x68c2f181510f01 0x178c48b87428bc7 0x20d45c241a38346 0x18c60d187a30bc7) (w 0x2acc37cc8730d5d 0x1c2e0d188350c62 0x1d3a48bc1450e39 0xce441781451212)))) (q (q (q (w 0x68c318870b122e 0x1b7c5d88b848c63 0x1ca43ec85670eb6 0x68c29e85330f46) (w 0xd4a2b3c6310672 0xce441086391172 0x262c36f470b8eb6 0x1f442a583b30e16)) (q (w 0x68c3d187af0e52 0x1aba385c5670c62 0x20fc2f744b18962 0x20bc0a2874f053e) (w 0x14c447b85a30962 0xce431885670e16 0x168c40b44b18346 0x68c25887bb0f36))) (q (q (w 0x1ddc2d184d48963 0x68e0d184b10f02 0x2672258c13b0d75 0xc621f8c1a307e2) (w 0x11d42e88b910fc2 0x2ccc1d783a908de 0x191c33b8abb099a 0x18ec42286370bc2)) (q (w 0x1f64122849b1852 0x1ebc39487bb0fa2 0x14d43b787c50f02 0x68c1f8853f0a82) (w 0xf2c5138b1e8347 0x9b44f8858c8797 0x103c3d7825d04d6 0x18142e1848884d7))))) (q (q (q (q (w 0x334434b43f18c1a 0x1d6c0a081470db2 0x1c241e587d904d6 0x1ebc3a1815f0346) (w 0xa2135c5e30e52 0x9742a7402989ba 0x13221e5c44b0052 0xc6405f897f05f6)) (q (w 0xf2c2ec85b90bce 0x22bc16483f106ba 0x50436c88350e86 0x1ebc3e2876f081e) (w 0x2fe07087d1048a 0x1c240a085710db1 0x1b6441a801286bb 0xd743ec8141017e))) (q (q (w 0x1e043d181a304d6 0x2f145c240bf8e52 0x152a135c7a30fb2 0x9ae135835d8a2e) (w 0x16e4141840719ad 0xc5c13688771642 0x57c24982c905c6 0x1c243ad825d048a)) (q (w 0x124a141c7d10f5e 0x1b6414180db1052 0x1d0c1ae87d90282 0x1e8c0d1826b0026) (w 0x9ae05f87290e12 0x50436c8bc717d1 0x13ec4f742838e12 0xa0c34b435d845a)))) (q (q (q (w 0x1a46504283828e 0x3241f8c0ed0797 0xa0c3ad82b11526 0x99c00981470d2e) (w 0x32b45c242838346 0x14cc3ec82830e86 0x2fe3d180bf04d6 0x17b44d8426b9472)) (q (w 0x122627580be8507 0x13560a081470cfd 0x32a406980d10125 0x2a4c12e857b062e) (w 0x1b2c363838905f6 0x57c33782450d52 0x5043624093881e 0x153e0a086d089bb))) (q (q (w 0x1aba2b3c1410dad 0x2fa2b8c6cf0276 0xfc18b457b89e2 0x1cdc3a7825d05f6) (w 0x68c2bd82ab054a 0x91429887a70f32 0x122438e826b0f42 0x32b4367403f817e)) (q (w 0xfc00986af0276 0xbec38a403f8346 0x32c4655457b8e5a 0xa0a2c6c1a30026) (w 0x103c1f2860910ca 0x1d540144283979a 0x2aec17d864710de 0xa94146849910a6)))))))))) (q (q (q (q (q (w 0x103c070844b0506 0xbec42940298766 0xa9414687510932 0x2974392800c8507) (w 0x2f3454945e38df6 0xa414185e30ea2 0x1d62014c40f0766 0xb8c64782fb14e2)) (q (w 0x1eb43a084930592 0xa665880290e0a 0xeb445681b906b5 0x29c41d3835d0eb2) (w 0x196c2e385e90ce6 0x1d0424982c905c6 0x8f43e087050f5a 0x103c01482450472))) (q (q (w 0x32c407086a90896 0xd4c4aa8b448053 0x167c2f486491156 0x18a44f441b98766) (w 0x23443a382450372 0x13fc658802911a6 0x240404940298a62 0x24e2a780e10282)) (q (w 0x299407b80690c1d 0x137404985668373 0xa62988029069a 0x24e07b8a6914b5) (w 0x12ec54984211105 0xa3438a82310466 0x124c04982e3054a 0x1b8439681410d86)))) (q (q (q (w 0x168c29881a30052 0x1224135803f0b1a 0x180c3604029817e 0x148464786750592) (w 0xa343a5849905f6 0x1e142078779054a 0x4143bf82450a62 0x29a400e85fa8127)) (q (w 0x1b2a049c09301ee 0x1ccc04982838282 0x16342d180290e32 0x68c1358489007e) (w 0xfe0a88029817e 0xa2049c4b10db1 0xfc65940bf8886 0x1b6205fc0bf0052))) (q (q (w 0x4c35d813b195a 0xd12135c03f0346 0x1a5c109800d1826 0x1c2465686d9027e) (w 0xa4135803f0346 0x108c05f8535011e 0x9b2014c1a30052 0x165c0b281df0596)) (q (w 0x34c5fa81930b36 0x170c44e89c3050e 0x120201fc25d0b9e 0x179c1c683390a46) (w 0x16e45fa8b7b0c4e 0x103c17d830d16f6 0x298205fc43904ba 0x292a0c9c7c10766))))) (q (q (q (q (w 0x57c4f0862d0cd6 0x292a0d1c46908c6 0x24da135c46908c6 0x324488430d848a) (w 0x604021828b0356 0x101c24c845908b6 0x1fd44028ab50a3a 0x1f3c18c873b0bb2)) (q (w 0x1d0427a82fb048a 0x1cdc29c85430e8e 0x1c4c43782d90282 0xab407086c50e8a) (w 0x2b521a2c2ab054a 0x15cc14281838306 0x1fd435485070216 0x5740ac87f70bb2))) (q (q (w 0x97413780bd04da 0x91418c85db1072 0x13e40c1889c8217 0x1fd435480bd0216) (w 0x5740ac826f0bb2 0x176c41c825d04da 0x292a085c2450632 0x1b7422484f508de)) (q (w 0x42c36786d10a72 0xc5c13689d902ae 0x176c3fb883904ba 0x42e33082450632) (w 0x1484118823312c1 0x117422d84991262 0x1dcc45680c90302 0x1e943de85390fb6)))) (w 0x201426180e10216 0xc642ec87f516c2 0x42e1a28661048a 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,49182774619264850435807762270327578642),(9,1139537711398584407),(10,1603340847749865477),(12,846763051877318789),(19,1873545276493692935),(20,1139536063473451095),(25,515043509127709535219842424972),(31,589386673847065438610858651662851745628200),(36,113259899027480),(37,10330568534578782437383),(39,10920927381589449711621),(40,1477220814649761797),(42,1117002668414541833),(71,9372085527155850346583),(73,16644276376),(77,127007016214671),(79,84122774044726),(81,1153045213155328052),(92,15827698258648691277843),(95,21104009706922569338274316160829153333),(107,767606847874518221259964350482),(116,1040445326665048230),(125,1540300897656692758),(127,155039394127890),(129,999912927199961223),(133,349852148927370041567899270243466346946601),(134,1441185968840482837),(164,28317776298909169624835092882556359134184931999748),(165,936844941103079560),(166,140204444623079),(167,1080994217999171741),(168,16980582625),(179,10773348923201055662084),(187,125906430894213),(188,810742502202318980),(189,1026915284316102788),(190,1026919682362613892),(191,1026919682631049348),(200,262460819745340580137078677510),(201,1657456611449118793),(202,10847144912193109417990),(207,1033125766064871882756),(209,563008784071827497),(213,819750800968704134),(214,1035927981531660455),(215,1035923583082487942),(216,69520023849408354581545094),(220,1080965075907518576),(222,421967749017621098016838501415330152333316),(228,833265998501306502),(239,1769972931565568044),(242,1144019320927797421),(243,15101206673),(246,38388006954235494054682697),(247,102266259734690),(249,63638818702590038332034387890814468102),(250,11474338740137988890665),(251,10920963408737201324040),(254,128452353101016640017170444),(255,1062975418221863080),(261,139653010145305),(265,123705326968965),(267,229254953189412),(269,1612345298024652847),(270,123157516566553),(272,60755311661711939268050996),(275,72543223797123918272233608),(276,1144046262788145329),(278,945824577910313307724025806892),(306,9408654724793481052317),(309,208915598762037),(315,1121499673590669476),(321,109961632555080),(326,136905171460193),(345,15503851721),(348,13208332683066686742569),(350,1544804499565822014),(351,130870721258093759498174490),(353,1135011022027194523),(354,15101206729),(355,1477307676269797384),(359,1387177408666705956),(360,15369257094),(367,851279847053607069),(369,1139514621251829917),(374,110511119958040),(375,9298010292447113093260),(376,1135011021691650204),(385,1148522920622260386),(386,140200551743650),(390,34156213174254881468891177),(392,13245334270803194994789),(395,30527664611779644701933609),(397,1612358493171146819),(398,218259904036963),(411,13208377720165357969481),(417,1139547606197469224),(418,77682782190751096599945268),(434,15053020595190753755202),(436,1687756),(443,594278926303840326245927731336),(451,14094852773214035828815),(452,4685981949314176983088),(454,4685981958111276752969),(463,11437373169107428777991),(467,1477234009930588233),(475,1958097),(479,136355616792777),(481,1117025213840236748),(485,136349710688393),(487,16980517089),(503,101715093651496),(504,1116993872926523537),(508,38388006895683748747452445),(513,307041169708493860410606764060),(517,1720444883154198590),(520,14093884496543895789647),(538,1153045214564835473),(541,138554573168781),(545,1153060608935756001),(546,1080987069898670280),(547,130307497361589),(551,14130701413051953504329),(555,136905171460222),(565,106390158108042179981795401),(566,8486011239493997764656),(575,13429734148748914294828),(577,307042076661112988414421516332),(586,1135039063399170220),(587,1135037413527748780),(596,9334813695955856138373),(601,17114456239),(606,84122707042437),(607,9445881515601101832366),(608,1144046262788145326),(612,846779399837937728217495420932),(618,10470162529),(628,237502699683890),(630,136905372737720),(638,92368641335345),(645,1040442027123286151),(647,1148557009912430780),(653,7748194942240954539450896461873196),(655,519972560624360835845645331322873953337388),(679,125354795368545),(680,3481897),(681,1769950938648330244),(682,1787965337157812228),(683,67102135280663800927461526),(684,277331515939669825596911108140),(685,1823994134176776196),(686,3318039),(687,1842008532686258180),(688,100617461973145),(689,15385147558008749203476),(690,235851553103942),(692,4169450593402741030960),(693,3449161),(694,3318025),(695,3350793),(696,123155772538976),(697,124826092160020613624643610),(698,130868507639794965915516969),(700,3318037),(701,1144014372185038888),(702,14757638466543202484230),(703,3514653),(704,11363649245956488470569),(705,936828446482432135),(706,628941246813427076643920421000),(707,3547417),(708,3219739),(709,3318043),(711,1607847196626649136),(712,28320028710927873761728683886380505964400936632326),(713,3252517),(716,3252519),(717,252559716987521837668862312452),(720,3449129),(721,16711590041),(723,3547433),(724,126035017979635242799349786),(725,262472305979671133941301526556),(726,1783483730447679532),(727,1819512527466643500),(728,1842030525603495980),(729,14499618272979467206722),(730,14794766178158820032578),(733,1396198901304148006),(734,1391681012522254396),(737,3547445),(738,4169419054460850004009),(740,762648444786766013192722620457),(743,3547447),(744,14942340130748496445506),(745,229256362475570),(746,3219805),(747,255046176679795866753950859272),(752,3547457),(754,3318109),(757,3023177),(758,3481929),(759,123155772080153),(761,1491011),(762,92367970402344),(763,14610298737421724516418),(764,125353319235684),(765,109960156446792),(766,138547458769020),(767,139646970396798),(769,3449175),(771,3137879),(773,1121500773102297223),(775,131950389002352),(776,51177306242105847302383458256748167174),(777,8993669206),(778,12876304794493026664514),(779,100064551796790),(781,126452830863462),(783,1589839396126556220),(784,3514721),(785,83571877380120),(786,123154295980128),(788,3416421),(789,3449189),(790,3481957),(794,3449191),(795,3481959),(798,1333121018059104264),(800,2271904730338006202848682145497134),(801,98965040169012),(802,1396146124611698710),(806,3481969),(807,79173830869008),(808,1661881595122647120),(810,4686036006802551136309),(811,15385071001762416369684),(812,1603340847750225961),(813,1878056573977665577),(814,38388007008281438160666684),(815,13490208902),(816,138548934582325),(818,8892267487367984693388),(819,51177427936563469212387987540404125700),(824,51177427936563469212387987541813526534),(832,31133566520765789206003734),(833,1026921882258309257),(847,110512261243030),(852,548888),(859,37783101282035265012572230),(879,16644243553),(881,17181712591),(883,100066027905078),(886,2515281262251981717995589676318748),(887,828755251108716616),(888,1333140808999944228),(890,13245334269153927553118),(892,123155772538904),(896,16644686028),(897,140203907621071),(899,1148554810351706214),(903,1876174),(927,279807395833728110513388732462),(932,1117003217700716560),(939,4685896380920115945494),(944,15101198543),(947,1711436586065731629),(948,1396185707164614678),(949,4685896380920115945497),(953,1396185707164639254),(967,13826097238),(975,572008835561480217),(981,127005875363990),(987,11363649245956354228265),(993,37783433377473434231472176),(995,10268844167),(997,210560637960240),(999,38388006967746290587762736),(1006,1540287703718486089),(1007,562164084513662868524595261468568260329476),(1008,16980475965),(1009,828761848849604741),(1010,846777897163497605),(1011,1720444885033271358),(1012,8301971695703124467847),(1013,34156139364759487774007332),(1014,11543904397),(1015,3383639),(1016,3210062270084858191880),(1017,3800452665382795395080),(1018,3383607),(1019,3416445),(1020,37783433354953239219011661),(1021,945894393560868001294238335014),(1022,1396183508611162134),(1023,180333933305864),(1024,1116976829422428209),(1025,1013432525396541492),(1026,3383679),(1027,3137917),(1028,13490208921),(1029,3121521),(1030,140204713124076),(1031,16711590057),(1032,1612349146651205702),(1033,3121473),(1034,1333156202632519718),(1036,17114833145),(1037,1616848896913907734),(1038,2548021),(1039,140200082071702),(1040,108202661339699891323461673),(1041,140754199945385),(1042,98967322140813),(1043,38388006967746293205008422),(1044,76473081337668294872899734),(1045,1724940787072729168),(1046,119688342092276803664707650),(1047,3800421130838347161625),(1048,262470492037476332793191841836),(1049,123157382332441),(1050,140754468380829),(1051,112713432350856),(1052,3416373),(1053,16644096132),(1054,101716168220726),(1055,139100570427549),(1056,140204713124024),(1057,905324691513958553),(1058,3383655),(1059,3984960646211910934569),(1060,1026924081281564829),(1061,1607841698397339686),(1062,140754602959056),(1063,38388006967750141026107440),(1064,124826276857168573095288894),(1065,38387564232372776082063408),(1066,38388006967750141495722032),(1067,1603338098971156521),(1068,84122774044758),(1069,9371635123209427206198),(1070,3121509),(1071,37783433282875301464145940),(1072,140204444147865),(1073,110511187476625),(1074,12349284361),(1075,38388006967749042118574128),(1076,12349530265),(1077,3121463),(1078,38388006873147058443141158),(1079,1121498015665127448),(1080,1396185707164614694),(1081,85772108308504),(1082,18135842874297623232413704),(1083,34155880916661281571020838),(1084,9371954905175142088846),(1085,215420307399717210549720915988),(1086,1400688211777126460),(1087,37783433282875301464260644),(1088,3800421132487614603289),(1090,130857387540680),(1091,1121496374854353048),(1092,1121496374854221865),(1093,210015244632123),(1094,3137847),(1095,136354811273367),(1096,11363649242107861958661),(1097,1139514621721690274),(1098,101165338599557),(1099,1387141674270367780),(1100,1603349094557589540),(1101,1540300898059345990),(1102,1396149973036736550),(1103,1603336999258202153),(1104,9371945888628964769934),(1105,10957829906074121445417),(1106,3121495),(1107,3514711),(1108,3468379729264902455318),(1109,10920927384338698674214),(1110,1396185707164639270),(1112,1711437685778513980),(1113,8855464076159572877366),(1114,10920936384940078211079),(1115,11437553330685045284889),(1116,3514697),(1117,34155733401252737667211269),(1118,24181209932205710035435528),(1119,34155733401264832295256072),(1120,9445881516150320775343),(1121,32644723813277031559643172),(1122,1477220814649892889),(1123,38387564200847577482453030),(1124,136901480063140),(1125,1477242806694649926),(1126,108210298332287599078989862),(1127,14021128846213328445500),(1129,1157562001888608368),(1130,123709957939345),(1131,34155954888286260844372006),(1132,127006345191559),(1133,12349513901),(1134,8228040575630760312968),(1135,900799097895395409),(1136,1121500773102297238),(1137,139103590260900),(1138,1071983718800081031),(1139,3210048751039303434262),(1140,127007485976711),(1141,16711606453),(1142,1144052860529279200),(1143,9408920467961177104537),(1144,10920927384338228887560),(1145,7674638263315883761806),(1146,1711436584052031539),(1148,140203706269883),(1149,74960779977655086718722073),(1150,114912656957585),(1151,140754199847065),(1152,16711606425),(1153,14020088513050473570349),(1154,110513267875973),(1155,76774464183775224637931536),(1156,140754199961781),(1157,16711491737),(1158,14020088513050473963612),(1159,1013422079700615318),(1161,7674552683927042113669),(1162,136902687924377),(1164,15369609380),(1165,15101190343),(1166,4612194980714644938793),(1167,1657454962584436784),(1168,1153054011731583152),(1169,10920801280799883444249),(1170,12101573059248230899720),(1171,936845491261546632),(1172,14093884496544566927454),(1173,103365704130705),(1174,1607853794636169276),(1175,140754602959031),(1176,1144046262788087982),(1177,103365704196253),(1178,314470321470415540720478142508),(1180,508966136420048913),(1181,34156213174254881468710950),(1182,1855545176266244144),(1183,38388006967746293204910118),(1184,101166278189191),(1185,101167217713285),(1186,34156213174254881670037540),(1187,13208440781556264263750),(1189,8892168410377017901201),(1190,140752589553759),(1191,6936816843472422781061918690951172),(1192,14020088513050473963580),(1193,127004733988935),(1194,127001042673703),(1195,8781474434586324025489),(1196,15503507527),(1197,1040435979876753583),(1198,846772399001321629),(1199,15503270023),(1201,37783433377477284535599152),(1202,38388006967749041380261936),(1203,8301940153461154889864),(1204,13208364209365737611302),(1205,67102135271651103778979985),(1206,127008962568327),(1207,101167352111254),(1208,314470925933248783541657018376),(1209,1612349146651205670),(1210,13577375657532561612848),(1211,101167352037439),(1212,13577366650332836864017),(1213,8892344050210917417096),(1214,103365167259781),(1216,8855121781692070961176),(1217,8781650092566125265041),(1218,4685981958111478079561),(1219,1720444885033402430),(1220,1135033560404377661),(1221,140200014946457),(1222,932355633516216456),(1223,125355601207437),(1224,16711606441),(1225,139104932864184),(1226,14027399313),(1227,1544768760739938326),(1228,17181941933),(1229,1153060608935755980),(1230,140754468864228),(1231,8486403092793753395252),(1232,8855473082259450224692),(1233,100617462030469),(1234,98966516506685),(1235,1148550411231936657),(1236,1661896989560578108),(1237,4612194980715517411345),(1238,123709957988497),(1239,1144029217807278206),(1240,1477242806694649864),(1241,9335133490565619351733),(1242,2150190453584585897409895756611588),(1243,1333157302144147492),(1244,314470925933374879933646839830),(1245,13577312605488041033805),(1246,13208364209366676987945),(1247,101167352012950),(1248,188031454339094),(1249,1396163717401862163),(1250,999903580948406407),(1251,13208332681418425950249),(1252,131951663906888),(1253,13208440776058035019846),(1254,1396183508611162150),(1255,1071983718196240519),(1256,139651802824830),(1257,779215654804922503),(1258,1603350194404778085),(1259,1657386792661884945),(1260,208924121587772),(1261,14020097521898996146236),(1262,14094753694022032130095),(1263,628946386002602086224945619080),(1265,12654930343813439741990),(1266,1612345298024325127),(1267,195720318345317),(1269,1603336998922854436),(1270,210015244607582),(1271,63473212927221098099327446318045315116),(1273,1351814),(1274,1333088032240345093),(1275,77078319276465475716628670),(1276,1720444884026376251),(1277,1085481321462112396),(1278,140204713058492),(1279,2271899778577775274351287710793772),(1280,279808000370424893023302664236),(1281,1445725307562344510),(1282,209464213676130),(1283,1148554810352263390),(1284,2941239),(1285,17114800369),(1286,13577366650332836921392),(1287,1148539964663324862),(1288,8855446076609772716231),(1289,8892267488467496321164),(1290,131955221430384),(1291,2287666511357552230422),(1292,1711436585126035547),(1293,936859236700397703),(1294,1040440377788924038),(1295,1085478024403624071),(1296,402913099930017104501879787373371544715268),(1297,1720444885033402462),(1298,112712559599761),(1299,140754468872397),(1300,936845491261546636),(1301,1085481871150817420),(1302,7379386759950596358216),(1303,14093884491596093415511),(1304,1365185175439622160390),(1305,828761848916754589),(1306,14647106643980540108804),(1307,792713258406576263),(1308,16980582641),(1309,5152326322786561964699472689766536),(1310,1603350193599430733),(1311,130307430350980),(1312,1396172513025081391),(1313,180333934338121),(1314,7379269648765816537155),(1315,936845489248256133),(1316,140204444598503),(1317,1711436586065690677),(1318,828762947890700311),(1319,1616862088905768998),(1320,140204444491960),(1321,756688860172288040),(1322,139104395993293),(1323,140754468872421),(1324,314470925933311835585707646984),(1326,101167351931015),(1327,1657386792527863825),(1329,101165338525831),(1330,101165338599559),(1331,14093884491596093440062),(1332,12349284487),(1333,1026921882258309252),(1334,7674638263315883761800),(1335,1661888742552027174),(1337,828746454143213701),(1338,788221753742688392),(1339,824251100920053800),(1340,127006882062471),(1341,33249260510085932839911446),(1342,1544791303614152742),(1343,314470925933311835585707712529),(1344,227054990180374),(1345,1035925232349929606),(1346,1616862093402554430),(1347,6973648462321869226120),(1348,1603340847884836900),(1349,122606083825804),(1350,1153054010859307209),(1351,1540278906014588953),(1352,563012082606710825),(1353,572010484828921878),(1354,4549872033103966266778950729439387015143039042),(1355,1153061707238989974),(1356,13208364209366677250121),(1357,140203236384969),(1358,1013423728363954326),(1359,9372026980363581046919),(1360,140203907621072),(1361,999914030134444182),(1362,1148544912465641638),(1363,1135039063399170237),(1364,15089733919008555704326),(1365,139104396026020),(1366,4169459615997776117840),(1367,136904700715105),(1368,1612420065151172678),(1369,140754199945369),(1370,1720444885033271351),(1371,14093884498192760496183),(1372,17114800353),(1373,1657386792661942313),(1374,16712081633),(1375,1720444884832075831),(1376,15101313105),(1377,3210062270084858322969),(1378,1387141674270367764),(1379,84628017435285879810891796),(1380,7674768869354344947848),(1381,8892253978219175354504),(1382,125358151663716),(1383,9408979020803646701725),(1384,140200014823574),(1385,140204713017569),(1387,175933739221052),(1388,104465954168995),(1389,101167352160406),(1390,77077913146324988097437841),(1391,112710479200401),(1392,421967749342159458715783104809592705564676),(1393,38388006895665056579993638),(1394,34714098371530974360876913147404806476809793323014),(1395,1062975418221822120),(1396,101167352086678),(1397,12101528030948740112409),(1398,8781650092015966797969),(1399,1139540459775082653),(1400,113263389114392),(1401,1860038328989442073),(1402,1153060605646979234),(1403,10268770439),(1404,262463237744553761983627837444),(1405,15385147558008279416877),(1406,131957436235919),(1407,1540282755445891091),(1408,1033125767164584837124),(1409,311992929976338370547801489474),(1410,136901479833750),(1411,10268885001),(1412,226503556562992),(1413,76775645023138455936745640),(1414,1400689311288770615),(1415,14093884498193632993367),(1416,8818584108710466224262),(1417,127007016140934),(1418,1540287703248609302),(1419,12618036868861837647879),(1420,127007083274375),(1421,1860043276791521287),(1422,1396163716931960851),(1423,140204377366732),(1424,140203236507823),(1425,940942028867029695485570416676),(1426,7010555477762455486575),(1427,1080973868241920017),(1428,4686035998005652791334),(1429,1148557009912447198),(1430,1153054010859307213),(1431,1657386790648406055),(1432,4685743240939995267094),(1433,1720444884026613847),(1434,2576128491667288936085707345477676),(1435,209461126332464),(1436,1657386792527724585),(1437,8194856082979735404881305390972934),(1438,13208332681418627137543),(1439,38387564200851427920691238),(1440,119687567288493311217205314),(1441,314470926191611300160465256496),(1442,13577312605487772540976),(1443,14093884489946423287870),(1444,123159128408160),(1445,1612349146650796070),(1446,11363649242107862130708),(1447,860289795288826018),(1448,15906218141),(1449,9187302802008508219542),(1450,1441214007326769193),(1451,15237474523479364001817),(1452,113263121064073),(1453,10920927384338698674184),(1454,15973802119),(1455,15089828501747556081668),(1456,11437445230550093045801),(1457,14093884498193834369086),(1458,1711436585125765173),(1459,309519165997544756919495245870),(1460,33249260460534790388899862),(1461,3800484172986658979881),(1462,1477237308465479753),(1463,13577366650333441073200),(1464,1540282755446136851),(1465,819750800968704151),(1466,100617461989529),(1467,14093884498193834369118),(1468,1657386792661942317),(1469,1860043277261791305),(1470,21104030009139818081447655068085469228),(1471,103364630290565),(1472,1135039062862037156),(1473,92369446510632),(1474,16644276321),(1475,140754199961753),(1476,33249260523574189116170278),(1477,262474118076930293647676858374),(1478,572010484828921881),(1479,38388006967746290856157237),(1480,1819524075560099884),(1481,1612356293946564646),(1483,14610298722576773791788),(1484,279805582297348170387500113928),(1485,10330568516986596392967),(1486,1657386791655301168),(1487,9408875429213506961558),(1488,140203907621009),(1489,9408924975959052632247),(1490,1711436586065633325),(1491,140203907670182),(1492,1711436585125773371),(1494,1333127614860410888),(1495,1387164214124453908),(1496,1139511323186667673),(1497,208915598770235),(1498,1333091880732368901),(1499,1387137825308483604),(1500,14093884491595489198127),(1501,7305658333200229924999),(1502,140203907670214),(1503,1477228511432613895),(1504,13208364209364596613161),(1505,1819512527802261548),(1506,1148557008502694045),(1508,1144038014437630078),(1509,132506520494249),(1510,12349284375),(1511,9445881522749135790263),(1512,38387195238940657974698025),(1513,1711436585126035509),(1514,114859316620739711664037924),(1515,1819512527668027438),(1516,1540278906215915527),(1517,12349513891),(1518,195719982784548),(1519,11363464594523139973161),(1520,101166412406929),(1521,1603350194404761636),(1522,76470793797271473399930934),(1523,792729751416569992),(1524,1139506374109274257),(1525,105015642783906),(1526,1612420065151197254),(1528,1153060604975890594),(1529,140754468774093),(1530,1387164214124494893),(1531,1441214007326769199),(1532,1139506374780403869),(1533,1008906931979452512),(1534,14093884496544566591535),(1535,92369178075176),(1536,11363685274753373192237),(1537,13577375657532561162287),(1538,999912929481638033),(1539,1477231810236194886),(1540,136351724003460),(1541,1144046262251012262),(1542,122406949266701350246432772),(1543,139103590260905),(1544,13614260143428863828028),(1545,136349710737540),(1546,136354543050897),(1547,3800421130838347137049),(1548,136354543165644),(1550,101166412406919),(1553,1148554259522642124),(1554,1657394489444892719),(1555,1134991228871409788),(1556,108203546837467422882717769),(1557,38387453520385335926317078),(1558,16644177945),(1559,1121528813467713737),(1560,1143998428126150782),(1561,38387896273771052065603622),(1562,1135007721545826428),(1563,1135039063399039133),(1564,125358352957572),(1565,140753663434957),(1566,1121528813467279513),(1567,17181958369),(1568,101166882300067),(1569,13577312605487772336145),(1570,1481746407194722384),(1571,837766848812695697),(1572,101553310987325458780586009),(1573,262463237929061735117369688068),(1574,1076487318427582614),(1575,16644833305),(1576,1121498023382663192),(1577,38387564200843729929641992),(1578,1153060604506030237),(1581,8781690558432116359190),(1582,113263121064079),(1583,1121520012474957848),(1586,140754602811582),(1587,1013406682913554565),(1588,837764099563708551),(1589,3468379729264902479879),(1591,136352931979401),(1592,127006881800327),(1595,1085498917339627646),(1596,1085481871150817416),(1597,16644276249),(1600,79792683087188193097859076),(1602,140204444541135),(1604,101167351931016),(1605,136901479833736),(1610,11474446833129337110590),(1614,1153061707843354831),(1615,4685743240939995267092),(1618,128463605808585524549951529),(1619,9150409305613543809165),(1621,10470228065),(1623,13758857373),(1624,1139542662422372509),(1625,140754133328097),(1626,1153057859149889740),(1627,1842034377115516977),(1628,1950128461331210262),(1629,15101190345),(1631,1144014920800567422),(1632,9334881263144472379416),(1633,810732055700734004),(1634,8855198339041673674776),(1635,139104395984992),(1636,16980517027),(1637,6247244631740855176926266120110086)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2739529,get4 s2739529 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2739529 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x60e36785390db9 0x8ce36785430dad 0xd363d285430fa5 0x173c2e182bf0b21) (w 0x21b43368107030e 0x97405e810f1162 0x15cc418410789ea 0xfb41c583710212)) (q (w 0x2ad428e88b11496 0x8e411e88050cda 0x9bc64f85b90b86 0x1f54083c4f5020e) (w 0x97429c85430f82 0x14dc08387a6857f 0xd3415f879d0f42 0x384354810b0466))) (q (q (w 0x41e1a2825d0cc2 0x19b428e84c71495 0x327c2dc85c3100a 0x42e27a825d04de) (w 0x166a119c10f1161 0x1dcc4568bfd005a 0x19b433185cf100a 0x42c05e80c30466)) (q (w 0x1cb439384f5171e 0x1b0c38e85390a86 0x38435481070e56 0x41e1a28661055a) (w 0x8ce2bd8ab90e39 0x173c2e181bd04d9 0x43c28442bf84ba 0xe7c2ad8bc308f2)))) (q (q (q (w 0x30c15f866d04ba 0xd7617c82f5017a 0xcec41883a906a9 0x13dc23b8777009a) (w 0x141c28483230ab6 0x9b40ac810f1786 0x19b41ae85c71072 0x30c3c382bf0be2)) (q (w 0x97407086a9017a 0x1e643ce82f505f2 0x5243c342bf9522 0x97407086a902b2) (w 0x44428441498f3a 0x156c5e1847903fa 0xbe407086a90292 0x16fc548879d05ea))) (q (q (w 0x170c33685b90fea 0x91412e82bf04de 0x11e404081fc8223 0x20c41bf870e8103) (w 0x38435483fb07ea 0x440e241498f3a 0x52428380ff022a 0x5740408bc30b16)) (q (w 0x1e7417a82f90222 0x16fc2a88a910f32 0x170c33685c10afe 0x91412e82bf04de) (w 0x36409a40119572 0x2924224852513e6 0x624284879b08de 0x2e458e80f90212))))) (q (q (q (q (w 0x19b43c3839f0022 0x16e42e085c30fea 0x2a443cc82bf04de 0x14dc55c87a50f42) (w 0xbcc1a2825d0cc2 0x41c11982fb0306 0x26b2008c2ad054a 0x1a6c040c70f0836)) (q (w 0x2a443d9813f0173 0x1e9c3ed85430faa 0xbec0c182330022 0xd1415282ad020e) (w 0x106c551842e8023 0x79207fc70f01f3 0x292c2378ae703c2 0xbcc18c85db0fee))) (q (q (w 0x1d44122875f09ea 0x27a083c7151522 0x2a443a880ff065e 0x41c38a875d0eb2) (w 0x1d3c29c85430eb2 0xa9415680110eba 0x461a286610556 0x19b455a84271161)) (q (w 0x41e2dc85c3100a 0x15440df81570891 0xbfc0c68c328213 0x116402181aa8223) (w 0x8540e2411588b6 0x5260af805911e2 0x2b9a0c1c62913cd 0x18420f2c4490412)))) (q (q (q (w 0xf8a0fec47908e2 0x305a119ca2312a6 0x2cd20c7c18f0682 0x285a15fc2d7059a) (w 0x1dc39942ff9786 0x1c432743558d0e 0x28b4345407180ee 0x1c607b8a6900e2)) (q (w 0xd765de8043174d 0x13221d6c2db17bd 0x7e44184469929e 0x91426881bf06da) (w 0x12061f9836483f3 0x1264255851d0bfd 0xbec27a87c28913 0x12c61d889ba8927))) (q (q (w 0x2d9a264c2c904f1 0x2d1226ec4f909ee 0x9143e7452194de 0x18e445c80508a47) (w 0x149612e887a80a3 0x97416a81070f6d 0x11241908494820f 0x20643868a910df6)) (q (w 0x282c382815303c6 0x6c403a825a8acf 0x54c00581e303a2 0x1bea0e8c1e902aa) (w 0x78c27f8a911702 0x166a12dc70502a6 0xb601680b5002e 0x225c13781b5042a)))))) (q (q (q (q (q (w 0x173c2e183190ee6 0x2ca4244867b0bc2 0x2c00482fb04ba 0x1bf416a84f50dd6) (w 0x9ea0dacabd0dee 0x15ce0a984898556 0x15fe5b08a091041 0x2fc5bd82d51611)) (q (w 0x310437b8237081e 0x15fc37082ad187a 0x26fa05fc6eb05f6 0x2430b82a5013e) (w 0x41c386458b8016 0x1bbc29e86f70bea 0x2c00484f309da 0x17d40fa8b60820f))) (q (q (w 0x2405f8107055a 0x1c442c582fb0016 0x2c2b986430de6 0x1c3205fca0b0012) (w 0x1c1c3888cc9036a 0x1bf40aa870908b6 0x15cc32180bf0b16 0x2fe004800b0e12)) (q (w 0x55422d84d309d5 0x1bda083c1530892 0x1c4412e818915c6 0x282c30b85f50a86) (w 0x24480890b09d6 0x121438682d50016 0x41c30d81530892 0x15cc32180bf0df6)))) (q (q (q (w 0x2fe004800b0e12 0x112c083c2ad03a1 0x2fc384858b0502 0x18dc33d87fa836b) (w 0x6245b085cb0b9e 0x162c17d81b50bea 0x2c2b986430936 0x1c2405f87050012)) (q (w 0x74616a8318836b 0x2cac0fac4070fb9 0x115424c81d10e1a 0x17642b385fb0672) (w 0x17343fa8637114e 0x17fc3798b610b96 0x1c242b98643036a 0x2c00482450312))) (q (q (w 0x12fa2c5c0bf0e0a 0x28d447344bf8a62 0x6fc1d6815d0b5a 0x1bfc375859d0b72) (w 0xbd417c818904ba 0x7d4296458d8672 0x1fbc42284550932 0xfdc4b141f58672)) (q (w 0x10240298b670fbe 0x1bdc1d987dd117e 0x114c29c849d09c6 0x21140fa8b1d08aa) (w 0xce42c687f50fde 0x12fc38685670bf6 0x162c17982f905ea 0x1bac0f48189048a))))) (q (q (q (q (w 0x112c05f87050dfe 0x190c0da85ff0de6 0x2435087090ae6 0x41c37041f58016) (w 0x112c05f828103ea 0x185a083c7090d42 0x6d42ff810710c2 0x1a84004800b0e12)) (q (w 0x2c4c1568842820f 0x302a0dac1550016 0x7a40aa84eb0a62 0x6d42fa825b0e1a) (w 0x190c05f81070dfa 0x2435087090ae6 0x2c58941078016 0xdc42d541b582aa))) (q (q (w 0x96e122849283eb 0x27f4289848d029d 0xe161c28830829f 0x114e078869f0561) (w 0x20145b18a4d1501 0x12540a98918897f 0x54e0a981e30892 0x16fa0f1c3f31431)) (q (w 0x41a2b3c5b9194a 0x2ae44984573828a 0x130c2c5c45d08b6 0x15cc37b81e902aa) (w 0x16365ed86e483d3 0x24fc2c8cab90e21 0x17d430b82450312 0x1bdc2c682a9053e)))) (q (q (q (w 0x240f4861b0ae6 0x1636133870d0016 0x126c27a8c110999 0xbcc4fc459788e2) (w 0xa8c56c8191100a 0x85412080310cc6 0x165c40889510c2e 0x126c27a8b8f104e)) (q (w 0x186c37f86eb0622 0x2a4437082d503d2 0x1bdc2c8800b0012 0x1c342c686430ae6) (w 0x1bea0f4c00b0012 0x54426181e902a6 0x2441d85730dee 0x20a428a41538016))) (q (q (w 0x116411784c083d3 0x54c006422f88ba 0x16360a286228ae7 0x40a2c8c2071265) (w 0x2ee42d741038836 0x374309459b9722 0x154e05d855281bb 0x1b8c21b83c906d1)) (q (w 0x160a2e0c5390793 0x23d43db45e380c2 0x2f522fdc8390fee 0x141a308c8390fee) (w 0xf444e8461b89c6 0x168c3a34631878a 0x1c4465f8b528cdf 0x1f6440787468d3f))))))) (q (q (q (q (q (q (w 0x9d427887d88d43 0x1efc440878484eb 0x1bae46984ea8d83 0x19bc377c1450d7d) (w 0x18c43b046f38fb2 0x1a6c090898f0e1e 0x1bf609d81430dba 0x1bfe0c484391185)) (q (w 0x9d437986fd0f4d 0x1d1c33786bf0d42 0xb5443a42758fb2 0x14fc3ea87db048a) (w 0x2704217466f8a86 0x38c3ff87970d43 0x20e43f788b904e6 0x7142cf859d0b4a))) (q (q (w 0x1f543ed824505aa 0x13ac02c85430a7e 0x5f2379c72d02ae 0x1bcc3c283230046) (w 0x1912379c2670d7e 0x1bbc3d346458312 0x2a2379c7d90de6 0x3da1cac0b3072a)) (q (w 0x9140df46fd8036 0xb4c09086dc8e0f 0x6fc2cf8839112e 0x1cb40c487d5048a) (w 0x32437880ee8e17 0x16fc3fa85510512 0x234c16a88970b72 0x1cb40c4870b0986)))) (q (q (q (w 0x313438746f184ba 0x1efc618828d054a 0x81c10484eb0de2 0x99c0ab817d02f2) (w 0x5f627882a50ebe 0x1bc60c4833911cd 0x5f2385ca910fb5 0x2c1c337417d8046)) (q (w 0x55c01184eb1862 0x9740be87a70e5a 0x1bf442d80f082fb 0x742337c75f054a) (w 0x5f4337470d848a 0x3c20bec7d90de6 0x1f6415686fd1862 0x274c2ff466f82fa))) (q (q (w 0x1041e8890e8de7 0x11742c58b130296 0x1e9c1a88b570f7e 0x2c42178797025e) (w 0x18c43d383230f0a 0x13c40e381cf039a 0x5fc3af88970b72 0x1f6c37982d50d3e)) (q (w 0x1a6c2a1853f0046 0x4ec0a187a70dba 0x4be1338157028a 0x19ac13684e512a1) (w 0x2a24317862d0b86 0x26443af417f88e2 0x1f6409784ea839b 0x9d433786bf02fa))))) (q (q (q (q (w 0x5f66388a1c825f 0x73e08d82c30241 0x6dc13ac5bb01dd 0x62442541b7808e) (w 0x2eea161c43910ae 0x25443c85850446 0x3dc00e800c8b0b 0x200c21845bb94d2)) (q (w 0x21c2337c5431876 0x1a7e24d81891696 0x1a7c379c3ef09e1 0x19ec2e786750c6a) (w 0x14fc3a282fb16c6 0x150c3a085390e8e 0x2404397469f89d6 0x45234fc69f0dfb))) (q (q (w 0x11241cc849503c2 0x10419389f3069e 0x104321832d02fa 0x2404485854302fa) (w 0x13ac29f869f0e76 0xd7c48d834e865b 0x242c077895f143a 0xd7e34f873b1202)) (q (w 0xfb40fc432d865a 0x193433d890d156a 0x172c2e787f70aa2 0x11c427a828b0b8e) (w 0x12842518493059a 0x7e617d824510aa 0x3240fc818108b5 0x215416484990032)))) (q (q (q (w 0xbec12287450926 0x1d04389853f068a 0x13ac278872f0e8e 0x240455c8abd1216) (w 0xcb439c873d0e62 0x7e603780f68033 0x26821a2ca851379 0x21bc17d83450cde)) (q (w 0xcb439c80e107de 0x1d1c27a80190e76 0x62437e466f9572 0x150c3a0831112e6) (w 0xcb6196873909e6 0x268419681f90e25 0x1d1c33784f30a86 0x6600c873b1572))) (q (q (w 0x640fcc1510e89 0xcb629c8c9c8033 0xd7a337c3111395 0xd3a00cc0191986) (w 0x5f41468399064a 0x242c00c87371202 0x1d021afccc3000e 0x20643a2469f9472)) (q (w 0x6244e683448dfb 0xd164de863b0b9e 0x1ccc3a2853f0145 0x2022051c6a51066) (w 0x28e05187330dca 0x1b9617d8189118d 0x1a92392c1450d49 0x1d860d983ef171a)))))) (q (q (q (q (q (w 0x1bf43a389850d3d 0x2d0a34fc0a30e8a 0x21bc17d8741048a 0x13ac07084990a7a) (w 0x1a7c39d8013051a 0x1d1c20780a30e26 0x28e27887450dfa 0x28c15187610e5d)) (q (w 0x1cd437e874709e2 0x1a7e17d872e8147 0x1bf62e786351199 0x1d8651c853f0885) (w 0x1cda3e1c24914fd 0x1b12051c0a303f2 0x50c34341f98276 0x187e30f84288d8b))) (q (q (w 0x147433d86fd0ce9 0x8fe11f84d08dfb 0x7223b5c40f0ed5 0x72622c845b0086) (w 0x88208cc1010231 0x2ae43a3422180ee 0x1ffe05187428fbf 0x205e1648b7f1349)) (q (w 0x1ffa3fec7fd157d 0x1742c1482989fe 0x212e2998a269087 0x149a0c1c1830c91) (w 0x149e2958af50462 0x126c37e84e31275 0x1fdc467485b85f6 0x132c32488618c52)))) (q (q (q (w 0x60c266487588e2 0xab435e487b8936 0xdc42e848838e56 0x141428384151722) (w 0x19b45998a230a3a 0x13d42dc85c3100a 0x154e0608552915f 0x230e1608201169d)) (q (w 0x9c21e6c3cd0bc5 0x16fc3b980d7016a 0x178e17d825d0b96 0x283a463ccbb06d1) (w 0x1002466c34f072e 0x29e21b1c40506c6 0x83413e44018692 0x6d2106c1750892))) (q (q (w 0x12b438741b58646 0x116c0d482d0880b 0x15cc30748cf836a 0x24c410683028c1f) (w 0x117402087ab0532 0x233c0da82d10352 0x1c120dac8cf080a 0xb9c13e415382a6)) (q (w 0x50c34a430382ea 0x1c6c5d687908e0b 0x234625b8368919f 0x23c604c83c50159) (w 0x108247ac5391211 0x2f642ad48f786ce 0x2ac429749119386 0x87c511491789c6))))) (q (q (q (q (w 0x40409b421f8fce 0x2fe05f81529233 0x2e3a196c4190659 0x14c448446558caa) (w 0x24ce2528c2a9237 0x1bb249bc1531475 0x1ec1b046ed86da 0x73c10381209293)) (q (w 0x2d440e74207904a 0x97462d48258876 0x784178494f819e 0x13dc1f6850685e3) (w 0x258648586b292a7 0x24324bfc2e90241 0xbec4dc490d89ea 0xf3604483cc931f))) (q (q (w 0x1cca4dcc3d106d1 0x19bc3a849bb8b46 0x284a337c75d0ebe 0x51464049bd87b6) (w 0x273645b8794937f 0x33c2e688a71381 0x270635e8745139a 0x1ff24e6c2fb16d1)) (q (w 0x18ec31b85cf0cee 0x79c21747fd85f6 0x27040a1869913c3 0x1d743ca82ad0552) (w 0x1cac27888830546 0x27a655c87da9383 0x32bc33049c19382 0x91418b46618592)))) (q (q (q (w 0xbec4e08abd0fa6 0xca43d849f184ba 0xaac3a2866113e2 0x1f6c20d836909e2) (w 0x2b5c0574661883a 0x2b7c09081290592 0x1a6436d83d10112 0x106c0a1813b06d2)) (q (w 0x198435e8af30bb2 0x101c20e87db05f6 0x27c629c84308cc3 0x13aa4fcc6611581) (w 0x1ef24fec4230022 0x112422c87b10afe 0xda4412838f0726 0x10bc21883730a86))) (q (q (w 0xaac3a289fd040e 0xbec33089c10366 0xa2c0028ac68aff 0x173c2c385a71386) (w 0x33c1ad813b0be2 0x1f4c12289f900b2 0x1af41578267157a 0x27040d987710afe)) (q (w 0x2bda002c2fb0502 0x14278457f92be 0x216c2378108800b 0xaca084c189048a) (w 0x1e0c3de885b858a 0x1e543d8800516d6 0x1d1441282070892 0xa9415580110eba)))))))) (q (q (q (q (q (q (q (w 0x150c3ed824509e2 0x108c2758539069a 0x1e0a4fcc9c10366 0x172a002c00510b6) (w 0x263c14587b10212 0x33c00287bd0312 0xbec4fc86bd1382 0x2af43e940058f2a)) (q (w 0x263e1a684ea8fa7 0x10c2002c423000a 0x1f6c3ca85390cc2 0x126c1a24005800a) (w 0x23240118a6a868b 0x1d740d98661853e 0x1f6a4fec9c1000a 0x13141c08ab9152a))) (q (q (w 0x19641ad88c50abe 0x22e43298795177e 0x16942d38629100a 0x3045ad859f0b3a) (w 0x9144fe87450176 0x1af402c87710f92 0x1e0c4e087b113f2 0x1b8c4dc43818fa6)) (q (w 0x50c34c84c5886e 0x1e522d2c9f90d7a 0x139415d83130a3e 0x2d345d7827308e6) (w 0x167441c8657100a 0x1f240af8b5b0b3e 0x27e435e80590ee2 0x28a15dc9c1048a)))) (q (q (q (w 0x14e43ed82bb11d6 0x1d743d887830b4a 0x169215dc381000a 0xaee21182bb069a) (w 0x25c420389c50d31 0x162a1a6c339071a 0x24f21c0c7ab0352 0xbcc2178851074a)) (q (w 0x126c1c6834d080e 0x1642fe83810f7a 0x1e0c4e082450986 0x1d7461a89f90d7a) (w 0xaec19789e9000a 0xa7c56d40058f2a 0xd3629c892e8577 0x162118005131d))) (q (q (w 0xc9446383cd0bf9 0x27e435e813b0db6 0x1af40a18699000a 0x1cfc265400593f2) (w 0xd3c02088788703 0x24c41cc809b0462 0x11ce1a78a1c8137 0x157a28fc4ab0519)) (q (w 0x250c613455f82ba 0x1742fe45a581e2 0xaac3eb45fd80d2 0xccc55245a58b4a) (w 0x26ca32bc3e706d2 0xd8232cc2e9063e 0x282c3a14771868e 0x22e61ea8aa08fa7))))) (q (q (q (q (w 0x125e107837d092d 0x2a322bec5b50af9 0x4ec352492f8a76 0x142c362493d8032) (w 0x20a43a285970e76 0x26841a489ce8a17 0xdac1b449718932 0x17944868b3307fe)) (q (w 0x191c5c887f7100a 0x25c45b788550c92 0xc8c39c850b05ae 0x1cf419286431976) (w 0x150c3a082450846 0x1d144c8871309d6 0x1cd400c86a51052 0x24f43a18ab90e8e))) (q (q (w 0x2cdc5d443ff8e86 0x116a166c2cd05ee 0x1cec5b78499136e 0x19ac2cb85a70c9a) (w 0x1d9c0ad82d70cda 0x4ac46c42d789ea 0xb2440b811f0c86 0xf8c01781948a17)) (q (w 0x169c3f7892307ca 0x142c4ed866d0cc6 0x200c3cf80890e5e 0xdb4343842f166a) (w 0x1cc459c8979074a 0x1d0c00c86a50e76 0x128c2d685990e6a 0x91416682d70e7a)))) (q (q (q (w 0x652017c7ff08e2 0x16643cf83e5019a 0x301c19d81948b2f 0x165c28c82bf1222) (w 0x15ac027892313b6 0x173c2d387f70fde 0x194c32486470c96 0x16bc2d68599005e)) (q (w 0xb5c398873d0946 0x1ffc2388245059a 0x1d0c00c86a50e6a 0x1fdc18989da805f) (w 0xbc5b788550c92 0xaba017c7ff048a 0xbc39984f107fe 0xbe3a181b30032))) (q (q (w 0x65627f84c311d9 0x6401781f90d49 0x1ffc3a38743032a 0xc7c468828c805f) (w 0x3bc02389b08627 0x192c392856b06be 0xc4c39983b309a2 0xc4e12287ff08e2)) (q (w 0xbc1898ab90e6d 0x1d0a017c7430e76 0x31c5cd43139572 0x15e42038aff0ab6) (w 0x13c60185af085e 0x161c2d387ef0c9a 0xe9433686630cd6 0xb344b2890d0e6a)))))) (q (q (q (q (q (w 0x4ec189874705ae 0x1cc439e80190d4a 0x1d0c12287ff08e2 0xb361a48a1a818f) (w 0xe941d982b30e65 0x138c314843e85af 0xb5c26889630c92 0x11c401780c70e6e)) (q (w 0xbe39d82450ffe 0x31e397886f0441 0x3d448280410c1d 0x584015805a8083) (w 0x62437f89c70386 0xd942b780c70872 0x169c422866b03c6 0x279c31786270c5a))) (q (q (w 0xec41d986870e66 0x1cf459c8a5f0756 0x914070802f0e62 0x11c43a180190e6e) (w 0x1ffc23881830ffe 0x16e392802b805e 0x31e24f818508a1 0xbc3ff847110f5)) (q (w 0xadc3ef802f848a 0x16c39b81b30056 0x16c528874280b7 0x1a94419802f0e8e) (w 0x163c51e402f8056 0x200a02dc471075e 0x38444441619876 0x78e203879e8307)))) (q (q (q (w 0x1a1c55c874713c2 0x1cbc0a287370286 0xb5e19586428443 0xe3439d850b0631) (w 0xf340578733046e 0x19ec2f082d7012a 0x1d1c1e880890fce 0x8840518ab91006)) (q (w 0x1a1a110c6c5080e 0x7e4110814313c2 0x168416381c283f3 0x1a920e1c0590ad6) (w 0x1d1a0fcc01903f2 0x2ae44c882218d3e 0x2ae411042c783f2 0x794019422187fe))) (q (q (w 0x1a1c1d2844903fe 0x13344eb84cf08de 0x1c4c0178739048a 0x1a1c20389e08067) (w 0x643528a7f071a 0xb5e1638713048a 0xb5c110c2210e65 0xb5e3ef873b03f2)) (q (w 0xa3c1a78367121d 0x126422c845b0352 0xd440e1864b0066 0x1c4c12280190d4a) (w 0x1a940c182f30442 0x1c4c16b84f10032 0x252a00cc1f9058e 0x150c0b0403384aa))))) (q (q (q (q (w 0x150c21880190e82 0x6639a80190e82 0x20ca0b0c37b0155 0x3241f541838032) (w 0xf641b080ef0666 0x19d430181470d0e 0x1cbc3a3840f156e 0xbc3a089010fa6)) (q (w 0x1a9439a80190e6e 0x28c19187390306 0xbc4858712805f 0x28e02381830d4a) (w 0x60c35283ef10c9 0x60c43286a483f3 0x139c40d89c68443 0x1cec4cf82c78de2))) (q (q (w 0x21bc07780c906be 0x28c39981f90442 0x60c3528735008e 0x1cec4cf8b988147) (w 0x28c39a80190e6e 0x60c43786a507de 0x257c50e41f986a2 0x15ac4d8422196b2)) (q (w 0xa3424c8b450c96 0x28c00c873703f2 0x60c35283ef048a 0x28c19187328147) (w 0x1a941f7802b0e72 0x51c1aa402b8306 0x60c35280190e6e 0x1a941f78733005e)))) (q (q (q (w 0x282c3a0402f8306 0xd7c077402b8056 0xac3a38bd10e76 0xfbc39a80190e6e) (w 0xbc0c1886f0d4a 0x1a402e86428057 0x6439b81470d0e 0x13c401581830d4a)) (q (w 0x2aec0e1864a8033 0x9141d9828d0932 0xbe04386648057 0x28e27d83ed0459) (w 0x140a0c1c4991689 0x70e1fb842906de 0x2d9a0fcc479047d 0x643a1423f85f2))) (q (q (w 0xb5e4a1800c8033 0x61c00a83b3137d 0x19340df81c51672 0x57c2f185510c5a) (w 0xc5c5eb855d0ada 0x1e3417d824504ba 0x2d45a640158b8a 0x19ec2e785c3050e)) (q (w 0x2d14250873f0816 0x15b41658a21137e 0xbec12e831717ae 0x6fc0c381c50b8a) (w 0x22420dfc15f048a 0xc5da80d7103a 0x178c2a8864d037e 0x2f5c2ae815f0ec6))))))) (q (q (q (q (q (q (w 0xbec122825d062e 0xe00a85c50f1a 0x25c09b81171455 0x35e2558ba2802b) (w 0x3144e182f9172d 0x59c2ca85930af2 0x2bdc2fc41bf802e 0xaac3d74313864a)) (q (w 0x311c1008029039e 0x46c08081230152 0x17e43c4808316fe 0x1bec07780f715ee) (w 0x3642fc41238626 0xd5604c8acc8627 0x2241aa435f8262 0xdbe06f85f886ab))) (q (q (w 0x2a4a1d5c41f1599 0x1ecc1b787510192 0xd7c1aa81370756 0xd7e04481170106) (w 0x1e221b7c41b1599 0x4dc1b7879906be 0x4de08b808906aa 0x2c402e8b8d0d61)) (q (w 0x1e240068acd0722 0x25c37d836f0f32 0x10bc1e28acc86ab 0x1ac404481450f32) (w 0x25c1aa81330626 0xb043a8830f0f66 0x4dc5f583051186 0x22404386fb022e)))) (q (q (q (w 0x29c1d141178106 0xf143f480b0814f 0x4cc0a287988267 0xda418980350d62) (w 0x22404180970bf2 0x4de02e81228267 0x2c2053c039014d 0x8940538045071e)) (q (w 0x4cc09c822b0462 0x20c04485f906d2 0xdc11a4045812e 0x4ac0928585014a) (w 0xdbc1d5811d012e 0x22408b8acd073a 0x257404185f9008a 0x11608b80870df6))) (q (q (w 0x62052c9471251 0x19453140a79566 0x47627a865c822f 0x62092c01708d1) (w 0xd414b412b9346 0x158400c4035806e 0x8962d286bc8267 0xd3a118c3f716f9)) (q (w 0x23c4059822f07ae 0x6840e581430d12 0x314427585490b16 0x8145e5843b03c2) (w 0x13c4607816d0892 0x72c55c821c8397 0x1c3a0e5c4f118a2 0x71c22d845d0732))))) (q (q (q (q (w 0x4c3a641c789e2 0xaa415681c71702 0xa320e3c1cb09e2 0x150c3a781cb880a) (w 0x1c3a0e3c4eb038e 0x384157423586ce 0xc3e642870e8583 0xa3420284eb0a92)) (q (w 0x11221a7c74f0627 0xabc0088825040e 0xd3c211854306ab 0xd3e0e384f109d6) (w 0x27420d817d1141 0x185c1b4834b11d2 0x1d3c29c8329065e 0x99c43784eb0056))) (q (q (w 0x1d2c0e3871509e2 0x2761a787590646 0x21bc04e85430439 0x13ac278834f04ce) (w 0x7444098a4a813b 0x26c2bf8a1c869f 0x71c14686a70646 0x13ac29f874f0a7a)) (q (w 0x1d2c015809d1032 0x14fc3ac874f0646 0x71c38a809d0a7a 0x724270409b89d6) (w 0x71e0a286bc813b 0xac38d435f9202 0xe76197860e8057 0x2b9a189c4230625)))) (q (q (q (w 0xac3ba43a3892a 0x4c35687911322 0x240419181b50626 0xae1898a390136) (w 0x7844988a790739 0x6d429f83a30627 0x4c2a443a389d6 0xde41d143ab8f0e)) (q (w 0xe8c1898ae68747 0x6d448084eb0756 0xc4e2728a4a836b 0x1e1a0dac30f0369) (w 0xe72187c0130a7e 0x6d60da845b0352 0x6d21cec0050f49 0x18920dac09b0056))) (q (q (w 0x1bdc5f588d9065e 0x29e41a583688747 0x112401183290c4a 0x6d455e83a3090e) (w 0x26c4c8802b0136 0x26e5bf85728057 0x1a9a0dac90b0d4d 0x1d3c48583a3828a)) (q (w 0x8400643ab9322 0x2c6403c83d70166 0x12e0258cca878b 0xf942038ac106b5) (w 0x1d3402580e701c6 0x1d542f9874b184a 0x7221adc0190ea2 0xf140a583611262)))))) (q (q (q (q (q (w 0x1a241ad807907ae 0x1fbc2b5864d0286 0x19a433585870b86 0xb54525866d0cc6) (w 0x643ae84f508e2 0xaa4628853f0ebe 0x54c27884eb1572 0x26443ac802b0ea2)) (q (w 0x28144ed41c98756 0x2ae4424875f0592 0x1d44238813b0d8e 0xeae09d86c686b7) (w 0xb040a2835b0e9d 0x23144aa84cc8583 0x169c2b5864d1246 0x254433686690cd6))) (q (q (w 0x11c438a88490592 0xac12283ab0ea2 0xb0427182af0e2a 0xac3ac80e10392) (w 0xd6e19285728583 0x1d2c0a2885b0e9d 0x54410e42c18582 0xa210ec2c10eba)) (q (w 0x2a443ae81531012 0x1d440e487150eb2 0x1a9c437874d0056 0x23ac10ec4f1043a) (w 0xeae48086a28583 0x87416080191522 0x240410e43c58392 0xf1601583c50d62)))) (q (q (q (w 0x1c62189c31304dd 0x156c025802506b6 0x1c5c391859b043e 0x9cc0b28baf1522) (w 0xb54137825f04c2 0x1c64612804a843f 0x87c203842f07ae 0x1c5c391847105aa)) (q (w 0x2ae4396404b9522 0x1a1438d804b043f 0x170c402864d0286 0x19b4331866b0b0e) (w 0x276c10f404b9522 0x12e54882d50096 0x1f9c1f28c0d1721 0x58c0f3842f080e))) (q (q (w 0x1fbc38b872317c6 0x19a43158663100a 0xb544ed81430d0a 0x1c6c55c872d1522) (w 0x2a4402580c10176 0x257c49b845a8097 0x37c46c87ab0602 0xdbc21741a98352)) (q (w 0x6a42fc832b03ce 0x12c0a186911572 0xf1410e81c90056 0x12c33080188097) (w 0x12e0e4821d0056 0x1b420d4c13b0d85 0x6409d821f9522 0xf140e4802b0352))))) (q (q (q (q (w 0x12025c2c10096 0x12e02582c182a2 0xdbe20083250c1d 0x22c405189eb0b55) (w 0x18b433683870c7a 0x170c3f788050aa2 0x2be2051c5b90b7e 0x167c01381490c7a)) (q (w 0x9cc06080bb0cb6 0x1db43ea80a3059e 0x4ec16a815f0f82 0x1ae41a680590f22) (w 0x9e211844b1202 0x4fc051c1b90d29 0xdbc013877e8183 0x643938151000a))) (q (q (w 0x4ec35c40278f5a 0x12c47580268293 0x9e10e81c90056 0x1e82025c30912b5) (w 0x51435c434d828a 0x6e60a386950372 0x1ae21b7c0270f42 0x8741b782a5069a)) (q (w 0x4c35e436f804e 0x51435886ad1522 0x64152836f0056 0x7245ff821d053e) (w 0x143a1e2c21d054a 0x13c21e8c2c908de 0xbdc18b43c5878a 0x1e521f5c25f0596)))) (q (q (q (w 0x1a42b943ff9522 0x1a42200c0f714d2 0x51c342440b828e 0x18a43fb8b228853) (w 0x4c3c3445188e2 0x2a443d282a5053e 0x1c74278829f0032 0x9c1b783c50f32)) (q (w 0x9e01581c9043a 0x1a3c48081430d5d 0x322a0e4c77707b2 0xc94312421d80ee) (w 0x50c347436f859a 0x2404357836f078b 0x1d3c01387770392 0x6044ac88c48393))) (q (q (w 0x17a40af80590382 0x2404357865b0b3e 0x1e64014839d05aa 0xd4401587870e9e) (w 0x1c720e4c1b30392 0x7263a781c91322 0x7241ecc8eb0031 0xb7c09041c98e9e)) (q (w 0x9c55e81c888d3 0xe8e2d183a28393 0x11e60138a0b0ebd 0x8b40c0823d1155) (w 0x181433983870466 0x103c16a865b0b3e 0x130c225847909ea 0xac3a881c9004e))))))))) (q (q (q (q (q (q (q (q (w 0xe8c00c422d8e9a 0x1c52116c1c9045a 0x51411681b5836a 0x28e43ae422d8392) (w 0x722116c027045a 0x5143564233828a 0x8b21c3c1c9047b 0x24041c343a39322)) (q (w 0xd7c1164387845a 0x72401384eb0a7a 0xeae1d5822c86bf 0x2c3a23cc65b0ce5) (w 0x24043588479155e 0xe1c16a822d0056 0xe8c1d5835f0392 0x2404355402b8466))) (q (q (w 0x64475822c8393 0x50c346402b8056 0xe1e4af85fe86bf 0x8b411989010d7d) (w 0x9c27585370056 0xae1228b6e804f 0x8b612e82d504dd 0x1e4119c1430d35)) (q (w 0x1842ff43a38d7e 0x4f436e406d80da 0x197c4d782cc8757 0x51c3d342cd8e22) (w 0x8ba166c2cd0d36 0xd841668abd077a 0x1c44192800d0692 0x1940a186be859b)))) (q (q (q (w 0x1b434d83250bfe 0x257c0e94065859a 0x31dc195800d0342 0x4c4a7854909b2) (w 0x1c4440784eb0032 0x242c35f8797025e 0x741c3406d804e 0x1b6036872c8343)) (q (w 0x3bc25e805d0019 0x73c04c8a86859b 0x2dfc195802113a2 0x1a6c1668c3101d6) (w 0x13c40a081470dba 0xd263d386ef0e22 0xe8449c8259120d 0x6841db846f0976))) (q (q (w 0x115c22488e30e1e 0x28e401484eb11a6 0x1e5c097834909fe 0x1b40d980650f0a) (w 0x1b424486ee80db 0x10ba036c12f0f4e 0xccc34d86311616 0x1afc02c87f10286)) (q (w 0x9c14084890f2e 0x1cb40328785025e 0x9660368abd101e 0x6cc3d980290e15) (w 0x52c20d84c08693 0x316c1198631085e 0x242c0d086bf019e 0x643cb802704ba))))) (q (q (q (q (w 0x52e0368abd04b2 0xd24278835509d5 0x5443cb814b0e5a 0x2af43ea82590032) (w 0x9c140806d0846 0xcac1b4406580ca 0x12dc20f852e80db 0x147c48586b88297)) (q (w 0x8ec01f81be8343 0xa042f98241062a 0xcec1f441bf8b9e 0x13dc30f423381a6) (w 0xcac311425987e6 0xcee04481cf13a6 0xbcc19d814b15e1 0x50465581bf03a2))) (q (q (w 0x6cc22581470cfa 0x178413686b509fe 0x170c13782670342 0x1940a282d504ba) (w 0x10941f1414b804e 0xccc35884710a12 0x19f403c83610646 0xe941d983b90d56)) (q (w 0x12dc43a80488677 0x19b419d828d0932 0x6416a814b0c1a 0x51403281a1101e) (w 0x7f408e40498a2e 0xb5406980d10b86 0x643ab867b04ba 0x152441182fb156e)))) (q (q (q (w 0x108c01382810be6 0x103c0d984ff0986 0xfa024c04900ca 0x49208ec319042a) (w 0x1dcc136826f01a6 0x19d42e785c30c06 0x49655b83f90cf6 0x684032840f05f6)) (q (w 0x6416a802704ba 0x52e26186ad0552 0x6cc0a58a391105 0x68600986ac8297) (w 0x220c02482ad0d59 0x6cc0a586b90342 0x2afa024c2ad0552 0x604402845b0932))) (q (q (w 0x13d4458886d0cc6 0x43c0df826c8297 0x9742f085c30632 0xc7423b882c8343) (w 0x13a44ed8505156a 0x52c0d0866d0cf6 0x97414085f30896 0xb5417d810b09ea)) (q (w 0xe7403286ad0032 0x13ac29f85390d72 0x1ad402486af157a 0x6cc01382ad0552) (w 0x34c00b855a8093 0x9b41378bf51786 0x170c44e8289163a 0x97414085f30b9e)))))) (q (q (q (q (q (w 0x12602484f08297 0x2bc20d0c2fb0215 0x6fe371843706e6 0xb2416c88490d39) (w 0x6fc29c80650926 0x2a4400c8245004e 0x1a8c55e86b90d62 0x20545c041bf8092)) (q (w 0x45422d81e10302 0x20142d0851d0932 0x9c14085d90bba 0x1fb454f89ac822b) (w 0xb44387820d0696 0xb2416c869d0242 0xbec27a81150632 0x13c455c82af00ca))) (q (q (w 0x9140a886bd037e 0x9c1408abd0d72 0x1abc02486a3020e 0x9c17d8064822b) (w 0x88457b8472837f 0x321401382810646 0x1c7416a891d0f32 0x14dc3d08531073a)) (q (w 0x8562d1801883fb 0x6fc55c84eb03fa 0xe720dfc1150092 0x1e6454881fd9032) (w 0x6438e8a0b0f42 0x1122110c4f10556 0x19341368157123e 0xb542ed85df1072)))) (q (q (q (w 0x206424c839d03a2 0x6412e822108ae 0x1e8412284f10556 0x145c013871d1416) (w 0x74602481bf022a 0x9742ba4195832a 0x8e418b847e8443 0x1744320863f03b6)) (q (w 0x14741f683710716 0x22c40edc505156a 0x974110866d0cf6 0x17cc22585a30032) (w 0x1e740df81150502 0x13d401380490e3a 0x6560ca81d100ca 0x4540ca82d50429))) (q (q (w 0x1e1c2d1808e832b 0x4540e88195073a 0x74627e8318832b 0x19ec45889d903b5) (w 0x17cc27a82210cda 0x76e16a825d0502 0x76c11ccab900c9 0x5441ce80270896)) (q (w 0x1c9a144c1bf032a 0x1240ca8289157a 0x2b92144c115042a 0x2afc45684a1030e) (w 0x118c3fa8839156a 0x176c336867b016a 0x884598834f0bb2 0xa042f982450e1a))))) (q (q (q (q (w 0xb54085825d09ea 0x11241038010816b 0x276c237871f09d6 0x6416a84f51496) (w 0xb20c3c39d0556 0x1dcc456826d17fa 0x198c2e785c3100a 0x42c05a81870cda)) (q (w 0xaac00c825d05aa 0x17cc22584f509e2 0xe7414480270502 0x4540df819502a2) (w 0xb60ca82390092 0x221a05ac03708c1 0x124013828104ce 0x11242488af0822b))) (q (q (w 0x12dc25c826502ea 0x1a744028ab700ca 0x1aac5a281410c8e 0x9143568027020e) (w 0xa3424c80490d46 0xc8c08a8019005a 0xb421188ec822b 0x2a6c578418789fe)) (q (w 0x61e2618187063e 0x21220cac47110c1 0x2a4400c81950592 0xecc59c86491956) (w 0xb402486a30d56 0x4540c386b108e2 0x32ac0248848822b 0x12bc1464187805a)))) (q (q (q (w 0x1ae4083818705be 0x76c00c81410d3a 0x112c27f86a305f6 0x61e0138049005a) (w 0x61c0dfc14d00c9 0x61e08a86b9087a 0x61c35881cb0059 0x2ca08ac1150d72)) (q (w 0x2c44275807709b2 0x1240138281051a 0x8140ff4187805a 0x1dc2d180b3044e) (w 0x9c140828d1622 0x1b20e5c02d0092 0x1b4430789130132 0xbec0ed41ff8282))) (q (q (w 0x168c0328019040b 0x1c7c0ff84c31416 0xb402480270896 0x61c0e541ff89fe) (w 0x61e08a884303fe 0x168c0f284d30875 0xb4024828d09d6 0x72c022854e8397)) (q (w 0x45401684ff030e 0x134c4688548830f 0xa34211844909d6 0x201455b41cb805a) (w 0xb5413680650b72 0x5d400c88d104ba 0x55c016828d004e 0x7942d1817883cb))))))) (q (q (q (q (q (q (w 0x8d427f80490396 0xc9c58841e5822a 0xa0414681e5000e 0x102c0168049004e) (w 0xb20c3c02d030e 0x1a430741e5828e 0x1b4426181370246 0x794348802d0282)) (q (w 0x8841cf8c4a8247 0x97414085f30b9e 0x48e0918114826f 0x1eb41e383d31599) (w 0x61c0f286910246 0xa3426b84ea8247 0xc8c22241e5805a 0x48c146839303ca))) (q (q (w 0x48e0168423030e 0x5820c3c5a30229 0x313404a81cb088a 0x51c44b868d02ae) (w 0x257c06c86530b86 0xa043ba8b11168a 0x9c08a84ff0846 0xb43c4828d0932)) (q (w 0x9140c3801905aa 0x124091871b0f22 0x36609187890646 0x130c0a6820500c9) (w 0x36427f80270896 0x48c38d81870032 0xe443c740d98092 0x281c255892109c2)))) (q (q (q (w 0xc5c03282370a6e 0x36427f844b03b6 0x97426180490e36 0x192091c2d5004e) (w 0xb401382fb0a3e 0x5340918214829b 0x2a4410a4123822a 0x12438d81230f22)) (q (w 0x3da091c0d9022a 0x58621e80190d06 0x1240b08a910371 0x58606c8115005a) (w 0x61e53288950c1d 0x29a42fa80690851 0xb4024816101ee 0x41c4044161822a))) (q (q (w 0x34c5d98b8a8373 0xfc14382850cda 0x1344120823b062a 0xecc0ca85c70c92) (w 0x2a4439181b90e32 0xa042f9844b08e2 0x48c06c802d0092 0x6416a802704ba)) (q (w 0xfe08a81610556 0x227a0e5c8991495 0x16042df862d09c6 0x2f0c14341e585aa) (w 0xb341d380c90ba2 0x11f40f2850707e6 0x17cc3bf81cb08f6 0x57c3e0825d0502))))) (q (q (q (q (w 0x18b42f685b90fea 0x1a542e1866d0b7e 0x202416a8581028e 0x9c06c8123020e) (w 0x6401680490e4e 0x45401f81610556 0x4720b0c4c3007f 0x76c33d87230bc2)) (q (w 0xa042f98ab71652 0x112c0df82d509fe 0x3640168049004e 0x8540a681610246) (w 0x81201fc03f022a 0x5f462640d989fe 0x8d45788399022b 0xb414086b1051a))) (q (q (w 0x45208ec0270092 0xe6401380490502 0x1ec40148788822b 0xb408a828c8247) (w 0xfc0248122822b 0x48c08a870e8247 0x48e1908368822b 0x45608a81b90239)) (q (w 0x32434c85fd01dd 0x1a6208eca93028e 0x195a0a6c2cd028e 0x14bc5b982f3132e) (w 0xd9c25b841f0966 0x5340648c2700da 0x474032825d0502 0x169400c81070f2a)))) (q (q (q (w 0xb40138049007e 0x5362988526823b 0x14c403280030429 0xa438d879109d6) (w 0x124016811d1472 0xe08a843d004e 0x45421e80290d59 0xc01f86bd0092)) (q (w 0xda41c9828c8007 0xc016831f0566 0xb609d867e8007 0xdba01fc1450005) (w 0x50c347831f11fa 0xedc22c40498006 0x216c01f8048822b 0x1ddc56187868093))) (q (q (w 0x47619981450e3a 0x5864078003004e 0x203c01382811439 0x257c2c1416182c2) (w 0x1c08a833106f6 0x58400181430d1e 0x144a08ac003028a 0x7bc2a482e1088e)) (q (w 0x1014194820d11a2 0x45422c845d034e 0x4740b0800b09d6 0x4560018027101e) (w 0x2af40a9896d05a1 0x2a7c1c9842e823b 0x2ae408e822f08b2 0x45455e815305a2)))))) (q (q (q (q (q (w 0x17840e88704823b 0x58655f82fb0cf6 0x2b40bd827d0592 0x302c24c822903c2) (w 0x8bc01e804308b6 0x194001802712be 0xd9c1b9837b000e 0x13d408e8abd0662)) (q (w 0x203c0a8839d00ca 0x12400381150846 0xe4c22c40078032 0x78c217403d871e) (w 0x1e42021c003004e 0x10c38d878904b6 0xe7455e880f004e 0xf416480650846))) (q (q (w 0x8c195827d06d2 0x47455e80070c1e 0x64024811502a2 0xf61968114800f) (w 0x14e408e8c390859 0x1b408a841d022a 0x640248007007a 0xf6011827a800f)) (q (w 0x2c405582030121 0x1260a287868087 0x1a52048c1450eed 0x12845b340ad964e) (w 0xfc18784ea822b 0x1c133800301c2 0x5f60a2839c823b 0x4740dcc03f0739)))) (q (q (q (w 0x13d45868772837f 0x18b433681ca83a3 0xb5413685bf0b86 0x19b40718cb88397) (w 0x68616a81a083b7 0xbec4ed81db0215 0xc0138ab900ca 0x2af43c8800705aa)) (q (w 0x7ca0edc11d0f2a 0x1264085851d0176 0x2d740d984f505f6 0x184c1578065004a) (w 0x1e2419784f11572 0xb5455e879103b6 0x99c07082810be6 0x1e54001802704ba))) (q (q (w 0xc0248007023a 0x9c1408886804b 0x1c133800301c2 0x744263887c8217) (w 0x33c16a8b31116e 0xcac31241db89ea 0xda404481cf13a6 0x1a3c0328a49096e)) (q (w 0x4ec0a181db0d9e 0x474013800704ce 0x1920f1c003004a 0xfc0f18ab903b6) (w 0xc0128027000e 0x42e08e81b90216 0x9c0018b8d0049 0xb6c6008504823b))))) (q (q (q (q (w 0x78e55e879c8373 0x22c20f2c10b0f82 0x1fdc3208a4b06e2 0x171c20984150432) (w 0x2cc445b879f03a2 0x33c14085f305aa 0x42c0df81e509ea 0x9c0018007004a)) (q (w 0xe032811d0896 0x2ae43d040079416 0xc085803f000e 0xc32a877a8007) (w 0x62003cab90f0a 0x1d2c0038025901e 0x62003c77f1322 0xb644ed40278552))) (q (q (w 0xfe0e689910ea2 0x1eca032c07b0745 0x42e00187bf13aa 0x42c5bb89910ea5) (w 0x198c33488050c56 0x140038323007e 0xfe0018ab9080e 0xfc085c9910eb1)) (q (w 0x47640389da807f 0x1b7447589a516ee 0x1b1c36b86d30da2 0x2ae40018323007e) (w 0xfe0028007080e 0x1954369813b12c1 0x203c00280190006 0xe5c1b441bf807e)))) (q (q (q (w 0x1945e48361063e 0x140038ab9037e 0x22c4087826e800f 0x1fdc01282d904ba) (w 0x2ad433d86730b86 0xfc00387d50dae 0x1e00284071572 0x28541eb80791591)) (q (w 0x8dc0a1841b0d2a 0x10ac4a4403f8632 0x331415688ff0082 0x92020c77f0d72) (w 0x178401f806585aa 0x101c17d8ab50cf6 0x1dfc3ea80410216 0x1e00380051572))) (q (q (w 0x276c3a8841b0245 0x1d7c5bb86730fee 0xc27882a30ea6 0x1455c8007080e) (w 0x1064c8874a807f 0xfe0028065007e 0x279a032c11d1569 0x259a085c6690c56)) (q (w 0x9240e9869b0076 0x280201dc067046e 0x26a426684d106da 0x14245d984f70076) (w 0x58c1ad810b1496 0x1943df817f02ae 0xa042f9800308e2 0xc8c3d9403b85aa)))))))) (q (q (q (q (q (q (w 0xfc012803b00cb 0x2ae42038005000e 0x48e19187a88217 0x9401d810b0caa) (w 0x142038ab90006 0x9201dc03f000e 0xc3bd803f0caa 0x1455c803b0f0a)) (q (w 0x325445b4007800e 0x544003402585f6 0x2af43bf4007957a 0x64001877b0caa) (w 0x1e14151874b0552 0x14fc218403b9572 0xec085c39d007f 0x10201dc0070846))) (q (q (w 0x203c00c877503b6 0x264c00284ed0efe 0xee55c87850076 0xee01d890b0d55) (w 0x64278865518a1 0x42c0018961101e 0xea020c0070846 0x30bc35c410b922a)) (q (w 0xec00380410216 0x7544a081b0800f 0xab40018901025e 0x2ae400386bf00f6) (w 0x58c4a240078076 0x1c1a01dc24108ea 0xcc52340418312 0x42e20f83688067)))) (q (q (q (w 0x30120d8c2790031 0x2dfc2fa41bf883e 0x74e29c8ab2839b 0x151424d80030e41) (w 0x1c520eac72d0e4e 0x76e06480cf0576 0xb320f2c537170d 0x51c342806d14a6)) (q (w 0xd9c37081450d46 0x7fe470801883e7 0x80e00c85371565 0x1a8c1f78a6905ad) (w 0x81600c86e1028a 0x2a2106c2a514b9 0x17d400e802105de 0x1f1c10281cd04ce))) (q (q (w 0x51435181410d86 0x1a1404c81470d0a 0x860f98369028e 0xfbc078894314a5) (w 0x83c28941cd8032 0x7ce09082cd0fda 0x62102c2e50031 0x5a400c417382e6)) (q (w 0x83e155801882d3 0x62113c27b0031 0xa7c00c42298fc6 0x8d613e8018845f) (w 0x6211bc27f0031 0xa9c00c42398fca 0x5be0b780188483 0x6212dc29b0031))))) (q (q (q (q (w 0x5c400c426d853a 0x5d60ba801882e3 0xaba13cc267056d 0x99c158427b84ce) (w 0x5e6133817884fb 0x6213fc2e90031 0x9dc00c428985ce 0xa3656d801884ef)) (q (w 0x6214dc83f0031 0x232400c429d85be 0xa9e4c58018853f 0x62154c8db0031) (w 0x5dc00c42ab9126 0xabe341801882ef 0x62158ca330031 0x2b7400c42b38c16))) (q (q (w 0xaee41a8018856f 0x62168cbb10031 0x2f1400c426584ca 0xb7e660801885af) (w 0x62047c267011d 0x132400c42e197e2 0xb9e48d801885cb 0x4a174c9090031)) (q (w 0x32c400c401384ce 0xc3e133845285df 0x620e7c267039d 0x99c103431791ea) (w 0xc0e1818018840f 0x62133c2671049 0x169400c431d92fe 0xc9e32c80188643)))) (q (q (q (w 0x62196c9430031 0x89400c433b96ea 0xd2e2238018844b 0x6201ec03d0031) (w 0x76c00c41d383a6 0x66234801883b7 0x184a1a7c15904e5 0x13ac3c9435581be)) (q (w 0xe1e3c9853f06df 0xe2e14e892b04c9 0x5fe16d816302fd 0xc4e41c87f70625) (w 0xe463078abd1075 0x7da089c11306c5 0xbec1a241f782b2 0x150c1ff8790868b))) (q (q (w 0x62459443638a7e 0x1d34480823c8727 0xe5e3c9871b0726 0xe5c3c580030f25) (w 0xe6615680f6872f 0xb2416a85150f29 0x211c2b3846f0b02 0xa94107874d06c6)) (q (w 0x1c6c001878b01ee 0x97413a43638732 0xe8610780f684eb 0x150c3cb81090f21) (w 0x13ac001878b0a72 0x1d340c482750b96 0xe6438d80030f16 0x322c1b187890742)))))) (q (q (q (q (w 0x4745b14109803a 0x13945278b92823b 0xd8e17d82758dfa 0x172c37e86371725) (w 0xe6617d88ad0936 0xe860c482fb0df9 0xa4a1d1c2d50519 0xe8c3e7829385e6)) (q (w 0xe843a680dd054a 0x1e4427a82450936 0x14e42a187950f2e 0x1e2c38d84eb0a7e) (w 0x242c3c981090006 0x2f8434640dd8f26 0xab406e8787028e 0x14f405341098f26))) (q (q (w 0xe9e48087928747 0x1e4c3cb853106dd 0xe6451c879086df 0xe9c3a6818906de) (w 0x1c6c3c980030f16 0x7943c9436f8212 0xede2b3858083cb 0xffc3c881e50e9a)) (q (w 0x1e4c001878b0f12 0xe5c3cb82d50e36 0x3743c3836f0f2a 0x282c3cb41e58212) (w 0x1e1c1b78795072e 0xe5e3c9810901ba 0x167c46781b70081 0x42438d81890b8e)))) (q (q (q (w 0x1e443c980030f16 0x2b8419e88be8773 0x91445d8189036e 0x11c42c80ee836f) (w 0x6dc2e58551119e 0x2b1444b83ad065e 0xc8c3ba83b91072 0x3743c387630f1a)) (q (w 0x7941b7879505aa 0x1e4c001878b0312 0x1c6c1cb879104ba 0xe9c3a640dd8212) (w 0x3763c9821501ba 0x1a5a084cb850f45 0x31c33341b7828e 0x9bc0ac815d09ce))) (q (q (w 0x6dc3d140c784e6 0x5ce0b9823483cb 0x27ea19ec1750469 0x240a1b7c2b70106) (w 0x13d42e188af0cda 0x112443a871e872f 0x130c27f8267040e 0x1c8424d83d9074a)) (w 0x1ca40d4842f0006 0x353 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,2040039),(2,138555177050236),(3,1121520013615366168),(8,77682782190751096599945312),(9,1139537709519003701),(10,596754201993243226928542097553),(12,783715406141554740),(16,138549740183592),(18,314470925933343368480150691865),(19,136901614182452),(20,1139536063473451095),(21,13577366650333441073193),(22,85771570847760),(23,8892267487368790024334),(25,72845455315074671814230149),(26,855785096552194183),(29,4169459613248996679725),(30,12349120564),(31,139104932864222),(32,10920981455022487576612),(33,62871669594184056575164548),(34,1026907036435193956),(36,15033090073),(37,1148544910922014895),(39,10920927381589449711621),(40,1616832403098247173),(42,1117002668414541833),(45,37783101282035263670394928),(50,139651466641508),(54,1687685),(56,101165338001424),(64,15369773201),(71,9372085527150213128245),(72,123158724673561),(73,16644276376),(77,846763051340316785),(78,77380144857963514052419766),(79,84122774044726),(81,1080965075907248144),(82,115465624213973144219402310),(83,140754199715892),(86,8855337954478413062225),(90,1071983718195863687),(92,1144040214534012944),(95,1335449),(96,1080965075907248157),(99,487335527000796358573901588477979243216902),(107,9408924972110761935031),(108,38388006963242140734758953),(110,1253462),(116,1040445326665048230),(124,123708951216278),(125,1540300897656692758),(127,125909182431382),(129,1013423726082072711),(131,1335320),(132,16644833436),(133,17114587340),(134,1441185968840482837),(136,38387896273771052065546287),(137,1567320846489067581),(138,2576175538829833561149505236582446),(139,110513267875975),(140,103366643654796),(142,38388006967746293205024828),(145,126457326911588),(146,172884213550897369327930348304761845334040),(149,100616656429108),(151,17047003262),(153,100616186830900),(155,71946615422696261450314445896686911492),(164,131951596797981),(165,1072088114281993254781722206246),(166,1148557009912316066),(167,1148557006959247517),(168,16980582625),(169,1966243),(176,4868194296255616318140710635626521),(179,10773348923201055662084),(180,95119098552372),(183,92919806599220),(184,125905424130100),(185,103365703934004),(186,125905692565556),(187,125906430500916),(188,774711505958502453),(189,1026915284316102788),(190,138555176222745),(191,4612194981816908029997),(193,13577880060690088665136),(195,131953744617617),(199,463918594066161671),(200,262460819745340580137078677510),(201,1657456611449118793),(202,1878069771674361916),(207,1033125766064871882756),(208,4686036006801745813524),(209,563008784071827497),(212,37389040529519603545162691700668563481),(213,819750800968704134),(214,1035927981531660455),(215,1035923583082487942),(216,12617973812),(218,1121496366397587480),(219,16644178017),(220,114859316620756203868667949),(222,421967749017621098016838501415330152333316),(223,1148531717184864401),(225,114860939934234693262360653),(227,138548666663009),(228,1121506270659543064),(229,4612172462716038299684),(230,92369244815400),(231,1135001674634592309),(232,4686036005152478371862),(233,1148554809277882420),(234,77682855991268427694989352),(237,75261830768861190102917143),(239,1769972931565568044),(241,136905371770976),(242,16644833424),(243,15101206673),(244,633901773380108960964669579414),(246,38388006954235494054682697),(247,102266259734690),(249,9334899267097957965974),(250,269902968640626434001976442908),(251,10920963413135516311560),(252,13577366650331427348521),(254,140204443664480),(255,1121500773102043188),(257,1148554810351624244),(258,103915459944500),(261,139653010145305),(262,136901479833735),(263,136901614051380),(265,123705326968965),(266,16711360564),(267,229254953189412),(269,1612345298024652847),(270,1121506820416020625),(271,68914527665196939723743260),(272,15975159623998408925225),(274,138546787024920),(275,12349374516),(276,828757449729155124),(278,1387177408398270484),(279,136901614297140),(280,2576175538225075449395465035399212),(281,12617996332615961337863),(282,12617809972),(283,103366442385460),(284,846777896357896244),(286,10201342038),(287,2535581007851886648684505389809719),(288,101716168220724),(300,4612122919274396909628),(301,101717107875892),(306,9408623198495906701364),(307,1135039063398785077),(309,208915598762037),(310,101717107744820),(314,4685968447310246895654),(315,1121499673590530100),(316,1116994423688986677),(317,833265997897203765),(318,1116994424628641845),(319,139100905775156),(321,109961632555080),(324,139100905906228),(326,101167351906356),(329,101167351906367),(333,139100570230836),(334,851275997957562420),(335,136901479923764),(339,140200014716980),(340,12349448244),(341,1139514621251829812),(343,1026921881385639988),(344,828757999820709940),(345,1121500773101920308),(347,77077913128302342915104820),(348,13208332683066686742569),(349,140754468184116),(350,1544804499565822014),(351,2576175536713622981926657091674158),(352,16711950460),(353,3800484181233130446889),(354,15101206729),(355,31133049917346786107006998),(358,89070710734993),(359,1387177408666705956),(360,1139511321576022068),(363,1148557008502497332),(367,9334881247194842890264),(368,1153060604506030132),(369,1139514621251829917),(370,12348530740),(371,1148557009911996468),(372,140754199961652),(374,110511119958040),(375,1139542662422175796),(376,138551150108828),(383,1000287590490664064107285938198),(385,139103590260788),(386,140200551743650),(390,34156213174254881468891177),(391,9150490384150866083893),(392,13245334270803194994789),(393,15385147566804842225684),(395,1148554809278128180),(397,1612358493171146819),(398,139098758152244),(400,138548733771828),(403,9335133490565417771060),(406,101165338501172),(411,13208377720165357969481),(413,100616321048628),(414,125906699264052),(417,1139547606197469224),(418,4685981958111746252841),(420,628942456107956358676828561449),(421,130307497361460),(422,131956428636185),(423,11363464594522804396052),(426,100615448461398),(429,13489979505),(430,140203907670151),(431,9664380953),(433,572017632728244262),(434,15053020595190753755202),(436,1687756),(439,631422265453857437583112446004),(443,594278926303840326245927731336),(448,61146779990768680132836224800051904558),(450,2150170653798176453410861072367660),(451,16980385878),(452,4685981949314176983088),(453,9408623192998012919860),(454,4685981958111276752969),(456,15100592260),(457,38388006922706995309355049),(458,932341889620869256),(459,51344007512731205387563696612996251701),(460,4685981958108659228710),(462,138555176222816),(463,11437373169107428777991),(464,4686022494356817502249),(465,1139547611096883252),(469,1144000075715584025),(470,11363757328498919055401),(475,3800484175735572308009),(479,136355616792777),(481,1117025213840236748),(482,123154966773785),(484,17181712585),(485,136349710688393),(486,923348435066822791),(487,16980517089),(488,1148557009911390269),(492,16711606324),(501,4685927890723740713001),(503,101715093651496),(504,1116993872926523537),(512,101165338599537),(513,307041169708493860410606764060),(520,14093884496543895789647),(538,1153045214564835473),(545,1153060608935756001),(546,1080987069898670280),(551,14130701413051953504329),(552,15385147569556372815908),(565,106390158108042179981795401),(566,8486011239493997764656),(576,1010196854899879905402200621122),(577,307042076661112988414421516332),(585,38388006967745190941876272),(587,138554371768461),(596,9334813695955856138373),(600,13577312605488041173069),(601,17114456239),(606,84122707042437),(607,68625127698899583332016240310006505542),(610,17181712529),(618,10470162529),(622,37783470270965980770877486),(630,136905372737720),(653,7748194942240954539450896461873196),(656,279807698139001512914401493030),(657,38388006967746290587762729),(658,26296424243129542303227924),(659,1153061709319749794),(680,3481897),(681,14499438108649850052614),(682,1787965337157812228),(683,67102135280663800927461526),(684,277331515939669825596911108140),(685,1823994134176776196),(686,3318039),(687,123615100264526885496700934),(689,15385147558008749203476),(690,235851553103942),(692,4169450593402741030960),(693,3449161),(696,123155772538976),(701,1144014372185038888),(702,17614096554156082120619024945135108102),(705,936828446482432135),(706,628941246813422559300062085255),(708,3219739),(710,83571877380193),(712,11611185309),(713,3252517),(723,3547433),(724,126035017979635242799349786),(725,262472305979671133941301526556),(728,1842030525603495980),(729,14499618272979467206722),(730,14794766178158820032578),(733,12349358233),(734,1391681012522254396),(736,140204444491977),(737,3547445),(740,762648444786766013192722620457),(743,3547447),(744,14942340130748496445506),(745,229256362475570),(746,3219805),(747,255046176679795866753950859272),(752,3547457),(757,3023177),(758,3481929),(759,123155772080153),(761,1491011),(763,14610298737421724516418),(765,126035128835757662777286697),(769,3449175),(771,3137879),(775,16107225220),(776,15385147558008749203492),(778,12876304794493026664514),(779,100064551796790),(781,1711436584522055740),(784,3514721),(785,83571877380120),(786,123154295980128),(788,3416421),(789,3449189),(794,3449191),(795,3481959),(802,11437445226701668032534),(806,3481969),(807,79173830869008),(808,1661881595122647120),(810,4686036006804967055413),(813,1878056573977665577),(815,13490208902),(819,51177427936563469212387987540404125700),(823,628949710696143916159818317878),(824,51177427936563469212387987541813526534),(832,31133566520765789206003734),(848,1540354781578190870),(852,548888),(859,37783101282035265012572230),(864,628943060570866151695617171481),(879,16644243553),(881,17181712591),(882,4685981958111276490793),(883,100066027905078),(885,136897654390896),(886,307041169708493862060008423452),(888,31133049917338539434254358),(889,136899465740328),(890,13245334269153927553118),(892,123155772538904),(896,16644686028),(897,140203907621071),(902,11806479219254102499369),(903,1876174),(927,279807395833728110513388732462),(932,1117003217700716560),(939,4685896380920115945494),(944,139104932888801),(948,1396185707164614678),(949,4685909891718998056985),(952,936862535436533895),(975,572008835561480217),(981,127005875363990),(987,11363649245956354228265),(993,38387564200843729929707537),(995,10268844167),(997,210560637960240),(1006,1540287703718486089),(1008,16980475965),(1011,1720444885033271358),(1013,34156139364759487774007332),(1015,3383639),(1017,3800452665382795395080),(1018,3383607),(1019,3416445),(1020,37783433354953239219011661),(1021,945894393560868001294238335014),(1022,1616862092596797462),(1024,1116976829422428209),(1026,3383679),(1028,13490208921),(1029,3121521),(1030,140204713124076),(1032,1612349146651205702),(1036,17114833145),(1039,140200082071702),(1040,108202661339699891323461673),(1043,38388006967746293205008422),(1045,1724940787072729168),(1047,3800421130838347161625),(1048,262470492037476332793191841836),(1051,112713432350856),(1052,3416373),(1053,16644096132),(1054,101716168220726),(1056,140204713124024),(1057,936832844864520327),(1058,3383655),(1059,3984960646211910934569),(1061,140204713058509),(1062,140754602959056),(1063,38388006967750141026107440),(1064,124826276857168573095288894),(1065,38387564232372776082063408),(1067,1603338098971156521),(1070,3121509),(1071,37783433282875301464145940),(1072,1878069771338817596),(1073,110511187476625),(1074,12349284361),(1075,38388006967749042118574128),(1076,12349530265),(1077,3121463),(1079,1121498015665127448),(1080,1396185707164614694),(1081,85772108308504),(1083,34155880916661281571020838),(1084,9371954905175142088846),(1085,4685981960860659916848),(1087,37783433282875301464260644),(1088,3800421132487614603289),(1089,9298280511169976664088),(1090,130857387540680),(1093,210015244632123),(1094,3137847),(1095,136354811273367),(1098,101165338599557),(1099,1387141674270367780),(1101,1540300898059345990),(1105,10957829906074121445417),(1106,3121495),(1107,3514711),(1108,3468379729264902455318),(1110,1396185707164639270),(1112,1711437685778513980),(1113,8855464076159572877366),(1114,10920936384940078211079),(1115,11437553330685045284889),(1116,140203907621065),(1117,34155733401252737667211269),(1118,24181209932205710035435528),(1119,34155733401264832295256072),(1120,9445881516150320775343),(1123,15101165769),(1125,1477242806694649926),(1126,1148527869498474630),(1127,10921553447911371882504),(1129,1157562001888608368),(1130,123709957939345),(1131,34155954888286260844372006),(1132,127006345191559),(1134,8228040575630760312968),(1135,900799097895395409),(1138,1071983718800081031),(1139,3210048751039303434262),(1143,9408920467961177104537),(1145,7674638263315883761806),(1147,139653010940109),(1148,140203706269883),(1149,74960779977655086718722073),(1150,114912656957585),(1152,16711606425),(1153,14020088513050473570349),(1154,110513267875973),(1158,14020097521898996146268),(1161,7674552683927042113669),(1163,108208269694890482143649862),(1164,999903583431532686),(1166,4612194980714644938793),(1170,12101573059248230899720),(1171,936845491261546632),(1174,1607853794636169276),(1175,1148550411231936713),(1177,4685936919365754150934),(1178,314470321470415540720478142508),(1180,508966136420048913),(1181,34156213174254881468710950),(1183,38388006967746293204910118),(1186,34156213174254881670037540),(1190,140752589553759),(1192,14020088513050473963580),(1193,1711436584253612092),(1195,8781474434586324025489),(1198,846772399001321629),(1204,13208364209365737611302),(1205,67102135271651103778979985),(1207,101167352111254),(1209,1612349146651205670),(1210,13577375657532561612848),(1211,101167352037439),(1213,8892344050210917417096),(1214,103365167259781),(1216,8855121781692070961176),(1217,8781650092566125265041),(1218,4685981958111478079561),(1219,1720444885033402430),(1220,1135033560404377661),(1222,932355633516216456),(1225,139104932864184),(1226,14027399313),(1228,17181941933),(1229,1153060608935755980),(1230,140754468864228),(1235,1148550411231936657),(1237,4612194980715517411345),(1242,2150190453584585897409895756611588),(1244,123709085565073),(1245,1121506268646277172),(1246,8892344049661161619596),(1251,13208332681418425950249),(1252,131951663906888),(1253,13208440776058035019846),(1254,38387453520379287672643606),(1258,1603350194404778085),(1261,14020097521898996146236),(1262,14094753694022032130095),(1263,628946386002602086224945619080),(1264,15101313169),(1265,12654930343813439741990),(1266,1612345298024325127),(1270,210015244607582),(1271,63473212927221098099327446318045315116),(1272,140204444491998),(1273,1351814),(1274,1333088032240345093),(1275,77078319276465475716628670),(1277,1085481321462112396),(1279,2271899778577775274351287710793772),(1281,1445725307562344510),(1285,17114800369),(1286,13577366650332836921392),(1288,8855446076609772716231),(1292,1711436585126035547),(1295,1085478024403624071),(1297,1720444885033402462),(1298,112712559599761),(1300,936845491261546636),(1301,1085481871150817420),(1303,14093884491596093415511),(1304,1365185175439622160390),(1306,14647106643980540108804),(1307,792713258406576263),(1308,16980582641),(1310,1603350193599430733),(1311,130307430350980),(1312,1396172513025081391),(1313,180333934338121),(1314,7379269648765816537155),(1320,140204444491960),(1322,139104395993293),(1323,140754468872421),(1324,314470925933311835585707646984),(1330,101165338599559),(1331,14093884491596093440062),(1332,12349284487),(1334,7674638263315883761800),(1337,828746454143213701),(1338,788221753742688392),(1339,824251100920053800),(1341,33249260510085932839911446),(1342,1544791303614152742),(1343,314470925933311835585707712529),(1344,227054990180374),(1345,1035925232349929606),(1348,1603340847884836900),(1349,122606083825804),(1350,1153054010859307209),(1351,1540278906014588953),(1352,563012082606710825),(1353,572010484828921878),(1354,4549872033103966266778950729439387015143039042),(1355,1153061707238989974),(1356,13208364209366677250121),(1358,1013423728363954326),(1363,1135039063399170237),(1364,15089733919008555704326),(1365,139104396026020),(1366,4169459615997776117840),(1370,1720444885033271351),(1371,14093884498192760496183),(1372,17114800353),(1373,1657386792661942313),(1374,16712081633),(1375,1720444884832075831),(1378,1387141674270367764),(1381,8892253978219175354504),(1383,9408979020803646701725),(1384,140200014823574),(1385,140204713017569),(1388,104465954168995),(1391,112710479200401),(1392,421967749342159458715783104809592705564676),(1396,101167352086678),(1397,12101528030948740112409),(1398,8781650092015966797969),(1399,1139540459775082653),(1405,15385147558008279416877),(1406,131957436235919),(1407,1540282755445891091),(1408,1033125767164584837124),(1409,311992929976338370547801489474),(1410,136901479833750),(1411,10268885001),(1418,1540287703248609302),(1419,12618036868861837647879),(1421,1860043276791521287),(1422,1396163716931960851),(1423,140204377366732),(1424,140203236507823),(1426,7010555477762455486575),(1430,1153054010859307213),(1431,1657386790648406055),(1432,4685743240939995267094),(1434,2576128491667288936085707345477676),(1436,1657386792527724585),(1437,8194856082979735404881305390972934),(1438,13208332681418627137543),(1439,38387564200851427920691238),(1440,119687567288493311217205314),(1443,14093884489946423287870),(1444,123159128408160),(1448,15906218141),(1450,1441214007326769193),(1453,10920927384338698674184),(1454,15973802119),(1455,15089828501747556081668),(1457,14093884498193834369086),(1458,1711436585125765173),(1459,309519165997544756919495245870),(1460,33249260460534790388899862),(1461,3800484172986658979881),(1462,1477237308465479753),(1464,1540282755446136851),(1468,1657386792661942317),(1469,1860043277261791305),(1471,103364630290565),(1473,92369446510632),(1474,16644276321),(1475,140754199961753),(1476,33249260523574189116170278),(1478,572010484828921881),(1480,1819524075560099884),(1481,1612356293946564646),(1486,1657386791655301168),(1487,9408875429213506961558),(1488,140203907621009),(1490,1711436586065633325),(1491,140203907670182),(1497,208915598770235),(1498,1333091880732368901),(1499,1387137825308483604),(1501,7305658333200229924999),(1502,140203907670214),(1504,13208364209364596613161),(1505,1819512527802261548),(1510,12349284375),(1511,9445881522749135790263),(1512,38387195238940657974698025),(1513,1711436585126035509),(1515,1819512527668027438),(1518,195719982784548),(1520,101166412406929),(1521,1603350194404761636),(1522,76470793797271473399930934),(1523,792729751416569992),(1524,1139506374109274257),(1525,105015642783906),(1526,1612420065151197254),(1529,140754468774093),(1531,1441214007326769199),(1532,1139506374780403869),(1533,1008906931979452512),(1539,1477231810236194886),(1540,136351724003460),(1545,136349710737540),(1546,136354543050897),(1548,136354543165644),(1550,101166412406919),(1553,1148554259522642124),(1556,108203546837467422882717769),(1558,16644177945),(1563,1135039063399039133),(1564,125358352957572),(1567,17181958369),(1569,13577312605487772336145),(1570,1481746407194722384),(1572,101553310987325458780586009),(1574,1076487318427582614),(1575,16644833305),(1577,38387564200843729929641992),(1578,1153060604506030237),(1582,113263121064079),(1583,1121520012474957848),(1586,140754602811582),(1587,1013406682913554565),(1588,837764099563708551),(1589,3468379729264902479879),(1591,136352931979401),(1596,1085481871150817416),(1597,16644276249),(1604,101167351931016),(1614,1153061707843354831),(1619,9150409305613543809165),(1621,10470228065),(1625,140754133328097),(1626,1153057859149889740),(1627,1842034377115516977),(1629,15101190345),(1635,139104395984992)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2739529 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6a438a89e102c1 0x1c8424d84c309ea 0x58635187290006 0x240438a86550399) (w 0x58439480030e42 0x1ca42a1843082c3 0x5860b087270353 0x76c38a857b16d1)) (q (w 0x1a8c11781d50e32 0x13c42178431058a 0x58416a86f30352 0x1c6c00187210a2e) (w 0x1cb20b0c4ff0e52 0x586394816113e2 0x1ca40b0803f0009 0xfc0a0871c807f))) (q (q (w 0x6a651c872682c3 0x1cb44c288090e31 0x1c8437084eb0a62 0x8451c87270006) (w 0x1ca438d803f0e3a 0x7345c686a2839b 0x534396871b0e2a 0x1ca401f871d0042)) (q (w 0x13ac39441cd8dc2 0x25ac043858283b7 0x51c3428061132a 0x1c641ad832514ee) (w 0x76c29e8727130a 0x1c6c0018721039a 0x584361814d0e5a 0x1b8401f871d0042)))) (q (q (q (w 0x14fc1e4403f8e52 0x202435141618e52 0x1c5438d86e1171a 0x32aa0e6c1610e3a) (w 0x206439642078576 0x16120e6c729039a 0x29dc0308be9060e 0x51c192835b0d0a)) (q (w 0x14c421186e11706 0x73639481cd03b6 0x5860e681610e39 0x1c6439689850685) (w 0xc390871b02c2 0x123408541cd8e52 0xfc39481cd101a 0x6a438d81610052))) (q (q (w 0x2754393410b8e52 0x75451186730c52 0x76c29c872d0a86 0xfc20380210e3a) (w 0xc390810b0e56 0xe3438c41618e52 0x1c9c0b0871f0646 0x76c29c85430e5a)) (q (w 0x101c08580210e3a 0xc390871b007e 0xc40c840218e52 0x7bc0ba82768063) (w 0xfe117896f0556 0x42e2a0827f0a29 0x264a0b0c41b0869 0x9040d84175804e))))) (q (q (q (q (w 0x1aec1778c7a8353 0x14442a0853f0352 0x7360ba86ba8353 0x7320bac1750db1) (w 0x6a413f81750276 0xf460e800c82eb 0x5d407081070482 0xe94445838082eb)) (q (w 0x18dc323842f0cee 0x101c20a8413031a 0xe64614849b10a2 0x23c17d87bb071a) (w 0x1f4422185350fb2 0x108c14085f3079e 0x5d41c387610f5e 0xd44014838682eb))) (q (q (w 0x126c4e6417582ea 0x308c293418d819e 0x6a629a8ad3091a 0x8434b883d17c1) (w 0x26720e6c2450492 0x2db20d4c5350352 0xe9426781d58bd6 0xe3424d8407085e)) (q (w 0x4cc0e6808f0f76 0x1f4421187090502 0x9fa0e6c7d9079e 0x3bc0f9806304fa) (w 0x345348c130206 0x1d6c0ba832f0e1e 0xf3c0d48709039a 0x12a401441a98e12)))) (q (q (q (w 0x1f1c166883b065e 0x51c36c86970e12 0xd440d487a30282 0x73637a89ca8353) (w 0x76e03a80770051 0x84035805f1075 0x6a60d4879283e7 0x1c240d488090f01)) (q (w 0x146c20785aa8353 0x13d454c8ba5094a 0x211440287fa8483 0x26d459e42498936) (w 0x97c130815d018e 0x31e137827309ce 0x1ae433e89811885 0x1f641c687ba8687))) (q (q (w 0x3943fe43818f26 0xe842ce8b93119e 0x1e2c3c8849b0492 0xbec06e86ad0006) (w 0x54402440e58366 0x8f2024c0dd0d5a 0xda211ec78701ba 0x9262988c6517e6)) (q (w 0x1e4a1c3c82b0a39 0x76401043a78092 0x5c60b8802083b3 0x992056c8df0159) (w 0xee663c82b714da 0x29a407b801b0c1d 0x1a3c1238a58877b 0x1e843d3879b0eee)))))) (q (q (q (q (q (w 0xf261918798848f 0x22f2031c0630041 0x26143a943f98312 0x1d44191874a87ff) (w 0x1c48e8020880b 0x4e404a883a800f 0x106e00b8b008817 0x2b6414881970539)) (q (w 0x6c53a442984b6 0xaa431182650106 0x8bc1598291053e 0xabc054401b8616) (w 0x1aea215c223055f 0xa9c33e8cab0036 0x1aea00dc107028e 0xa9c00d86af062e))) (q (q (w 0x2e7c12d881e8037 0xc2c0ff87a2885b 0x10b600d8145085a 0x6bc0bb8097055d) (w 0x20c06f828f1506 0x8bc3d1428f97f6 0xa3e185828f0522 0xa3c12d84290471)) (q (w 0x1b3c3478bfb0616 0x193c5d0860e8473 0xabe5968368851f 0x99414e808b0241) (w 0x10ba045c0090966 0x22c0364429858a 0x10b411c80df051e 0x6c0a181450276)))) (q (q (q (w 0x1b418b86d880db 0x51409d842d0472 0x31ea00dc01b0286 0xc35d801b0006) (w 0x2c841c5406d8036 0x35c00181530d2e 0x1b435d8143083a 0x22e00d800301b6)) (q (w 0x6c0458003189d 0x8e600d80030d76 0x9b405f804b0561 0x15c2025c01b0472) (w 0x12c15380bf9956 0x5cc307404b8116 0x55406b8557053a 0x23643d58ad1083a))) (q (q (w 0x1b400d804b0616 0x51c1c5867c8117 0x28945a440d78d5e 0x50c0a2868f037e) (w 0x2b440aa829d01ae 0x1b4045830b0f56 0x6e153801b0096 0x160a025c26d10d1)) (q (w 0x514347406d806e 0x51c357408b8cfa 0x25c21540d78286 0x2fac14882b10256) (w 0x5560bb82290106 0x2fea0b9c1070c46 0x5cc0a286f702aa 0x35c045828d01be))))) (q (q (q (q (w 0x25c63341558096 0x3024276860e82e7 0xa4406f822302e6 0x13b43844173860e) (w 0x5540b982b102a6 0x24fc27686b882e7 0x8414882430302 0x5dc0958beb0d62)) (q (w 0xb7c31182a9000a 0x19f400186b301be 0x6c08386bb0d7e 0x5cc0aa81050096) (w 0x209c27686948257 0x2fac16482910302 0x8a40d88691000a 0x1a4c00481770536))) (q (q (w 0x1a6c06f80030c9e 0x5cc09581430d2e 0x1614681550036 0xd460c80890b05) (w 0x2540178beb12d6 0x24a01ac3db0e12 0x16025800509e2 0x14117804b0125)) (q (w 0x42e245810a8257 0x14117804b0d75 0x42c18182ee82ab 0x1234289410b8256) (w 0x9fc5fc8a9d06d2 0x5ce1778beb01be 0xc7411a801f0c1d 0xaea0b9c17304fe)))) (q (q (q (w 0x4ac08581730a82 0x42e002822f0e12 0x102c4b5820516fd 0x2dfc036883a82e7) (w 0x30640448a2b053a 0x1b61ed829902e6 0x21c0178127023d 0xf6c1838beb053a)) (q (w 0x2dfc604806c805f 0x22460c406d805e 0xa7400a8097137a 0x1a5c017806d07b6) (w 0x2fac0468018802b 0x8bc00a402f860e 0x5540a1812b000a 0x56002822f0e12))) (q (q (w 0x4a405782230531 0x2b7c01780191516 0x54c21983690112 0x42c2a2812b02c2) (w 0x54002822f0036 0x542a281611372 0x6c0858005045e 0x50c002822f0d2e)) (q (w 0x1411787a302aa 0xa2002c155028a 0xb3430b832f17ca 0x1f1c374874d1012) (w 0x661b685aa802b 0xcb200dc0d70115 0xa94200402981d6 0xce0048032805f))))))) (q (q (q (q (q (q (w 0x27da036c4630ab1 0xb54172408b8006 0x2be2538110811b 0x45206bc46313fd) (w 0xb5418940eb8946 0x44627a89dc8217 0x6f208ac00906dd 0x97417f411f82ba)) (q (w 0x4a61568020824f 0x94c010412b89e6 0x5560b5802082a7 0x820b0c1690041) (w 0x95c01041698546 0x5ce127802082d7 0x820dec24d0041 0x1e4010407580ea))) (q (q (w 0x1ee03d802080f3 0x82037c06f0041 0x17c010406b80d6 0x19e033802080bf) (w 0x820b7c16f0041 0x96c01042298542 0x65e0cb80208473 0x820ccc1990041)) (q (w 0x5b4010419b8336 0x1ce039802082db 0x820cec19d0041 0x75c0104027804e) (w 0x6b60d981ac8043 0x6ba0d5c1b30355 0x6cc0bd41af8366 0x5e60d9817882f7)))) (q (q (q (w 0x1f20ebc1b30569 0x6cc03f407d8366 0x9360d9827880ff 0x9f2127c1b304f5) (w 0x4a427841b38366 0x8ae11581aa84a7 0x163407081070019 0x13c2006c3910c4a)) (q (w 0x5ac4bd4107804e 0x2ca12dc08304af 0x9e6042815300d6 0x2920cec19d0019) (w 0x249213dc6790c72 0x1563c0869700aa 0x2baa13ec0c91501 0x6f4514428f8ad6))) (q (q (w 0x5e00b81668543 0x1e820b3c31f1691 0x28d409342a39416 0x13dc23b85f70ba2) (w 0xab616a85070a12 0x1f208fc2f5023d 0x61c53480f7065a 0x13ac00884f080fb)) (q (w 0x83400642b59032 0x290408f8040841b 0x1fd42a88285163a 0x62412e85b90b7e) (w 0x19b430d89c6823f 0xa162dc85c3108a 0xda216fc16909e1 0xb961e68bbb068e))))) (q (q (q (q (w 0xbfe2cf87e10cb5 0x4e40808c690019 0x215c1e44135826a 0x97443885c70c52) (w 0xa943a78189041e 0xc3cd825309e2 0xc4e54882a28607 0x282c2e4811f0f41)) (q (w 0x1e6418987a50a62 0x1d3c18187a70646 0x1e7427882a5041e 0xc0e12980030f36) (w 0x1d3a161c3390585 0x83c03e43139202 0x1f650582530606 0x225c15a81050835))) (q (q (w 0x34c0fe82d5045a 0x1f412e811f0de2 0x3843ce8a0b0f42 0xc3cd83030eee) (w 0x245c283407d84a6 0x1f603e8312856b 0x2c52099c6f70265 0xbec4f180f10192)) (q (w 0x83c099874f0312 0xc0c3bb833904a6 0x1f43d380030f36 0x1e940ab8aaa8267) (w 0x9c612e822d04e2 0x43444b81bb06ad 0x27d42ad819f17ae 0x17645e084a704e2)))) (q (q (q (w 0x20e42a885ed0c6e 0x172c3fa80d301a2 0x1e643d086f10b8e 0xbec1cc825d115a) (w 0x1e743b281890586 0x436001879b0672 0x120a0ddc49b072d 0x126c4ba84cf075e)) (q (w 0x4cc086831284e3 0xc0c3bb807d0f4e 0x27203ec0e104a6 0x1f43d1409d878e) (w 0xb3c2af836480fb 0xf9a086cb6708ee 0x191c33b8a9516be 0x18e44228637114e))) (q (q (w 0x105424d83391852 0x17c51b4133871a 0x25ac0068153010e 0xbf425389868607) (w 0xc5e0c483988627 0x2044511821b0709 0x13d421c89350a3a 0x11f40b184408437)) (q (w 0x58e16d847d125a 0xda218ec40f162d 0x54c108432d8832 0x320b6c16d010e) (w 0x672031c06300de 0x8da037c29502aa 0x64c3be416182c2 0x8e414481608327)))))) (q (q (q (q (q (w 0x67603e878682c3 0xda2144ccb706c9 0x1435342959596 0x6044b4436f828a) (w 0xe4604c8368870b 0x3f427c82630b51 0x92c2db858903be 0x24005800c81fb)) (q (w 0x2e0df83688013 0xad20b6c48f02d9 0xf720dfc7f7108a 0x2cc1ca821106ea) (w 0x67435741df810e 0x92e03180f68423 0x2ce04381530165 0x8d2131c379154d))) (q (q (w 0x81419e42b592fa 0x45da8670840b 0xcf638680048003 0x8ae5d3835d0455) (w 0x21fa1bcc25d0759 0x36c005439785aa 0x45403482948017 0x88616a8220822b)) (q (w 0xbcc18a81830a59 0x17c035860e8307 0xe665eb8666852b 0x7760ee80d716c9) (w 0xe4656583910161 0xf1c1b443e782d6 0x5ac56583910817 0x1d7400a86888833)))) (q (q (q (w 0x7a600481e8802b 0x1b61d687b700d9 0x20c04383050269 0xf9c34b41358012) (w 0x13c21dfc3bf0e92 0x62c08643e79106 0x62e0a086d2821b 0xfac01d89b51711)) (q (w 0x1d42215c49b048a 0x88c0d6442d9202 0x10ce26186ea8447 0x5b221ac53d14ad) (w 0xea45b3416d85d6 0x10ee24d8867109e 0x110636b83170d8d 0xaba02fc05f0019))) (q (q (w 0x2f9a157c7030a76 0x126c1c34443837a 0xb6e16d834e870f 0x25721a7c5bd1589) (w 0x27ec38044478012 0x115e36f87a288a7 0xb8a0f7c00903dd 0x2414e42e38012)) (q (w 0xaae00482aa853b 0xac222cc0090cbd 0x2415b42b18012 0x11760048aee856f) (w 0x992230c00917d5 0x2462a42658012 0x11a60048bf888c7 0x2fa2239c00912d5))))) (q (q (q (q (w 0x2440444758012 0xb8600482e088f3 0xb32182c0090609 0x242dd42cd8012) (w 0xe2e004838a88fb 0xfa0a6c0090299 0x24567403f8012 0xee600483b888ff)) (q (w 0x7ba004c0090605 0x46622182e30232 0xb8c0a9815503bd 0x46604184430232) (w 0x4d405983950889 0x13745e940b382a6 0x18cc3368a41066e 0x158c2e184e30b8e))) (q (q (w 0xb5412e822d069e 0x77e0b484ee82ab 0x31a171c2df0e95 0x19b40ac831b0b86) (w 0x158c283885f0c66 0x19b445840c789ea 0x56617d82d50442 0x13c2181c2df0d4d)) (q (w 0x235c3d9424f849e 0x1ef218dc3170312 0xd3e3a9833781b2 0x10dc21883731831) (w 0x21141c284be8863 0x301a1c2c3390936 0x11161b8836d188a 0x100c37683711559)))) (q (q (q (w 0xdb61b68aac8807 0x13d419f84150399 0xff630a83fc8907 0xe3422283ed082a) (w 0x1dbc3c089850672 0x111624d87930f8a 0xff21b6c37106d9 0xff21b8c3ed081e)) (q (w 0xfb61b684030282 0xeec08985d50c01 0x2cbc0a283190286 0x25cc0c882fd0476) (w 0x174c31a864d04be 0x19d433b83410bc2 0x28bc0e6867b0ce6 0xdc401283ed09f6))) (q (q (w 0x126c21c836d0076 0x10542b2827a8227 0x85c339423b867e 0x44c1f6815f145e) (w 0xc8c3d784390476 0x1eec24d844506a2 0x1f143b787d70026 0x44e3ec86bb0f26)) (q (w 0x1a5a10bc13b0b55 0x9ee65a8143182a 0x1e8a10bc145042d 0xcfe1b583f704f6) (w 0x13fc1b6c5450861 0xcfc10b83f30f46 0x151435d87c50ede 0x85e3e8811309fe)))))))) (q (q (q (q (q (q (q (w 0x1e4c3c0833507c5 0x180c4a887af0646 0x288c33986750fee 0x13d410b84a1082a) (w 0x1f643e8811305aa 0x59413941138f26 0xc7457f8aa90aaa 0x19ec33a85c30c06)) (q (w 0x19442584165881e 0x5b423942178762 0x4ec36c816d911e 0x222c1448a7f0d2e) (w 0x6343ad84070936 0x1aec3c0838d082a 0x1f5c00987bb0fa2 0x1dbc3e287d90f26))) (q (q (w 0x5b60b68092863b 0xc7433a856b00aa 0x6343ad84070672 0x1f4435d8781071a) (w 0x1e4c3eb80130f76 0x9f42ce40558fb2 0x24c0f881f708e6 0x1a5c325827112ea)) (q (w 0x1641228c53051e 0x105420383390ede 0x1e041c6818d0eb6 0x1f5c00987bb0d76) (w 0x1f643e880550f26 0x101c0b640558f5e 0x1a5c1c6818d0eb6 0x4c3dd87810f86)))) (q (q (q (w 0x5b63c986bb0fa2 0x9f655d828f0c95 0x1ebc02a83af02da 0x4c3dd87810936) (w 0x1aec3e887d90fae 0x14409940558f26 0x1e0419c80551532 0x126c35d87c50ede)) (q (w 0x1e4c3eb80130f76 0x1e8a028c7d90fa2 0x156203840f11aa 0x2c5c5978aa91675) (w 0x170c301864d0776 0x19ec33a867702ca 0x1a5c02a8a67167e 0xd943008b910286))) (q (q (w 0x1dbc2fb85b30ba2 0x1ebc01d83510f8a 0x1e4c3ec849b0646 0x103c21487a280ab) (w 0x5146244133880e 0xb2c144813310a6 0x174402a86011722 0xd443e2876f0b66)) (q (w 0x1ebc11d849b0076 0x1563c987d90646 0x1a5c1eb8c19085d 0x4cc10b87a30286) (w 0xc8c3d7836b0d76 0x1f6424d86bb00aa 0x1443c980130f76 0x1463e887d70226))))) (q (q (q (q (w 0x196c0c882fd17ed 0x1541348bdc80ab 0x25cc2e9834104be 0x1ebc21c803b039a) (w 0x178431486350646 0x19ec33986750f02 0x104c517838d004a 0x1eec24d805109f6)) (q (w 0x1aec3e287d70026 0x4e3c987d90fa2 0x13fc2a28c15086d 0x50c34b81450f46) (w 0x1a5a009c6bb0026 0x1e8c20e814313c2 0x4e35d86df0026 0x964a988a51629))) (q (q (w 0x55408585e9180d 0x2c0c30c84770aa6 0xb540678025082e 0x3ea012c339031e) (w 0x14cc5e7403b8c0e 0x212c58f847e80a3 0x3ee0f9841880ab 0x4c3eb85411965)) (q (w 0x6e407e411388ae 0x86441c87f70176 0x2cc40e885c70a4a 0x97406788b705f6) (w 0x4a05dc4f505aa 0x9e400440fd81f6 0x3f4049400988e6 0x3f635d81430d2e)))) (q (q (q (w 0x141206cc88101b1 0x4ce27a88b103ea 0x5560e78ca708e5 0x254380832b00fd) (w 0x95447983910132 0xf6c20384ff02aa 0x115c04981430d2e 0x44c07e80d90eb6)) (q (w 0x1aec00984c30f02 0x7403f40d98f26 0x3f612a808712f6 0x1f64089c9a71859) (w 0x115c00986bb01b2 0x7cc12d40d9880e 0x7cc56541559812 0x5ac0aa80091832))) (q (q (w 0x1d6c0a1869707b6 0x1aec00987930f3e 0x2622b809301b2 0x1f64089c41d0225) (w 0x115c00986bb0012 0xd407e8ae88013 0x7bc080811a82ab 0x302407e80831456)) (q (w 0x1a5c1ed815501be 0x1e7c3ad80930286 0x115c35d80130f26 0x26004824d01b2) (w 0x115c00981130d75 0x2600487d901b3 0x10ba07ec5411519 0x1e4c20787a307aa)))))) (q (q (q (q (q (w 0x44e0098009080e 0x1f6436f892f0f45 0x2400984070226 0x3f452a8c188227) (w 0x1a5c01a845881fb 0x1e7c3ad83bf049a 0x1aec0a187930fb2 0x24c36f87a30226)) (q (w 0x1162009c0130012 0x1e7c3ad801301be 0x1f6408987930012 0x3172004c0d90d76) (w 0x10a009c8790736 0x62447340358132 0x202c0fc404384ba 0x70c03640d99206))) (q (q (w 0x198c2dc861d0a0a 0x70420d8ac480db 0xd642f885a70b86 0x44e06983390312) (w 0xd4c0ae86110bd1 0x5561f08b41146a 0x2641e089131825 0xe3c5dd860e82cb)) (q (w 0x6f40cd80b106ee 0x11d404b80750232 0x2c40d983f08163 0x32434b81410db2) (w 0x261454981470f76 0x1f6414080090f02 0x108c3e887930fae 0xc8c18f899a8163)))) (q (q (q (w 0x1f5c211854b0162 0x46603a84188163 0x1b6405881470d2e 0x2aaa0b6c0090282) (w 0x29cc0ed81e102f2 0x6cc0db80ed08ea 0x3240a086d902da 0xa043c980091526)) (q (w 0x2c605887d70fb2 0xbec05882d50249 0x103c00480e104ba 0x3222058c7930fb2) (w 0x8a40a3869700ea 0x11cc074842081db 0x11a434b8013034a 0x7a45a8814708c2))) (q (q (w 0x36c4c287bb0a96 0x108c3c987d10fb2 0x280c19e40138f02 0x3ac3fc40e989ea) (w 0x128c07482f71062 0x13d406c884f04b2 0x36612283b305aa 0xe2406c80130fad)) (q (w 0x50436c80ed048a 0x243e2876f0fa2 0x2c43ad87d9081e 0x114a009c7930f02) (w 0x3660e782551596 0x4c2074c30713bd 0x11840f780950202 0x36404180871076))))) (q (q (q (q (w 0x36c1e580e908ea 0x1d6c00481470d2e 0x1b6400984230162 0x31bc07740138282) (w 0x3b600480eb81b6 0x4e00980b10eb6 0x2141ca832b07b9 0x7ba042c15304f2)) (q (w 0x304c04280830886 0x2c603a89190272 0x14b4058808b15f9 0x2ca045c1a90a9a) (w 0x21c0a980a9025a 0x22c34b4087860a 0x4c0a086d9028e 0x1d404380090846))) (q (q (w 0x50436c81470d2e 0x21e00484230026 0x46c0e7820111b9 0x2c7c045c089144a) (w 0x1a5c03a81a9010e 0x1b640098009028e 0x6a400440878282 0xbe400082ac8153)) (q (w 0x170c11087f715f6 0x91432986490b4e 0x49a000c25d05aa 0x7e423b85d102aa) (w 0x103421380011672 0xb5412283b30812 0x2dc445d855a8003 0xe7c1bc822d1786)))) (q (q (q (w 0x173c2e182210fde 0x97412286530c8e 0x8b420d88968163 0x8cc3fa8839050e) (w 0x1c3430685d90bb6 0x2ce12e82d50442 0x60c080c329163d 0x1dbc00080b10166)) (q (w 0x4c00480e10f8a 0x1ebc211854d0282 0x1d6c05487d71522 0x1e4c3e88781010e) (w 0x241e5808a810f 0x1a5c185800b0a56 0x2a42a68087028e 0x1b6421180130012))) (q (q (w 0x8cc51840878282 0x464004408b96e2 0x1a5c04381410db2 0x20c06c40a9828e) (w 0x51c34b800900d2 0x50436c808700aa 0x299402ac83b0026 0x6cc0a386970012)) (q (w 0x210c02a40a98152 0xc2c00583d30112 0x50436c80a90026 0x240a38697010e) (w 0xc3c0b287008017 0x50434b86d9063e 0x4e0058009028e 0x2e00980ed0015))))))) (q (q (q (q (q (q (w 0x3ba009c1e71299 0x21e19780559826 0x152054c32f1825 0x5d419780d980c6) (w 0x1e8c3ad84310a8a 0x1eba076c0090016 0xb5404386971356 0x10bc3eb8063182a)) (q (w 0x1f4461f841d0a6a 0x2400587a30f02 0x152031c78101da 0x1da202ac009064a) (w 0x152043c9db10d6 0x156004806300f6 0x18e60c83c3085d 0x1e8c06c80ed8656))) (q (q (w 0x15602a80090016 0x2402a822910d1 0x36619c83f880ab 0x1540d9847d0011) (w 0xe940ea8aba8233 0xe0424d8407085e 0x1543c9808f0f76 0x1f443ec800b0f46)) (q (w 0x2c3d1836d0f02 0x236460a80a0811f 0x36c09c842f01f2 0x107418588ef1642) (w 0x2c3d18009011e 0xf2c077408f8232 0x2d6c32d859e8143 0x18e194806281f3)))) (q (q (q (w 0x1f5c16a80f90f5e 0x90c3c08057079e 0x2c3d1808f00aa 0x46406d80a08017) (w 0x2e00586970012 0x2400580eb0231 0x1a3c4c2868a8013 0x1a3434a86930d36)) (q (w 0x1560c6874e8017 0x3da047c5ef0421 0x2c1a03ac0750252 0x91437880d90192) (w 0x1b4c12e84d500ea 0x28634e83b30006 0x1b1c152840109a9 0x1b5c0a2869d0142))) (q (q (w 0xa0c00481410d9a 0x1d434d40a1811e 0x20641f340db8d7e 0x3e619187b081d7) (w 0x1b7454980c901e9 0x1b34075807b0252 0x21da07ac0090d3a 0x62418d884707a2)) (q (w 0x1b6c19186d101ea 0x97400480030da6 0x94c191821e81eb 0x135410e86c701ea) (w 0x50436b81450d3a 0x23e04780a10012 0x14e4050c1e71099 0x46606e86ac81eb))))) (q (q (q (q (w 0x1b8c1b981e707bd 0x46e004853f086e 0x108c00481510739 0x49e09f8692824b) (w 0x4b600186b300ea 0x4b609686550369 0x14e409f80a10cf9 0x4fc06d40a18d7e)) (q (w 0x4b4050812914a2 0x56408781a0825b 0x21340f381268263 0x1d4c09887bf0a72) (w 0x1a404f41278006 0x131400880f101ee 0x1954353813f0d12 0x141a034c4ff0846))) (q (q (w 0x19b44e384e3021e 0x2f406181370c76 0x97408f83ad04de 0x4fc34440c385a6) (w 0x1a4061875f01ea 0x91423681270672 0x24092812d0006 0x1a609d8119011e)) (q (w 0x21340f3813f0d15 0x49432a87850a72 0xc034877b0e96 0xe72034c08f0012) (w 0x30e00484230236 0x1aca08dc2df0011 0x10ea092c0031202 0xb6c1fa83fb166a)))) (q (q (q (w 0xe0c08640c7818e 0x25a451789751576 0x2114402864d014a 0x43c45886630cd6) (w 0xbdc17e80c7017a 0xb4c24d85230376 0x284052c339048a 0x914004800308da)) (q (w 0x1a6a050c6a90232 0xa94528813f0802 0x49423680a50142 0x2400181190d52) (w 0x724061811b048a 0x4ec047800900d2 0x131409f869480d3 0x2421180c10022))) (q (q (w 0x1a435c80c309fe 0x302008c08f0276 0xb040474069854a 0x19543d940a18012) (w 0x48c19180a58ea2 0xc55c813b000e 0x2416e808f06a2 0x1ae205ec0a10022)) (q (w 0x4fc34a813b00ea 0x2416f8009017a 0x2962e080a480eb 0x240018a910246) (w 0x52c31d82b8817b 0x1e443ac87ad0312 0xc8c05e87b90f82 0x4404780090006)))))) (q (q (q (q (q (w 0x2f603a80a105ba 0x4ec19189010d61 0x2f400480111522 0x522008c0750142) (w 0x2405e801100d2 0x1a655c86dc8023 0x1b1c00186d30caa 0x23c050800905be)) (q (w 0x1a203ac0110dae 0x1d400186d30882 0x1a6004808f0022 0x2f61c48a2f0265) (w 0xb405e80f50db9 0xa3c33486750286 0x91436a86c90846 0xb600186d30dae))) (q (q (w 0xb5401689010d39 0xb419186ca805b 0x23c10f86cd00d2 0x4436b80750142) (w 0x1243ca40118012 0x12612986b2805b 0x1a6001879b028a 0x5143bb82df00a9)) (q (w 0x2fb43cc405580d2 0xc1412486370a52 0x101c06783e90c12 0x14c40a689990e9e) (w 0x1ddc3d382df0672 0xb40348055028a 0x2140e740558012 0x1540be40758106)))) (q (q (q (w 0x20dc47e40558012 0x50c199868f06c2 0x22dc2e688a7151e 0x19c0a287a70e9e) (w 0xb7c016881906b6 0x2402a817d0012 0x20e12986be80ab 0xc142944085829a)) (q (w 0x11bc32384cb0932 0x14c44068a811332 0x26141d9814701b6 0x94c355408f8672) (w 0x30602a80090143 0xa8400d812901e1 0x107c1b4837506fa 0x36c2988463101a))) (q (q (w 0x3244c28085028e 0x22345a34085811e 0x126c12e82fb0ed2 0xccc4e586b0811f) (w 0x19f40c08bbb0646 0x173c31a814710e2 0x2d1c064867b0cea 0x1afc24d82fb011e)) (q (w 0x19c0da825d04a6 0x30407582df06b6 0x440168069010a 0xf9c02a82110012) (w 0xd5a02ac00900aa 0x16419c8a810bce 0x28ba034c0030f36 0x25140c2873f0076))))) (q (q (q (q (w 0x57c1f5823b1712 0xc8c3d387990936 0x914034877703fa 0xc3cd802d0eca) (w 0x2d6c138403b8012 0xbcc428859d0c8e 0xbac04d80950272 0x101c209847303e2)) (q (w 0x145c1c68389048e 0xd443cd8765048a 0x10e4186406980b2 0x14a412484990f32) (w 0x14c4406830b08de 0x1e6c19c80690f4e 0xbfa034c39d0006 0x10ac4a2804f08de))) (q (q (w 0x1e9c3cc849b02be 0x1a43bb81fd0646 0x32406780cb0e9e 0x1d943ce839d0076) (w 0x4400181450f36 0x1541228009005a 0x1a648087528077 0x2a042c0031526)) (q (w 0x21406482cd028e 0x13ac29887bf08f2 0x84400480030d66 0x1d7c197820c8017) (w 0x21600486bf0692 0x2a04237864709a1 0xecc0218085101a 0x241a88339130a)))) (q (q (q (w 0x24043a5408f848a 0xb941a140958d56 0x11c42b86290c92 0x60423782ff038a) (w 0x37c0af8b89128a 0x126c23c86a70d62 0x84404a832306b6 0x240088317048a)) (q (w 0x2401680550016 0x20643c2409b8076 0xc8c40c831a8183 0x1afc106875e8187) (w 0x30419280c31032 0x15401d800b0136 0xe6204dc009005a 0x127c0cf855b176e))) (q (q (w 0x34408f852100a6 0x9140c480d301b2 0x3061d983390d52 0x11bc2688b7b0c8d) (w 0x2140a6880d080e 0xecc236808f0182 0x2c04d8351130a 0xb400881050006)) (q (w 0x84402a82450012 0x24043ae400b8076 0x1ef419c8043010b 0x2c143ae40438006) (w 0x41402180c90182 0x1af43e480030f7a 0x23e192820c8087 0x10204dc9010011))))))))) (q (q (q (q (q (q (q (q (w 0x57c04d875d1146 0x1af4021878301f2 0xec108800b0f7a 0xb4008800300aa) (w 0xee1a6800b8012 0x24043ac8bd11391 0x1ae427588d304a6 0x2c3dc87a10076)) (q (w 0xb04004802d0006 0x179c5b6400b8012 0x1cc033800c8077 0xda41e087708083) (w 0x37c0064043879a 0x202c0c94055903e 0xa5403a407384d6 0x2c27f801100aa))) (q (q (w 0x4ca02ac00902d2 0x104c20a83850cc6 0x8b4073835880eb 0xea454085b90bce) (w 0xce432a80cf004a 0x1d402a87a6804b 0x6c012874f02d2 0xb540708011020a)) (q (w 0x24001879b0016 0x1ddc3c3879d0eca 0x39c1ab4075828a 0x18242e185ed045a) (w 0xce406783e90c1a 0x26c02a874e8137 0x1d41c687a70036 0x1e6c00580e10eee)))) (q (q (q (w 0x5143c380090006 0x3403c804280ab 0x1540a183250d1e 0x1561a68011028a) (w 0x2c0c1d784771671 0x19d44a98b9d017a 0x91414786690c96 0x1e743b2810505aa)) (q (w 0x1d63bb80030f36 0x2baa05ecb7b0bcd 0x1d43ee86090bda 0x1d6001879b0eee) (w 0x1e1c03a8a910791 0x440058055028a 0x12202ac34d0012 0x7ec00b40498006))) (q (q (w 0x1fdc2b1861117a6 0x2d042c983530bd2 0x15ac465401785aa 0x5c23b8bd30cd2) (w 0x28419c83b3084e 0x10e435b40178d52 0x2840398339002e 0x46410880090092)) (q (w 0x9ba00bc00b00aa 0x170c3f788970116 0x232c12e85f10bce 0x94c08282df0d4e) (w 0x28416a80490672 0x2c08c80110012 0x5e00b80550422 0x4403c804306b5))))) (q (q (q (q (w 0x5c129801b0087 0x30437840178012 0x6fc2f3407584ba 0x101c21383530bd2) (w 0x1e616a83390766 0x1e405e83391195 0x1a9c4c286bf0616 0x1d4a03cc6b500ea)) (q (w 0x1acc35489010002 0xbd411f40018006 0x1d4c05880b31672 0x51c12c8693005e) (w 0xca41b4837f0002 0x1acc3bd87a90766 0xb5435481050006 0x1e435540019522))) (q (q (w 0x2c08c8011020a 0x343e3868880f3 0x10b40a3832f1202 0x1e4548810500ea) (w 0x2c08c80730002 0x15410880170012 0xe7c57040758022 0x109c156866d0b9e)) (q (w 0xde4116889702ba 0x25412e8189023e 0x22e12282d50d52 0x225c635841b1151) (w 0x9740c4811f045a 0x51c345802f0e96 0xca41b4837f0116 0xb5408280750ef2)))) (q (q (q (w 0x1cc00080791522 0x154108800b0232 0x60088009002e 0x2632017c24f0011) (w 0x51c3488077008a 0xbc191831f06d2 0x2c54880110502 0x1541088001002e)) (q (w 0x240454882ec805f 0xd44548802f080a 0x2c00480170002 0x94c35c400180aa) (w 0x5e02a80010012 0x2b2017c4bd0019 0x3bc0238113059a 0x41412e86f10192))) (q (q (w 0x1ce3bf86b905aa 0x5c03989010eb1 0x2c08c80030f72 0x2400086b90422) (w 0x1d6200bc01100aa 0x3dc06482a50c8a 0x51c34a807701de 0x1eb4129865b0b8e)) (q (w 0x1ae416a80170646 0x15410880010f72 0x600580090006 0x195400bcab90f2d) (w 0x400480030f16 0x21ac09940558016 0x1e7c2098415116e 0xc3da8ab90f7e)))))) (q (q (q (q (q (w 0x17cc16a8423020a 0x1f3401240738502 0xa042f984231572 0x1cc04d80730caa) (w 0x1d655c8784804b 0x1540398655004a 0x2c00480110002 0xbf417b8030804b)) (q (w 0x2416f874c8063 0xc16f875280e7 0x222c5bc819080ef 0x2c6c32684550626) (w 0xec3358845100a 0x104c24d83390266 0x1d5201dc38d082a 0xe94522803b05be))) (q (q (w 0x4141c68407085e 0xb7c3af403b8846 0x1cc03b803b1572 0x4012801105aa) (w 0x94171800b0012 0x195462f403b8012 0x94c18180030d66 0x400580090076)) (q (w 0xbcc1aa80fe8077 0x1e2419782d50a46 0x13141af40739522 0x1d3403987970a72) (w 0x2400180010f16 0x1ce01d800b004a 0x1ea40a180810d25 0x2a4400480030002)))) (q (q (q (w 0x9f203bc03b0016 0xe34203842f074a 0x2e41a440798936 0x22e55c814300f2) (w 0x148c17980df01fd 0x2a443bc809585aa 0x1de4197800d00ea 0x1cc03b808b0e96)) (q (w 0x400580251522 0x5e2012c0090076 0x1ce19784490b22 0x1cc3d48ab90635) (w 0xc54884ff04ce 0xc03486b280eb 0x2a4404a86b080ef 0x1ac4197800d18be))) (q (q (w 0x22e03a8a910d4e 0x22c216826700e5 0x94548807500ee 0x2400584ff0076) (w 0x1efa012c0110002 0x1a6a01dc7a9010e 0xec32a81430086 0xc12e8055019e)) (q (w 0x941918ab905aa 0xee00580090002 0x474413817f0061 0x1d543a8875f0cde) (w 0x2ae416a803b0ea6 0x13fc00182df0646 0x9400480010016 0x18402285828063))))) (q (q (q (q (w 0x2a440a1869107ae 0xd6c00580310646 0xc60088001004a 0xc8c358808f0149) (w 0xc416a80070246 0x2c001802506a2 0x2ea003c0010012 0x963cf84130286)) (q (w 0x4140128ab90fa9 0xc612986b90f82 0x1e4401882df0eb1 0x240088001000e) (w 0x20434a40318016 0x2baa01dc7ad0286 0x1ee401d865b0bd2 0x1eb201dc2d50006))) (q (q (w 0xa9403987590586 0xec35c847d04ce 0x2c27f877f0062 0xc3dc80110002) (w 0x2e00387910012 0x1a5465d83cd06d1 0xc6192800d0286 0x2c01884790d71)) (q (w 0x60088001000e 0x1e1a003c06b0831 0x24005c145157a 0xf1c4c140118002) (w 0x7640378ae88063 0x1ac02f403b82d6 0x13ac004403b8076 0x1d745c6839c8087)))) (q (q (q (w 0x1e74012874e808b 0x130c02281450276 0x402185430a7a 0x14dc10580090022) (w 0x400480430a86 0x3e007800c804b 0x6c01d800717f5 0x150c0708145017e)) (q (w 0x940b480010086 0x1943c240078012 0x10e55e879a804b 0x240008003028a) (w 0x421a8008808b 0x226c0c08a7c80ab 0x27b202fc4e70532 0x1862328467089e))) (q (q (w 0x1960008a390011 0x1054099828f0cd1 0x444338406b8826 0x170c085867903ee) (w 0x181445385e10b4e 0x38c3ee82d50c1a 0x1ac3f98059019a 0x1941ce82d50276)) (q (w 0x1140a280590012 0x1d9202cc011000e 0x24000806b957a 0x1bc0f1805880df) (w 0x1660048001028a 0x1be1928a1f0019 0x1ce1918abd0eed 0x1d60398abd0f31))))))) (q (q (q (q (q (q (w 0xb3c10d847b1511 0x170c42288050c56 0x4cc33686630cd2 0x57c16a8413082a) (w 0x1de27a843902c6 0xc545c8804f0ab5 0x19cc45a8aff0fce 0x1dc32d859f0c0a)) (q (w 0x57c00882d50276 0x1d421c800702c6 0x13d4022800100b2 0x240a28065073a) (w 0xe7403a806b0346 0x402c814500ca 0x1e9a003c009000e 0xccc0374011957a))) (q (q (w 0x1c5058010808b 0x1e0a280090002 0x225a027c0090092 0x16612e826f1462) (w 0xb2428a846f087d 0x295c358843900b2 0x1c00480010256 0x1af416a805880d7)) (q (w 0x34c2dc862700d6 0x2a4c0a08b7b01a2 0x1afc0ef86a7081e 0x46402780090256) (w 0x1c1f3406b800e 0x1be00080090a7a 0x34406985b900b1 0x50416a8a9316f6)))) (q (q (q (w 0x6d40038119081e 0x2404180070012 0x1c027806b00de 0x31406f800e80eb) (w 0x15dc149827304c2 0x20c42da81fb0372 0x4443f383f303ba 0x22c428281c30822)) (q (w 0x170c3fb861d0cf2 0x18143f788a70bc2 0x1aa400084c30c1a 0x103c004816905aa) (w 0x3e27a80070232 0xfa4064803b0035 0xee20783390846 0x22c40e183f30481))) (q (q (w 0x1fdc31b861d0cf2 0x18243f788a7001e 0x13d40a0803b0c0a 0x5a435a86bf081e) (w 0x1bc16a80751202 0x2400086a900d6 0x3e0038119009e 0x1afc01dc9010ebd)) (q (w 0x29ec0c08b24809f 0x1ae21c83390d02 0x175c25a818112ad 0x3a447b804706d2) (w 0x25c03580c908e6 0x118c0f0830704a2 0x15435881410d3a 0x1a9c21180010a7a))))) (q (q (q (q (w 0x1acc0a3867d17a2 0x46420780090006 0x20144f7406b800e 0xe5c23d85b907e6) (w 0x103c35481cb0f6e 0x13d416a80070232 0x17ec302406f82be 0x1bc12f889b0462)) (q (w 0x464354843902c6 0x129c27a82d5000e 0x2dc5db4075894a 0x77406b855500da) (w 0x14140e183f30bee 0x170c3fb861d0a0e 0x14c30686050fde 0x130c3f983e9009a))) (q (q (w 0xb5420786a90002 0x1d425284a709ea 0x1c08c833903da 0x46419c889a809b) (w 0xbdc3f34053800e 0x1fbc453806d0cf2 0x103c00084c300a6 0x7b425384f505aa)) (q (w 0xaf2029c0070232 0x14c02f889b05e6 0x1ac35e804d0192 0x1ad419c8bd10d4e) (w 0x3c00480030d66 0x17e0038119081e 0x3bc286801d147d 0x1d4c54980c900aa)))) (q (q (q (w 0xd44000853d170e 0xc02f80070232 0x24041a7401d8012 0x42618003003a) (w 0x76004805f001e 0x51c5e880150dcd 0x2448080070232 0x27941f9857c802b)) (q (w 0x18dc30e88b10386 0x181430487ef0fee 0x139c13084a51136 0x13d4026805303da) (w 0x2f44030801505aa 0x3c354801d0672 0x17c0038119081e 0x242198000802b))) (q (q (w 0x2dec2128352803b 0x16e42df82850bda 0x344069814100b2 0x1efc19c825d0de2) (w 0x1c08c80090006 0x3c00a801d05aa 0x2400a86bf0076 0x282c000400f800e)) (q (w 0x20a007c009001e 0x1c08c8009081e 0x7617686aa802b 0x24003806507cd) (w 0x19ec2e180588077 0x2a4c55a80d101a6 0x1c08c86bf0282 0xec004825305aa)))))) (q (q (q (q (q (w 0x94c1814015802a 0x282c0038009002a 0x1af200ac0010012 0x2400080071472) (w 0xc23c877a8077 0x218c34c404d8012 0x2dac54982430192 0x1943c187db01f2)) (q (w 0x5401d8119009a 0x212026c00f000e 0x2401d804d00ca 0xc19b87be8077) (w 0x13600084c30012 0x1341c983b70049 0x1d2012c4ff05aa 0x51c511867d008a))) (q (q (w 0x74207865b0ce6 0x1acc35a86ab0d7e 0x1c16a81190006 0x1a2026c0090002) (w 0x240420240538006 0x98406a83e480ab 0x2e4403783410aba 0x288c3f3841100ea)) (q (w 0x103c27a81630222 0x10e4003811905aa 0x1814339804f0346 0x14c02a865b0bb6) (w 0xec01282d5009a 0x54003800f0012 0x3e00480011416 0x8440048abd0001)))) (q (q (q (w 0x842000c007001e 0xe9c3ca4007957a 0x3e0de89268013 0x231a00ac3f70901) (w 0x10741574025863e 0x20c400a8a188077 0x113455f40158b62 0x13e5128368809b)) (q (w 0x14e000827f0a25 0x4029827f0695 0x89a02cc10300ab 0x17e000817107de) (w 0x18600083a30f01 0x11742578b5d13e5 0x12143dd8aab170a 0x17c191806117a2))) (q (q (w 0x19600083a280c3 0x1843ad82d11709 0x2e12030c00100ca 0x145c211854b0576) (w 0x1dea034c00100c2 0x1a4a035c77f0dca 0x1ac5e88147030e 0x41ec406b881e)) (q (w 0x10141ff875880db 0xc107806b00da 0xc8c21e806100d2 0x111a030c00100be) (w 0x53c380848f0966 0x2e14000805304fe 0x1a606e80610fb2 0x83c420812f044d))))) (q (q (q (q (w 0x406e806100d2 0xcbc02c800c80c3 0xc84030819d0e1e 0x81413240598002) (w 0x9fc11a40618966 0x408340698002 0xe7402c81c680d7 0x1a4049406f8fae)) (q (w 0x40b887d700b2 0x1de000800480eb 0x1dc0eb829b0125 0x403a80590fae) (w 0x8445e8886e80eb 0x7429e815109e6 0x1ac00186b3087a 0xf64202401d8002))) (q (q (w 0x1acc20789850dca 0x7435c80010006 0x164016806b087a 0x1bc03a81510422) (w 0x1afc2988206803b 0x54402c8211003a 0x76000806f00ea 0x1b1a02cc06b00e9)) (q (w 0x2e341ec8055027a 0xc8c3bb40818002 0xfa040c1510102 0x5dc5fd81ff0602) (w 0x1e6c440874f045e 0xc02c8081028a 0x1d40a8802d003a 0xeaa016c00100de)))) (q (q (q (w 0x1e9a01fc0551032 0xb401f81511032 0x7603a806f003a 0xe82016c05f0d75) (w 0x313404e403f8936 0x290c22f4055809e 0xa7425781a718f2 0xfc4191878100aa)) (q (w 0x151c14080010796 0x7427f85170846 0x2ce202ac32f001a 0xecc2358b550a02) (w 0x1eec36c80550fa2 0x19343108bd10282 0x1a5c06485e10ad6 0x19d433b86790f02))) (q (q (w 0x2adc0a387570cf6 0x74191840f05f6 0x154031807c80ab 0x1642a286e280b3) (w 0xda400e851709fe 0x37402a807d0652 0x1122016c6bb005a 0x5c400e84ff04c6)) (q (w 0x411340558002 0xee4565840a80b3 0xadc08a800d00ba 0x90c06c405d8002) (w 0x2e1202bc3b500ae 0x1f6402b869700ba 0xd7411588cc80c7 0xa0403187bb177a)))))))) (q (q (q (q (q (q (w 0xc8c0ce87d90f02 0x1d65088bba80df 0xa740d68583144a 0x4040008a97026a) (w 0x11c1978c13001a 0x112c02b80d90d2e 0x1b6427f854d0502 0xc8c3c083b30282)) (q (w 0x1f44122801d033a 0x1c3c20f8c9c8103 0x1bc2a680810f76 0x1be3ec801d09fe) (w 0xba030c00100c1 0x40c09f86970152 0xca438080610db2 0x17c3ec811900de))) (q (q (w 0xa54007402d805a 0xe2a007c0010716 0xbe000841d1642 0x3a016c02d0d75) (w 0x15461b400f83ce 0x5c400e84ff0892 0x51401640558002 0x38407d809280bf)) (q (w 0x18601681430d2e 0x38403080550125 0xdc4724055805a 0x31e40d5403780fe) (w 0x22145ae803708b6 0x12b414e804e806f 0x1a5c1ed8037095e 0xcbc07082810286)))) (q (q (q (w 0x22043dd805f0f46 0x1e0402a802d0f26 0x9ea01bc0010646 0x18627f85170a8a) (w 0x1843ec802f1859 0xca401b88810f76 0x1e4c00e805f0f46 0xc8c3c08055005a)) (q (w 0x1d6a016c02d18f6 0xb6000802d000a 0x1a9c359803f0d71 0x282c10a86be806f) (w 0x156035802c807f 0x1e1a005c00b0059 0x3943cb81451572 0x1d3402a81890016))) (q (q (w 0xb400181190f16 0x1aac10780708017 0x1d5a02fc00117a2 0x17c359820f179a) (w 0x103c0a382fb0006 0x1e003805f8002 0x10a030c0730059 0x1dac00180611102)) (q (w 0xb402a8323000e 0xda003c2fb0016 0x1540168003042a 0x4003801d09ea) (w 0x2d8c191877e8087 0x62414585cf0cf6 0x7600e80cf1102 0x50c20389e10d25))))) (q (q (q (q (w 0xc00e879b0f3e 0x10c17d876b005a 0x1e02a800b000e 0x76000803f0059) (w 0x83c0c381470d15 0x22fa01fc0010d56 0x62410780a310ca 0x10e00080570672)) (q (w 0xe54055822300e9 0x26420f8003026a 0x1be19c82c680c3 0x11c19780610019) (w 0x1ae435f867d117e 0x624194804306d2 0x32402b83390846 0x74191803f00de))) (q (q (w 0x2c0168055000e 0x28c02388be8087 0xce40c4820f01e6 0x10c439800100ae) (w 0xc8c01f806f0192 0x7402a802d0016 0x854016403f800e 0x2ae401640438002)) (q (w 0xfc10880430d7e 0xef402c403f800e 0x7401f86b3041e 0x4003802d0006) (w 0x1dda01fc145003b 0xfc19186c11572 0x2204003802d0006 0x7602a800b003a)))) (q (q (q (w 0x1efc01f8ab90f35 0xb4001801d000e 0x3dc014809e800f 0x1c353886f01e2) (w 0x1d3a00ec001005a 0xb40038145157a 0x51400e4029803a 0x2ae403c875e807f)) (q (w 0xfc3a783230e96 0x1d4c00e80290eb2 0xb40018055000e 0x1600080050016) (w 0x32003c18112ed 0x6c2005ca69112a 0x411a401d8002 0xb600082368053))) (q (q (w 0xa3201fc00104ed 0x443740438002 0x156000829c808f 0x85202bc001053d) (w 0x415340618002 0x1ce00082a880df 0xac203ac0010555 0x415940798002)) (q (w 0x20600080a680ff 0xb82041c00105ad 0x417340858002 0x22e00082e8810f) (w 0x12a047c00105dd 0x44dd404b8002 0x26e0008326812b 0x89204ec0010675)))))) (q (q (q (q (w 0x414d409f8002 0x28e000826c8143 0x74a052c001045d 0x410740a78002) (w 0xf6000803c8153 0xfba013c001004d 0x40b740ab8002 0x2c60008238815b)) (q (w 0x582059c0010405 0x41b740b78002 0x600082b48173 0x2ee08b89050019) (w 0x1a5a05ec8fb0f25 0x2543c040c18016 0xe743eb40958d56 0xb240ab803e8187))) (q (q (w 0x31617881ae807f 0x72063c0ad00b1 0x118414b819700ea 0xb205bc0b1016e) (w 0x5ea016c00d015a 0x9c27740238046 0x6c24c8030815b 0xc60c482fb04ea)) (q (w 0x1435883450d65 0x126c0c483628197 0x34603b874e819b 0x1aea069c0050f5d) (w 0x51c06040d58156 0x3060a286bb01aa 0x144c03384db0041 0xb603a8085005a)))) (q (q (q (w 0xb40b980410041 0x31c60480b68043 0x10603580c0805b 0x8a033c0770eb1) (w 0x1402980690916 0x14e03b875a8047 0x1a5c3ab80c90599 0x103c35d814705f6)) (q (w 0x1a4025875a80d3 0x1a60a2823d0d76 0x8e0028023011d 0x19634e80650dad) (w 0x1d602c807302f5 0x19205bc005064a 0x10404f80230282 0xf40bd402380d2))) (q (w 0x14052805700e6 0x8e0a2802280cb 0x1ce03680610d4d 0x19f421c8045138d) (w 0xc03086b10d66 0x45800a 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,12617752709),(1,2040039),(2,229),(3,101167351193639),(4,1015894),(5,12349284497),(6,1097860),(7,9408920465208035647528),(8,1144051210724032608),(9,140752589037663),(10,517249969098023313576881591726301948264492),(11,136904298184790),(12,262472305979671135590703185948),(13,15033630864),(14,1540280),(16,9335137979320497389608),(17,1008876143841771617),(18,1843401),(19,16711622696),(20,1540260),(21,13577366650333441073193),(22,1139547057516109864),(23,1148544913673265297),(24,40047537182479755304871321148479430697),(25,8892267494514810273925),(26,62871780490827328461537412),(27,594280738806909832929938317336),(29,17114734817),(30,1507461),(31,136901479079973),(32,794664),(33,12349530262),(34,886440332652839184786325176336),(35,136901613240344),(36,136896043089944),(37,1499289),(38,115457101795687592563761191),(39,113262315413649),(40,1148557009845362871),(41,2031670),(42,12685000861),(43,16711606436),(44,1507492),(45,37783101282035263670394928),(46,1148550406667968657),(47,616554590541010000077027352600),(48,2039961),(49,41210956308894609097700591276063645737),(50,16711606313),(51,16107044918),(52,136354475270241),(53,2039848),(54,2039991),(55,17114259609),(56,101165338001424),(57,16710549528),(58,125356674678825),(59,183),(60,12349456541),(61,110511187370024),(62,123155570753623),(63,136901949841543),(64,17181909145),(65,140204712951965),(66,17181941934),(67,140204713124023),(69,17181909175),(70,12349055037),(71,139104328908957),(72,123158724673561),(73,16644276376),(74,13422362648),(77,1139542662422536349),(78,12282265753),(79,16912449560),(80,16980050077),(81,12416639129),(82,16711622839),(83,140204444491929),(84,16711622809),(85,12416393256),(86,17181909032),(87,4686022490508392587311),(88,12416639016),(89,140204444623001),(90,1071983718195863687),(91,13490389033),(92,10201342006),(93,13490389145),(94,9150485837113951854617),(95,15033663640),(97,16912449632),(98,76170812989267693664256041),(101,69518843010058864023642136),(102,572019281995685929),(104,15033172022),(105,2031716),(106,136351857311768),(118,136355616923781),(126,1139547061341659337),(132,16644833436),(140,704536),(153,63140905975320217622819762066220875804),(168,16980582625),(179,123159128383584),(181,132503030603816),(186,1139536065150394423),(189,1026915284114505769),(197,126454307012705),(202,1878069771674361916),(204,96218475716648),(235,1116994424628510761),(242,16644833424),(249,136349173751848),(254,140204443664480),(261,139653010145305),(264,15033171992),(265,123705326968965),(286,1835094),(293,12349284392),(299,8892344033168151609384),(337,1148554809210437728),(351,2576175536713622981926657091674158),(354,15101206729),(358,10268885137),(392,13245334270803194994789),(406,140202833862860),(418,4685981958111746252841),(429,13489979505),(436,1687756),(451,38387896287284599861149758),(482,123154966773785),(485,136349710688393),(487,16980517089),(552,15385147569556372815908),(556,1646726),(572,1646745),(574,1507481),(577,38388006967746293205229647),(585,38388006967745190941876272),(587,138554371768461),(692,4169450593402741030960),(736,140204444491977),(788,3416421),(794,3449191),(848,1540354781578190870),(852,548888),(864,628943060570866151695617171481),(883,100066027905078),(892,123155772538904),(939,4685896380920115945494),(975,572008835561480217),(997,210560637960240),(1011,1720444885033271358),(1013,34156139364759487774007332),(1018,3383607),(1019,3416445),(1024,1116976829422428209),(1026,3383679),(1036,17114833145),(1040,108202661339699891323461673),(1047,3800421130838347161625),(1057,936832844864520327),(1058,3383655),(1070,3121509),(1072,1878069771338817596),(1075,38388006967749042118574128),(1085,4685981960860659916848),(1088,3800421132487614603289),(1113,8855464076159572877366),(1116,140203907621065),(1120,9445881516150320775343),(1148,140203706269883),(1158,14020097521898996146268),(1177,4685936919365754150934),(1180,508966136420048913),(1181,34156213174254881468710950),(1209,1612349146651205670),(1220,1135033560404377661),(1225,139104932864184),(1258,1603350194404778085),(1261,14020097521898996146236),(1285,17114800369),(1286,13577366650332836921392),(1301,1085481871150817420),(1310,1603350193599430733),(1344,227054990180374),(1348,1603340847884836900),(1349,122606083825804),(1370,1720444885033271351),(1372,17114800353),(1374,16712081633),(1375,1720444884832075831),(1381,8892253978219175354504),(1398,8781650092015966797969),(1457,14093884498193834369086),(1474,16644276321),(1478,572010484828921881),(1497,208915598770235),(1521,1603350194404761636),(1545,136349710737540),(1546,136354543050897),(1556,108203546837467422882717769),(1564,125358352957572),(1575,16644833305),(1597,16644276249),(1635,139104395984992)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2739529 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x11435c80a900e1 0x51c55a86750c6a 0x8f4207835100e6 0x8e01180690082) (w 0x1a22022c05f0479 0x2e403b800b028e 0x1040118045008e 0x1ac2005c14500d2)) (q (w 0x62a011c00500c2 0x27c0478023068a 0x1a4001800b0986 0x8e0a280050082) (w 0x130c04780650dcd 0x51404f806b000a 0x8e00580690046 0xc05680810195))) (q (q (w 0x1524034823d171a 0x2c261802309fe 0x22cc43340418a2e 0x2b404582450ea6) (w 0x1400184c3081e 0x130c27f85490082 0x2c03480230a2e 0x1f405f400b847a)) (q (w 0x2c66387a48047 0x8a020c00b0f42 0x1e9402084c3011e 0x8e002800b047a) (w 0x2014540804d0515 0x2c10880cf0fea 0x59a020c2fb047a 0x1ddc41783330062)))) (q (q (q (w 0x1e7c203806b1102 0x1e6c11e807d0422 0x1e8c068800b0006 0x2432018c00b0f42) (w 0x104c1c3813b0032 0x1043cf82fb0cc6 0x120c238879d0eca 0x1e6427a823d0422)) (q (w 0x2c3d180030f36 0x6600280230062 0x20144b9800716c5 0x1e6c24d8023108a) (w 0x29401887990006 0x2c3d180190e9e 0xfc5444007800a 0x1c331862713b6))) (q (q (w 0xc3cd80190e9e 0x8c01884710f46 0x1e002800b0f32 0x1c3d68abd0f5d) (w 0x2ac125400b800a 0x8e03087d08033 0x125c26f84ad06d1 0x5ac1ed82571596)) (q (w 0x2af43c94031800a 0x1aea01fc791000e 0x3f43c040198032 0x14058875b02ea) (w 0x4cc51e82be8083 0x104c54086630c4e 0x1e043cf89330672 0x2bc0498105004a))))) (q (q (q (q (w 0x38400384230872 0xfc067876f0f8a 0xc2005c00b09ea 0x1c0a1869703e6) (w 0x2e00587bb18f6 0x1d6c00380410fae 0x82018c0190162 0x150404284590332)) (q (w 0x5d4016875a8043 0x108c06180210f02 0x2a010c005000e 0x64018802109fe) (w 0x86164801c8017 0x5ea005c00b00a5 0x48400080290412 0xf3c0034001800a))) (q (q (w 0x1f9c16487ca8053 0x3bc20380011002 0x304c61c800d085e 0xb6002800701da) (w 0xf2c07782131825 0x1b64003813f0d2e 0xa404f8479005a 0x1d6c35d82fb0016)) (q (w 0xcc2014c6bb0096 0x25c51580330112 0x1a5c1ed807903d6 0x24c00280250286) (w 0x384005800703ae 0x1403a400b8052 0x2af403b800a8053 0x1ec07b400b800e)))) (q (q (q (w 0xc600587d0805b 0x943bf404180c2 0x1c00187b91102 0x2c02086b90062) (w 0x101c3ab4045807e 0x9401e8c39085e 0x33c17d8045004e 0x1c02086b9007e)) (q (w 0xc6002800b0062 0x1fc14880c50039 0x19a01ec0a50006 0x334005c00b0062) (w 0x143a887a90063 0xc44c48492807f 0x2752018c00b048a 0x2d8c020c6730c52))) (q (q (w 0x243c980030f16 0x1417d87890016 0xfa004c0770e9a 0x1ac00287af0006) (w 0x35201fc0050f5e 0x92c35d4045804e 0x12e00380451326 0x5d43c0809b0125)) (q (w 0x2c26180270eb6 0x1402580e1000e 0x264c0508092809b 0x12c070804d00a7) (w 0x10455f404b800e 0x106005849b09ea 0x254020802d0d4d 0x2400583111852)))))) (q (q (q (q (q (w 0x108c02580c3007e 0x640248045000e 0x1e7c0098696805b 0x151400480070286) (w 0x130c28b80270eb6 0x26016800b0096 0xb245f1885d13b5 0x2c02c801d02ae)) (q (w 0x108c02580c30012 0x252004c03f000e 0x1d6c35d817508f2 0x11a009c005000e) (w 0x2c00180a90196 0xb6400086d8803b 0x4c06184930592 0x1c01f84230eb6))) (q (q (w 0x4e0058009048a 0x30c27a847d006d 0x4c001801d1326 0x2400384c30846) (w 0x5440eb40138016 0x240038053000e 0x200ec01301c2 0x91401884930592)) (q (w 0xc21180c30016 0x21ec3a94027800e 0xfc2388003004e 0x914211801d0186) (w 0x9e00380090016 0x1d6c0eb80210925 0x38400e80c3004e 0xfc00482450026)))) (q (q (q (w 0x1dc00580070846 0x1e8c01d800e800f 0x3843ec81450126 0x640a18697000e) (w 0x2e03086be8013 0x1f62004c06b0011 0x1843ec400f800e 0x1a5a009c0070d7e)) (q (w 0x1f4435d814700ba 0x663d180130212 0x7635580b30efd 0x282c35c80a90175) (w 0x660098019003a 0xc7c162832d085d 0x29c45c87d0803b 0x660098019012a))) (q (q (w 0x1ae4010ca0b0d75 0x660a280130032 0x643ea80110fb1 0xa8c3d14011800e) (w 0xf200cc0110032 0x7c54540278616 0xa402183091182 0x29429b805700f2)) (q (w 0x21c013801f8012 0x6445c8010804f 0xa42e087d08053 0x1dfa014c0190022) (w 0xa400c80110076 0x6602a804e8023 0x1c3d381450025 0x3401c80b48053))))) (q (q (q (q (w 0xf4c1bd8842805b 0xd2006c369001a 0xb40068367078e 0x23e4019400d8956) (w 0xda41e3841f0132 0x36255800d0656 0x792000c0010011 0x86010805d0166)) (q (w 0x51c3dd800d0d2d 0x1e8c3ad811900c6 0x1be400380090166 0x3601480110042) (w 0x3403780270d75 0x1e1a006c0090052 0xc010c79b1102 0x340a2874f0f46))) (q (q (w 0x142008c0090022 0x7c01e4027810e 0x9c18581450f46 0x24014800d0022) (w 0x12dc25c8018801b 0x3401186b88023 0x3600687a1028a 0x1c0068abd0fb1)) (q (w 0x1f4200cc00d0076 0x3400c87d51572 0x2a405b400d800e 0x51400480070d7e) (w 0x1c3c287a70fb2 0x2bb41a3835a8033 0x7e18f8369083e 0x11c449d84990036)))) (q (q (q (w 0x91435884390312 0x2fa00dc0050012 0x1acc00d809f011e 0x130c23c86bb0006) (w 0x11c05b401b800a 0x254004801b0eb6 0x6e03b8019001a 0x6c04a801d0025)) (q (w 0x1e8a00dc1450027 0x7600c801b03fa 0x24ec24c801f0789 0xc3cd84390312) (w 0x1e643d1874f08e2 0x6400982450036 0x14004800d003a 0x4e009809100ee))) (q (q (w 0x663c28ab90f01 0x4c00c80250025 0x140414013800e 0x27c3d1800f170a) (w 0x2e003800a8033 0x6604f80191032 0x1e9200dc0070415 0x313c00d81451032)) (q (w 0xb2400040198032 0x15a417985288037 0x51c34b80110036 0x191c42288210f76) (w 0x1d6c36c8471141a 0x4640a0800f0f5e 0x13fc261854d048a 0x343d183b30032))))))) (q (q (q (q (w 0x4600280090026 0x55c04684510c91 0x1ebc04e80a3141a 0x1e8c1d980110d76) (w 0x3400c8013048a 0x52008c009000a 0x1fdc24e849f1766 0x192402d893b02b6)) (q (w 0x283421c81890fd6 0x1ad435386b308e2 0xecc35482450d62 0x15a00ac0050012) (w 0x11c41d987eb02ae 0x1ac435786b3002a 0x4c008800300c2 0x14004800d0032))) (q (q (w 0x1d3a00acc4f0023 0x2400181450042 0x4c008801500da 0x140ba875a8023) (w 0x3243504005813e 0x1a5c3028c15059a 0x4164893910c2 0x14ba000c00908e2)) (q (w 0xac1798499083a 0x6542ed86490632 0x1aec00086d905b2 0x1408c800f01a6) (w 0x44009800d048a 0xbc34b40018012 0x1eec09d81430db2 0x4007875b017a)))) (q (q (w 0x24008801306a2 0x2ae4005400180ee 0x5a002c0010022 0x2e0008011000e) (w 0x2ae4360806d0ebd 0x2c00480070006 0xd440088001000a 0x26)) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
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
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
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
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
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
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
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
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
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
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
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
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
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
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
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
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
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
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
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
  intro h16 h28 h32 h44 h52 h58 h59 h64 h74 h79 h96 h106 h108 h110 h116 h122 h123 h188
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u80 := (R u16 Z777 16)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u105 := (R (R (R (R u106 (R Z2166 u74 74) 106) u108 108) u110 110) u122 122)
  have u98 := (R (R (R (R u106 (R Z2169 u74 74) 106) u108 108) u110 110) u122 122)
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u121 (R u105 Z2940 105) 121)
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have u34 := (R u98 Z1712 98)
  have u41 := (R u105 Z2064 105)
  have u107 := (R u121 (R u106 (R u105 Z2093 105) 106) 121)
  have u109 := (R u121 (R u106 (R u105 Z2096 105) 106) 121)
  have u73 := (R u121 (R u106 (R u105 Z2100 105) 106) 121)
  have good : Claims4 f s2739529 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u85 Z1104 85),(R Z2352 u42 42),Z3690⟩,⟨Z264,Z1341,Z2777,Z3898⟩,⟨(R u79 Z647 79),(R u79 Z1591 79),Z3178,Z4008⟩,⟨Z936,(R u37 Z1959 37),Z3432,(R Z4111 u60 60)⟩⟩,⟨⟨(R u98 (R u65 Z68 65) 98),Z1154,(R (R Z2429 u107 107) u109 109),Z3762⟩,⟨(R Z349 u69 69),Z1428,Z2814,Z3921⟩,⟨(R (R (R Z723 u74 74) u80 80) u110 110),(R u98 Z1750 98),(R (R Z3236 u59 59) u64 64),Z4027⟩,⟨Z972,(R u101 Z2000 101),Z3510,Z4137⟩⟩,⟨⟨(R u65 Z129 65),(R u32 Z1197 32),(R (R Z2563 u52 52) u58 58),Z3820⟩,⟨Z473,(R u85 Z1475 85),Z2856,Z3942⟩,⟨(R u32 (R u16 Z793 16) 32),Z1785,Z3304,Z4046⟩,⟨(R (R Z1013 u28 28) u52 52),Z2044,Z3569,Z4154⟩⟩,⟨⟨Z174,(R u57 Z1245 57),(R (R Z2646 u113 113) u123 123),Z3868⟩,⟨Z565,Z1533,(R Z2910 u116 116),Z3982⟩,⟨Z899,(R (R Z1869 u108 108) u116 116),Z3328,Z4079⟩,⟨(R u85 Z1060 85),Z2188,Z3619,(R u85 Z1060 85)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u85 Z1108 85),Z2383,Z3721⟩,⟨Z288,(R (R Z1365 u28 28) u59 59),Z2793,Z3902⟩,⟨(R u16 Z675 16),Z1597,(R (R Z3184 u58 58) u64 64),(R Z4012 u60 60)⟩,⟨Z945,(R u37 Z1971 37),Z3443,(R Z4125 u107 107)⟩⟩,⟨⟨(R u1 Z91 1),(R u85 Z1159 85),(R (R Z2456 u44 44) u64 64),Z3776⟩,⟨(R Z400 u80 80),Z1435,Z2829,Z3926⟩,⟨(R u79 Z765 79),(R u106 (R u98 Z1755 98) 106),(R (R Z3259 u123 123) u125 125),(R Z4031 u60 60)⟩,⟨Z982,Z2017,Z3517,Z4141⟩⟩,⟨⟨Z149,(R u32 Z1202 32),(R (R (R Z2589 u113 113) u116 116) u122 122),Z3827⟩,⟨Z512,Z1500,Z2869,Z3947⟩,⟨Z830,Z1801,(R Z3314 u96 96),Z4051⟩,⟨Z1020,Z2048,Z3575,Z4158⟩⟩,⟨⟨Z178,Z1293,(R u37 (R u21 Z2720 21) 37),Z3876⟩,⟨(R (R Z589 u28 28) u44 44),Z1545,(R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59),Z3986⟩,⟨Z920,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u109 109),Z3339,Z4089⟩,⟨(R u85 Z1065 85),(R (R Z2195 u44 44) u59 59),Z3653,(R u85 Z1065 85)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z1128,Z2390,Z3742⟩,⟨(R Z298 u69 69),(R (R Z1389 u89 89) u123 123),Z2798,Z3910⟩,⟨(R u16 Z686 16),(R u32 Z1608 32),(R (R (R Z3207 u110 110) u122 122) u125 125),Z4016⟩,⟨Z957,(R u101 Z1986 101),Z3488,(R Z4129 u107 107)⟩⟩,⟨⟨(R u1 Z104 1),(R u85 Z1170 85),(R (R (R Z2484 u80 80) u108 108) u110 110),Z3784⟩,⟨(R Z404 u80 80),(R Z1442 u96 96),Z2840,Z3932⟩,⟨(R (R u79 Z771 79) u80 80),(R u98 (R Z1761 u97 97) 98),Z3291,Z4036⟩,⟨Z988,Z2025,Z3525,Z4146⟩⟩,⟨⟨Z156,Z1218,(R (R Z2616 u52 52) u59 59),Z3831⟩,⟨Z528,(R u32 Z1511 32),(R (R Z2885 u52 52) u64 64),Z3953⟩,⟨(R u21 (R u1 Z849 1) 21),Z1818,Z3318,Z4057⟩,⟨(R Z1037 u116 116),Z2052,Z3589,(R Z4162 u60 60)⟩⟩,⟨⟨Z182,(R (R Z1312 u28 28) u58 58),Z2764,Z3881⟩,⟨(R (R (R Z614 u74 74) u80 80) u108 108),(R Z1550 u96 96),(R (R (R (R Z3102 u108 108) u116 116) u122 122) u123 123),(R Z3997 u107 107)⟩,⟨Z924,(R u37 Z1913 37),Z3385,Z4099⟩,⟨Z1076,(R Z2299 u41 41),Z3660,Z1076⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u21 Z1133 21),Z2416,Z3752⟩,⟨(R u79 Z335 79),(R (R Z1393 u89 89) u123 123),Z2806,Z3916⟩,⟨(R (R Z718 u74 74) u80 80),(R (R u32 (R Z1628 u28 28) 32) u64 64),Z3231,Z4022⟩,⟨Z968,(R u101 Z1996 101),Z3501,Z4133⟩⟩,⟨⟨(R u65 Z118 65),(R u32 Z1187 32),(R u57 Z2490 57),Z3791⟩,⟨(R Z429 u41 41),(R u21 Z1449 21),Z2850,Z3936⟩,⟨(R (R u79 Z775 79) u80 80),Z1773,Z3296,Z4042⟩,⟨Z995,Z2031,Z3563,Z4150⟩⟩,⟨⟨Z161,(R Z1230 u96 96),(R (R (R Z2641 u113 113) u116 116) u123 123),Z3841⟩,⟨(R u79 Z543 79),(R u32 Z1516 32),Z2894,(R Z3958 u60 60)⟩,⟨Z894,(R (R Z1843 u44 44) u52 52),Z3323,Z4061⟩,⟨(R Z1041 u116 116),Z2056,Z3614,(R Z4166 u60 60)⟩⟩,⟨⟨Z186,(R (R (R Z1337 u74 74) u89 89) u122 122),Z2768,Z3885⟩,⟨Z618,(R u32 Z1558 32),(R u57 Z3112 57),Z4001⟩,⟨Z930,(R u101 (R u98 Z1937 98) 101),Z3418,Z4106⟩,⟨(R u21 Z1081 21),Z2345,Z3666,(R u21 Z1081 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u85 Z1105 85),(R Z2354 u42 42),Z3716⟩,⟨Z284,Z1358,Z2778,Z3899⟩,⟨(R (R (R Z669 u69 69) u73 73) u109 109),Z1592,(R (R Z3179 u58 58) u64 64),Z4009⟩,⟨Z941,(R u37 Z1960 37),Z3433,Z4112⟩⟩,⟨⟨(R u98 (R u65 Z71 65) 98),(R u85 Z1156 85),Z2435,Z3763⟩,⟨(R u16 Z358 16),Z1429,Z2815,Z3922⟩,⟨(R u79 Z761 79),(R u106 (R u98 Z1752 98) 106),(R Z3237 u59 59),Z4028⟩,⟨Z979,Z2009,Z3512,(R Z4138 u60 60)⟩⟩,⟨⟨(R u65 Z130 65),(R u32 Z1199 32),(R (R (R Z2565 u34 34) u52 52) u58 58),Z3823⟩,⟨Z476,(R u85 Z1481 85),Z2859,Z3943⟩,⟨(R u32 (R u16 Z794 16) 32),Z1788,Z3307,(R Z4047 u60 60)⟩,⟨(R (R Z1014 u28 28) u52 52),Z2045,Z3570,Z4155⟩⟩,⟨⟨Z175,(R u57 Z1248 57),(R u37 (R u21 Z2710 21) 37),Z3873⟩,⟨(R u16 Z566 16),Z1536,(R u57 Z2923 57),Z3983⟩,⟨Z901,(R u37 Z1875 37),Z3331,(R Z4083 u107 107)⟩,⟨(R u85 Z1061 85),(R (R (R Z2191 u41 41) u44 44) u59 59),Z3620,(R u85 Z1061 85)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u85 Z1109 85),Z2385,Z3722⟩,⟨Z290,(R (R Z1366 u28 28) u59 59),Z2794,Z3906⟩,⟨Z678,(R u79 Z1598 79),Z3199,Z4013⟩,⟨Z946,(R u37 Z1972 37),Z3447,(R Z4126 u107 107)⟩⟩,⟨⟨(R u1 Z92 1),(R u85 Z1166 85),Z2469,Z3778⟩,⟨(R Z401 u80 80),Z1436,Z2837,Z3928⟩,⟨(R u79 Z766 79),(R u106 (R u98 Z1756 98) 106),(R (R Z3260 u123 123) u125 125),Z4032⟩,⟨Z983,Z2019,Z3519,Z4143⟩⟩,⟨⟨Z150,Z1205,Z2594,Z3828⟩,⟨Z516,(R u32 Z1501 32),(R (R Z2880 u52 52) u64 64),Z3949⟩,⟨(R u21 (R u1 Z836 1) 21),Z1810,(R Z3315 u96 96),Z4053⟩,⟨Z1023,Z2049,Z3577,Z4159⟩⟩,⟨⟨Z179,Z1305,(R u101 (R u85 Z2736 85) 101),Z3877⟩,⟨Z599,Z1546,(R (R (R (R Z3099 u108 108) u116 116) u122 122) u123 123),Z3991⟩,⟨Z921,Z1905,Z3341,Z4092⟩,⟨(R u85 Z1066 85),(R (R Z2196 u41 41) u59 59),Z3654,(R u85 Z1066 85)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1129,Z2394,Z3743⟩,⟨(R (R Z322 u5 5) u15 15),(R (R Z1390 u89 89) u123 123),Z2802,Z3911⟩,⟨(R u16 Z687 16),(R u32 (R u16 Z1609 16) 32),(R (R (R Z3209 u110 110) u122 122) u125 125),Z4017⟩,⟨Z959,(R u101 Z1987 101),Z3491,(R (R Z4130 u60 60) u107 107)⟩⟩,⟨⟨(R u65 Z115 65),(R u85 Z1171 85),(R (R Z2485 u80 80) u110 110),Z3786⟩,⟨(R Z405 u80 80),(R Z1443 u96 96),Z2841,Z3933⟩,⟨(R (R u79 Z772 79) u80 80),Z1765,Z3292,Z4038⟩,⟨Z989,Z2028,Z3531,Z4147⟩⟩,⟨⟨Z157,Z1220,(R (R Z2618 u52 52) u59 59),Z3832⟩,⟨Z532,(R u32 Z1512 32),Z2887,Z3954⟩,⟨(R u85 (R u65 Z862 65) 85),(R (R (R Z1839 u34 34) u44 44) u52 52),Z3319,Z4058⟩,⟨(R Z1038 u116 116),Z2053,Z3591,Z4163⟩⟩,⟨⟨Z183,(R (R Z1314 u28 28) u58 58),Z2765,Z3882⟩,⟨(R (R Z615 u74 74) u108 108),Z1553,(R (R (R Z3104 u108 108) u116 116) u122 122),(R Z3998 u107 107)⟩,⟨Z926,(R u101 (R u98 Z1932 98) 101),Z3408,Z4101⟩,⟨(R u21 Z1077 21),Z2332,Z3661,(R u21 Z1077 21)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u21 Z1140 21),(R u79 Z2417 79),Z3756⟩,⟨(R u79 Z343 79),Z1422,Z2811,Z3917⟩,⟨(R (R (R Z719 u74 74) u80 80) u110 110),(R u37 (R u1 Z1672 1) 37),(R (R Z3232 u59 59) u64 64),(R Z4024 u107 107)⟩,⟨Z969,(R u101 Z1997 101),Z3505,Z4134⟩⟩,⟨⟨(R u65 Z126 65),(R u32 Z1191 32),Z2511,Z3792⟩,⟨Z462,(R u21 Z1452 21),Z2851,(R Z3937 u60 60)⟩,⟨(R u32 (R u16 Z789 16) 32),Z1774,Z3298,Z4043⟩,⟨Z1001,Z2033,Z3564,(R Z4151 u60 60)⟩⟩,⟨⟨Z163,(R Z1232 u96 96),(R (R (R Z2642 u113 113) u116 116) u123 123),Z3854⟩,⟨(R u79 Z544 79),Z1518,Z2900,Z3959⟩,⟨Z896,(R (R (R Z1844 u34 34) u44 44) u52 52),Z3325,(R Z4062 u60 60)⟩,⟨(R u21 Z1044 21),Z2057,Z3615,Z4167⟩⟩,⟨⟨Z187,(R (R (R Z1338 u74 74) u89 89) u122 122),Z2770,Z3886⟩,⟨(R (R Z639 u5 5) u15 15),(R u32 Z1560 32),(R u57 Z3117 57),Z4002⟩,⟨Z932,(R u101 (R u98 Z1938 98) 101),Z3424,Z4107⟩,⟨(R u21 Z1083 21),Z2349,Z3668,(R u21 Z1083 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u85 Z1106 85),(R Z2355 u42 42),Z3718⟩,⟨Z285,(R (R Z1363 u28 28) u59 59),Z2790,Z3900⟩,⟨Z671,(R u79 Z1595 79),(R (R Z3180 u58 58) u64 64),Z4010⟩,⟨Z943,(R u37 Z1969 37),Z3437,Z4113⟩⟩,⟨⟨Z88,(R u85 Z1157 85),Z2437,Z3769⟩,⟨Z391,Z1430,Z2823,Z3923⟩,⟨(R u79 Z763 79),(R u106 (R u98 Z1753 98) 106),Z3245,Z4029⟩,⟨Z980,Z2011,Z3514,Z4139⟩⟩,⟨⟨Z139,(R u32 Z1200 32),(R (R (R Z2567 u34 34) u52 52) u58 58),Z3825⟩,⟨(R Z481 u42 42),(R u85 Z1487 85),Z2862,Z3944⟩,⟨(R u32 (R u16 Z796 16) 32),Z1797,(R Z3312 u96 96),Z4048⟩,⟨(R (R Z1015 u28 28) u52 52),Z2046,Z3572,(R Z4156 u60 60)⟩⟩,⟨⟨Z176,(R u57 Z1251 57),(R u37 (R u21 Z2716 21) 37),Z3874⟩,⟨(R u16 Z570 16),Z1543,(R u57 Z2925 57),Z3984⟩,⟨Z903,(R u37 (R Z1888 u5 5) 37),Z3333,Z4085⟩,⟨(R u85 Z1062 85),(R (R (R Z2193 u41 41) u44 44) u59 59),Z3649,(R u85 Z1062 85)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97),(R u85 Z1111 85),Z2387,Z3724⟩,⟨Z293,Z1372,Z2796,(R Z3908 u107 107)⟩,⟨(R u16 Z683 16),(R u79 Z1599 79),(R (R (R Z3205 u110 110) u122 122) u125 125),Z4014⟩,⟨Z954,Z1983,Z3449,(R Z4127 u107 107)⟩⟩,⟨⟨(R u1 Z102 1),(R u85 Z1167 85),(R (R Z2482 u108 108) u110 110),Z3780⟩,⟨Z402,Z1440,Z2838,(R Z3930 u107 107)⟩,⟨(R u79 Z767 79),(R u98 Z1757 98),(R Z3262 u123 123),Z4033⟩,⟨Z984,Z2022,Z3521,Z4144⟩⟩,⟨⟨Z151,Z1214,Z2613,Z3829⟩,⟨Z521,(R u32 Z1504 32),(R (R Z2881 u52 52) u64 64),(R Z3951 u107 107)⟩,⟨(R u21 (R u1 Z842 1) 21),(R (R Z1812 u97 97) u107 107),(R Z3316 u96 96),(R Z4055 u107 107)⟩,⟨Z1026,Z2050,Z3578,Z4160⟩⟩,⟨⟨Z180,(R (R Z1310 u28 28) u58 58),(R u101 (R u85 Z2742 85) 101),Z3879⟩,⟨(R (R Z612 u74 74) u80 80),(R Z1547 u96 96),(R (R (R Z3100 u116 116) u122 122) u123 123),Z3993⟩,⟨Z922,(R u37 Z1907 37),Z3357,Z4095⟩,⟨(R u85 Z1068 85),(R u37 Z2278 37),Z3656,(R u85 Z1068 85)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u21 Z1130 21),Z2399,Z3746⟩,⟨(R u79 Z331 79),(R (R Z1391 u89 89) u123 123),Z2803,Z3914⟩,⟨Z696,(R u32 (R u16 Z1614 16) 32),(R (R Z3210 u110 110) u122 122),Z4018⟩,⟨Z962,(R u101 Z1988 101),Z3495,(R Z4131 u107 107)⟩⟩,⟨⟨(R u65 Z116 65),Z1180,(R (R Z2486 u80 80) u108 108),Z3787⟩,⟨(R u1 Z408 1),(R Z1445 u96 96),Z2842,Z3934⟩,⟨(R (R u79 Z773 79) u80 80),Z1770,Z3293,(R Z4040 u107 107)⟩,⟨Z990,Z2029,Z3540,Z4148⟩⟩,⟨⟨Z159,Z1224,(R (R Z2619 u52 52) u59 59),Z3833⟩,⟨(R Z533 u15 15),(R u32 Z1513 32),Z2888,Z3955⟩,⟨(R u85 (R u65 Z868 65) 85),(R (R Z1841 u34 34) u52 52),Z3321,Z4059⟩,⟨(R Z1039 u116 116),Z2054,Z3596,Z4164⟩⟩,⟨⟨Z184,Z1325,Z2766,Z3883⟩,⟨(R (R Z616 u80 80) u108 108),(R u32 Z1554 32),(R u57 Z3106 57),Z3999⟩,⟨Z927,(R u101 Z1934 101),Z3412,(R Z4104 u107 107)⟩,⟨(R u21 Z1078 21),Z2339,Z3663,(R u21 Z1078 21)⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),(R u21 Z1142 21),(R u79 Z2418 79),Z3758⟩,⟨(R u79 Z344 79),Z1423,Z2812,Z3918⟩,⟨(R (R (R Z720 u74 74) u80 80) u110 110),(R u37 (R u1 Z1678 1) 37),(R (R Z3233 u59 59) u64 64),Z4025⟩,⟨Z970,(R u101 Z1998 101),Z3508,Z4135⟩⟩,⟨⟨(R u65 Z127 65),(R u32 Z1193 32),Z2541,Z3810⟩,⟨Z465,(R u21 Z1467 21),Z2852,Z3938⟩,⟨(R u16 Z790 16),Z1775,Z3301,Z4044⟩,⟨(R Z1010 u28 28),Z2042,Z3566,Z4152⟩⟩,⟨⟨Z172,(R u57 Z1239 57),(R (R (R Z2644 u113 113) u116 116) u123 123),Z3861⟩,⟨Z546,Z1519,(R Z2907 u116 116),Z3960⟩,⟨Z897,(R u98 Z1845 98),Z3326,Z4063⟩,⟨(R u21 Z1046 21),Z2058,Z3616,(R u21 Z1046 21)⟩⟩,⟨⟨Z190,(R (R (R Z1339 u74 74) u89 89) u122 122),Z2771,Z3895⟩,⟨(R (R Z640 u5 5) u15 15),(R u32 Z1562 32),(R u57 Z3118 57),Z4004⟩,⟨Z933,(R u101 Z1941 101),Z3427,Z4108⟩,⟨Z1102,(R Z2350 u42 42),Z3670,Z1102⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u85 Z1107 85),Z2382,Z3719⟩,⟨Z287,(R (R Z1364 u28 28) u59 59),Z2792,Z3901⟩,⟨(R u16 Z672 16),(R u79 Z1596 79),(R (R Z3181 u58 58) u64 64),(R Z4011 u60 60)⟩,⟨Z944,(R u37 Z1970 37),Z3439,(R Z4124 u107 107)⟩⟩,⟨⟨(R u1 Z90 1),(R u85 Z1158 85),(R u16 Z2439 16),Z3775⟩,⟨Z392,Z1434,Z2824,Z3924⟩,⟨(R u79 Z764 79),(R u98 Z1754 98),(R (R Z3258 u123 123) u125 125),Z4030⟩,⟨Z981,Z2016,Z3515,Z4140⟩⟩,⟨⟨Z141,Z1201,(R u98 Z2586 98),Z3826⟩,⟨(R Z484 u42 42),(R (R Z1496 u89 89) u125 125),Z2863,Z3945⟩,⟨(R u32 (R u16 Z797 16) 32),Z1798,(R Z3313 u96 96),Z4049⟩,⟨Z1017,Z2047,Z3574,(R Z4157 u60 60)⟩⟩,⟨⟨Z177,Z1288,(R u37 (R u21 Z2719 21) 37),Z3875⟩,⟨(R u16 Z576 16),Z1544,(R u57 Z2927 57),Z3985⟩,⟨Z906,(R u101 Z1889 101),Z3337,Z4087⟩,⟨(R u85 Z1064 85),(R (R (R Z2194 u41 41) u44 44) u59 59),Z3652,(R u85 Z1064 85)⟩⟩⟩,⟨⟨⟨Z35,(R u85 Z1112 85),Z2388,Z3737⟩,⟨(R Z296 u69 69),Z1375,Z2797,Z3909⟩,⟨(R u16 Z684 16),(R Z1601 u96 96),(R (R Z3206 u122 122) u125 125),Z4015⟩,⟨Z956,(R u101 Z1985 101),Z3456,(R Z4128 u107 107)⟩⟩,⟨⟨(R u1 Z103 1),(R u85 Z1168 85),(R (R (R Z2483 u80 80) u108 108) u110 110),Z3783⟩,⟨(R Z403 u80 80),(R Z1441 u96 96),Z2839,Z3931⟩,⟨(R u79 Z770 79),(R u106 (R u98 Z1758 98) 106),(R (R Z3263 u123 123) u125 125),Z4034⟩,⟨Z985,Z2023,Z3524,(R Z4145 u60 60)⟩⟩,⟨⟨Z155,Z1215,(R (R Z2615 u52 52) u59 59),Z3830⟩,⟨Z522,Z1507,(R (R Z2884 u52 52) u64 64),Z3952⟩,⟨(R u21 (R u1 Z847 1) 21),(R (R Z1813 u97 97) u107 107),Z3317,Z4056⟩,⟨Z1029,Z2051,Z3579,Z4161⟩⟩,⟨⟨Z181,(R (R Z1311 u28 28) u58 58),Z2753,Z3880⟩,⟨(R (R (R Z613 u74 74) u80 80) u108 108),(R Z1548 u96 96),(R (R (R Z3101 u108 108) u122 122) u123 123),Z3994⟩,⟨Z923,(R u37 Z1908 37),Z3359,(R Z4097 u60 60)⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u37 Z2296 37),Z3658,(R u85 (R Z1075 u69 69) 85)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u21 Z1131 21),(R Z2406 u15 15),Z3747⟩,⟨(R u79 Z334 79),(R Z1392 u123 123),Z2804,(R Z3915 u60 60)⟩,⟨Z705,(R u32 (R u16 Z1620 16) 32),Z3211,Z4020⟩,⟨Z967,(R u101 Z1995 101),Z3500,(R Z4132 u107 107)⟩⟩,⟨⟨(R u65 Z117 65),Z1182,(R (R (R Z2487 u80 80) u108 108) u110 110),Z3789⟩,⟨(R u1 Z414 1),(R Z1446 u96 96),Z2849,Z3935⟩,⟨(R (R u79 Z774 79) u80 80),Z1771,Z3295,Z4041⟩,⟨Z992,Z2030,Z3546,Z4149⟩⟩,⟨⟨Z160,Z1227,Z2639,Z3835⟩,⟨(R Z534 u15 15),(R u32 Z1515 32),Z2893,Z3957⟩,⟨Z883,(R (R (R Z1842 u34 34) u44 44) u52 52),Z3322,Z4060⟩,⟨(R Z1040 u116 116),Z2055,Z3613,(R Z4165 u60 60)⟩⟩,⟨⟨Z185,(R (R Z1336 u89 89) u122 122),Z2767,Z3884⟩,⟨(R (R (R Z617 u74 74) u80 80) u108 108),(R u32 Z1557 32),(R u57 Z3111 57),Z4000⟩,⟨Z929,(R u101 Z1935 101),Z3417,Z4105⟩,⟨(R u21 Z1080 21),Z2343,Z3665,(R u21 Z1080 21)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u21 Z1144 21),(R u79 Z2428 79),Z3759⟩,⟨(R u79 Z346 79),Z1424,Z2813,Z3920⟩,⟨(R (R Z721 u80 80) u110 110),(R u106 (R u98 Z1749 98) 106),(R (R Z3234 u59 59) u64 64),Z4026⟩,⟨Z971,(R u101 Z1999 101),Z3509,Z4136⟩⟩,⟨⟨(R u65 Z128 65),Z1195,(R (R (R Z2562 u34 34) u52 52) u58 58),Z3816⟩,⟨Z471,Z1470,Z2855,Z3939⟩,⟨(R u32 (R u16 Z791 16) 32),Z1782,Z3302,Z4045⟩,⟨(R (R Z1011 u28 28) u52 52),Z2043,Z3568,Z4153⟩⟩,⟨⟨Z173,(R u57 Z1242 57),(R (R Z2645 u116 116) u123 123),Z3866⟩,⟨(R u79 Z555 79),Z1532,(R Z2908 u116 116),Z3981⟩,⟨Z898,(R u98 Z1848 98),Z3327,Z4064⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2060,Z3617,(R u21 (R Z1059 u5 5) 21)⟩⟩,⟨⟨Z191,(R (R Z1340 u74 74) u122 122),Z2776,Z3896⟩,⟨(R (R Z644 u5 5) u15 15),Z1571,Z3158,Z4007⟩,⟨Z934,Z1958,Z3428,Z4110⟩,⟨(R u85 Z1103 85),(R Z2351 u42 42),Z3680,(R u85 Z1103 85)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
