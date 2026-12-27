import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s2733156 : Store4 := (node (node (node (node (node (lf 141838207991812) (lf 139101174472877) (lf 69826438291535) (lf 141838207991812)) (node (lf 5838921751) (lf 127008023044231) (lf 140204511707326) (lf 5838921751)) (node (lf 26940786663461) (lf 15101206673) (lf 3440961) (lf 26940786663461)) (node (lf 3557187603) (lf 14967038159) (lf 3187075) (lf 3557187603))) (node (node (lf 4764917767) (lf 69823216672815) (lf 15973843152) (lf 4764917767)) (node (lf 846764701413228684) (lf 181425459019852) (lf 3383707) (lf 846764701413228684)) (node (lf 3288703013) (lf 14967038151) (lf 3490121) (lf 3288703013)) (node (lf 1396149973036711974) (lf 1859683) (lf 1277980) (lf 1396149973036711974))) (node (node (lf 4899086345) (lf 175926223028284) (lf 1859763) (lf 4899086345)) (node (lf 123708011454621) (lf 13758931085) (lf 3375401) (lf 123708011454621)) (node (lf 3288719399) (lf 53332555816989) (lf 3342685) (lf 3288719399)) (node (lf 4228358203) (lf 129757741613220) (lf 1867876) (lf 4228358203))) (node (node (lf 7674638256168252833928) (lf 1630279) (lf 68726792364093) (lf 7674638256168252833928)) (node (lf 30239724216359) (lf 8781650092566125265038) (lf 3424565) (lf 30239724216359)) (node (lf 35737416605713) (lf 53332690034775) (lf 3424615) (lf 35737416605713)) (node (lf 35738221977645) (lf 1941613) (lf 35738221977645) (lf 35738221977645)))) (node (node (node (lf 9798992004) (lf 139100905971869) (lf 1648386740299874350) (lf 9798992004)) (node (lf 12282159239) (lf 1035945575865442438) (lf 3187075) (lf 12282159239)) (node (lf 10920940892388331929636) (lf 5839151123) (lf 3547567) (lf 10920940892388331929636)) (node (lf 12550856883) (lf 53332690051153) (lf 3416479) (lf 12550856883))) (node (node (lf 11208351879) (lf 12953575599) (lf 15839396016) (lf 11208351879)) (node (lf 990895282853224588) (lf 1679437) (lf 3375385) (lf 990895282853224588)) (node (lf 7315234853) (lf 1761481) (lf 3244363) (lf 7315234853)) (node (lf 12282388647) (lf 1876069) (lf 117659019165736) (lf 12282388647))) (node (node (lf 110510650499205) (lf 12953575601) (lf 8389615707) (lf 110510650499205)) (node (lf 29139809902597) (lf 7449747535) (lf 3506473) (lf 29139809902597)) (node (lf 11879702695) (lf 12839366271999406604316) (lf 3440993) (lf 11879702695)) (node (lf 12685107355) (lf 13208364209916567371814) (lf 123159664394326) (lf 12685107355))) (node (node (lf 945853788618670227) (lf 47833655336967) (lf 14020088513050138345532) (lf 945853788618670227)) (node (lf 56627600613383) (lf 53331750395921) (lf 3408183) (lf 56627600613383)) (node (lf 11879702697) (lf 69825498701903) (lf 3178861) (lf 11879702697)) (node (lf 68723839311917) (lf 1639370194458083372) (lf 68723839311917) (lf 68723839311917)))) (node (node (node (lf 565253) (lf 9298023808193998979228) (lf 17114718415) (lf 565253)) (node (lf 18790662152) (lf 12101532526851584983048) (lf 3260675) (lf 18790662152)) (node (lf 11342766245) (lf 119861130453138) (lf 3342661) (lf 11342766245)) (node (lf 1482805) (lf 193520556802128) (lf 3359103) (lf 1482805))) (node (node (lf 13356032135) (lf 17114325179) (lf 811091) (lf 13356032135)) (node (lf 999903581619536014) (lf 6241755205) (lf 3490073) (lf 999903581619536014)) (node (lf 15906250925) (lf 14967087323) (lf 3178833) (lf 15906250925)) (node (lf 1499317) (lf 13134568226422340206660) (lf 1490998) (lf 1499317))) (node (node (lf 11745239183) (lf 55530505183301) (lf 8255135803) (lf 11745239183)) (node (lf 10773348923201055662084) (lf 14027448519) (lf 3244331) (lf 10773348923201055662084)) (node (lf 11745419407) (lf 139103053766813) (lf 3375461) (lf 11745419407)) (node (lf 12550824091) (lf 130857387704518) (lf 12550824091) (lf 12550824091))) (node (node (lf 434205) (lf 56630687883271) (lf 139104060407996) (lf 434205)) (node (lf 10847144912193109417990) (lf 15101206735) (lf 3522871) (lf 10847144912193109417990)) (node (lf 12953460909) (lf 15101321435) (lf 3285391) (lf 12953460909)) (node (lf 95509714830349899919622172) (lf 15906676909) (lf 95509714830349899919622172) (lf 95509714830349899919622172)))) (node (node (node (lf 1105927) (lf 35738356211759) (lf 140203773452463) (lf 1105927)) (node (lf 981886983818403986) (lf 14027399367) (lf 3416479) (lf 981886983818403986)) (node (lf 1433773) (lf 1540282755446358038) (lf 3375433) (lf 1433773)) (node (lf 103366241173668) (lf 15101305041) (lf 3473791) (lf 103366241173668))) (node (node (lf 4899020807) (lf 9371810785588751548590) (lf 2056419) (lf 4899020807)) (node (lf 15100813469) (lf 14832771277) (lf 3178789) (lf 15100813469)) (node (lf 15906349229) (lf 16846119067) (lf 3490135) (lf 15906349229)) (node (lf 1482921) (lf 13134568226422339960868) (lf 123158187999296) (lf 1482921))) (node (node (lf 6493974569610265067656) (lf 125907840344261) (lf 17114816731) (lf 6493974569610265067656)) (node (lf 125906229502117) (lf 16040714439) (lf 3178801) (lf 125906229502117)) (node (lf 1450033) (lf 139103053652125) (lf 3506533) (lf 1450033)) (node (lf 35738222026805) (lf 57731273498697) (lf 35738222026805) (lf 35738222026805))) (node (node (lf 3691175955) (lf 127008023060679) (lf 1720444884832075838) (lf 3691175955)) (node (lf 127005875364007) (lf 15101206733) (lf 3277119) (lf 127005875364007)) (node (lf 7084346957107568115856) (lf 140202699612375) (lf 3391859) (lf 7084346957107568115856)) (node (lf 139100906021045) (lf 139104127590573) (lf 139100906021045) (lf 139100906021045))))) (node (node (node (node (lf 1106053) (lf 139101174472861) (lf 69826438291503) (lf 1106053)) (node (lf 47832446984199) (lf 963883583378350214) (lf 140204511576254) (lf 47832446984199)) (node (lf 26940786663433) (lf 8265082710607389065360) (lf 3473729) (lf 26940786663433)) (node (lf 3959873587) (lf 17114587351) (lf 3219847) (lf 3959873587))) (node (node (lf 4765048839) (lf 11732696719070832541742) (lf 15973843120) (lf 4765048839)) (node (lf 990879889489084556) (lf 1695949) (lf 3178761) (lf 990879889489084556)) (node (lf 4094042157) (lf 14430036119) (lf 3539273) (lf 4094042157)) (node (lf 1396149973036711958) (lf 6913040483) (lf 117658213859356) (lf 1396149973036711958))) (node (node (lf 4899282953) (lf 175926223028272) (lf 137454121795762) (lf 4899282953)) (node (lf 1351717) (lf 15906480269) (lf 3408169) (lf 1351717)) (node (lf 4228259887) (lf 68725987057741) (lf 3318163) (lf 4228259887)) (node (lf 4094124083) (lf 1892455) (lf 1884262) (lf 4094124083))) (node (node (lf 188435) (lf 47834058006599) (lf 1711436586065690716) (lf 188435)) (node (lf 56628003282983) (lf 1712209) (lf 3473717) (lf 56628003282983)) (node (lf 35737416572945) (lf 69825498701915) (lf 3457383) (lf 35737416572945)) (node (lf 35738221977629) (lf 68726792429645) (lf 35738221977629) (lf 35738221977629)))) (node (node (node (lf 73733) (lf 139100905906333) (lf 17114718439) (lf 73733)) (node (lf 14429905047) (lf 1646665) (lf 3195139) (lf 14429905047)) (node (lf 10920940888539839889416) (lf 6107586579) (lf 3178821) (lf 10920940888539839889416)) (node (lf 12282388627) (lf 1585320401457348688) (lf 3441021) (lf 12282388627))) (node (node (lf 13355835527) (lf 140200686117039) (lf 1007715) (lf 13355835527)) (node (lf 855771900466610318) (lf 5436448837) (lf 3408153) (lf 855771900466610318)) (node (lf 7315365933) (lf 1843401) (lf 3260747) (lf 7315365933)) (node (lf 12819292327) (lf 55531981545509) (lf 123156577386536) (lf 12819292327))) (node (node (lf 95118293082253) (lf 12953575585) (lf 8389615675) (lf 95118293082253)) (node (lf 55528894308389) (lf 6375989319) (lf 3522857) (lf 55528894308389)) (node (lf 12819243183) (lf 12839492372788972978204) (lf 3490145) (lf 12819243183)) (node (lf 16845873339) (lf 13208337187768711561254) (lf 125359358771296) (lf 16845873339))) (node (node (lf 237587) (lf 56629748359175) (lf 139105000063196) (lf 237587)) (node (lf 56628540203047) (lf 53331750363153) (lf 3424567) (lf 56628540203047)) (node (lf 12953460911) (lf 69825364451415) (lf 3309933) (lf 12953460911)) (node (lf 68723839311901) (lf 1639378441399271468) (lf 68723839311901) (lf 68723839311901)))) (node (node (node (lf 11074117765) (lf 1564735) (lf 17114718383) (lf 11074117765)) (node (lf 1270064574820999186) (lf 12101532530700077023240) (lf 3293443) (lf 1270064574820999186)) (node (lf 11879653543) (lf 1761367) (lf 3227975) (lf 11879653543)) (node (lf 3557187621) (lf 15101321437) (lf 3383707) (lf 3557187621))) (node (node (lf 1122313) (lf 12819292335) (lf 811059) (lf 1122313)) (node (lf 999903581216882830) (lf 7315497029) (lf 3522841) (lf 999903581216882830)) (node (lf 12684992677) (lf 14832853203) (lf 3359063) (lf 12684992677)) (node (lf 1581239) (lf 13134568226422340206628) (lf 109964048269376) (lf 1581239))) (node (node (lf 13892722831) (lf 55530236715013) (lf 17114833147) (lf 13892722831)) (node (lf 10773348927599370608644) (lf 14966989007) (lf 3260715) (lf 10773348927599370608644)) (node (lf 16040452263) (lf 139103322218701) (lf 3391845) (lf 16040452263)) (node (lf 16845856923) (lf 130857387704486) (lf 16845856923) (lf 16845856923))) (node (node (lf 434181) (lf 12027736546106405347334) (lf 2089087) (lf 434181)) (node (lf 127005338443943) (lf 14027448465) (lf 3359035) (lf 127005338443943)) (node (lf 11879686289) (lf 140202833862863) (lf 3309935) (lf 11879686289)) (node (lf 95509714816837451367415836) (lf 16980484301) (lf 95509714816837451367415836) (lf 95509714816837451367415836)))) (node (node (node (lf 2617319431) (lf 69823350956087) (lf 1144045712428351662) (lf 2617319431)) (node (lf 1286173) (lf 14027399365) (lf 3449251) (lf 1286173)) (node (lf 1532077) (lf 1540278906820018198) (lf 3408201) (lf 1532077)) (node (lf 1499191) (lf 15101304993) (lf 3506559) (lf 1499191))) (node (node (lf 2751537157) (lf 1581121) (lf 2056403) (lf 2751537157)) (node (lf 12953329809) (lf 15906513101) (lf 3309861) (lf 12953329809)) (node (lf 15906218125) (lf 9224371956933029675162) (lf 3539287) (lf 15906218125)) (node (lf 1581225) (lf 129757741859012) (lf 1638472) (lf 1581225))) (node (node (lf 7674566190327676371080) (lf 125907571875973) (lf 17114816699) (lf 7674566190327676371080)) (node (lf 125906229436549) (lf 13893165199) (lf 3211569) (lf 125906229436549)) (node (lf 35737416622121) (lf 1008927827197264028) (lf 3539301) (lf 35737416622121)) (node (lf 35738222026781) (lf 57731273498665) (lf 35738222026781) (lf 35738222026781))) (node (node (lf 5838659603) (lf 127007083520135) (lf 1720444884831944766) (lf 5838659603)) (node (lf 127005875298439) (lf 14027432081) (lf 3350935) (lf 127005875298439)) (node (lf 1466419) (lf 14967070935) (lf 3539315) (lf 1466419)) (node (lf 139100906021021) (lf 139104127393965) (lf 139100906021021) (lf 139100906021021))))) (node (node (node (node (lf 1204357) (lf 103915996946589) (lf 69826438094895) (lf 1204357)) (node (lf 10256777044238822162438) (lf 1035941177416278150) (lf 140203706269886) (lf 10256777044238822162438)) (node (lf 26940786647049) (lf 1728595) (lf 3506497) (lf 26940786647049)) (node (lf 3691405331) (lf 17114587343) (lf 3375485) (lf 3691405331))) (node (node (lf 11208302727) (lf 12953575611) (lf 130857723101360) (lf 11208302727)) (node (lf 990895282853224602) (lf 1794255) (lf 3277077) (lf 990895282853224602)) (node (lf 7315267629) (lf 999917328870719638) (lf 3162443) (lf 7315267629)) (node (lf 1396146124410372118) (lf 15504023779) (lf 123155772080156) (lf 1396146124410372118))) (node (node (lf 79791760605864921497911300) (lf 175926223011888) (lf 2056315) (lf 79791760605864921497911300)) (node (lf 29140078370853) (lf 1695823) (lf 3424553) (lf 29140078370853)) (node (lf 7449485359) (lf 53332555702301) (lf 3375457) (lf 7449485359)) (node (lf 94905178124558541550665754) (lf 61029808136231) (lf 2064508) (lf 94905178124558541550665754))) (node (node (lf 12013756563) (lf 56630151028807) (lf 1711436586065690684) (lf 12013756563)) (node (lf 30239321546759) (lf 53331750412361) (lf 3522869) (lf 30239321546759)) (node (lf 11215841098488869093392) (lf 53332690001999) (lf 3506535) (lf 11215841098488869093392)) (node (lf 68723839311925) (lf 68726792429613) (lf 68723839311925) (lf 68723839311925)))) (node (node (node (lf 4630585349) (lf 9298023808194401697964) (lf 16040911055) (lf 4630585349)) (node (lf 963870385950048390) (lf 40136939708425) (lf 3227907) (lf 963870385950048390)) (node (lf 10920940892388331929608) (lf 14698602707) (lf 3227973) (lf 10920940892388331929608)) (node (lf 12550824083) (lf 193520556818524) (lf 3506557) (lf 12550824083))) (node (node (lf 11208417415) (lf 17114341567) (lf 1007699) (lf 11208417415)) (node (lf 999903581619568790) (lf 6241787981) (lf 3424537) (lf 999903581619568790)) (node (lf 11879686309) (lf 15034138824) (lf 3293515) (lf 11879686309)) (node (lf 12282290327) (lf 59930430971941) (lf 1474612) (lf 12282290327))) (node (node (lf 112710479126669) (lf 12953559217) (lf 8523833435) (lf 112710479126669)) (node (lf 55528088969221) (lf 7449731143) (lf 3162411) (lf 55528088969221)) (node (lf 16040468655) (lf 139103322218715) (lf 3514795) (lf 16040468655)) (node (lf 12819325083) (lf 127008828350631) (lf 12819325083) (lf 12819325083))) (node (node (lf 434195) (lf 56630687948871) (lf 139105000063164) (lf 434195)) (node (lf 56628540137479) (lf 12396576851988690042896) (lf 3473719) (lf 56628540137479)) (node (lf 11879702673) (lf 69825364418639) (lf 3342701) (lf 11879702673)) (node (lf 68723570810925) (lf 16980484325) (lf 68723570810925) (lf 68723570810925)))) (node (node (node (lf 13221601413) (lf 35738356244535) (lf 16040714415) (lf 13221601413)) (node (lf 12550643867) (lf 12101532530700077006856) (lf 3326211) (lf 12550643867)) (node (lf 385069) (lf 52232641470535) (lf 3293511) (lf 385069)) (node (lf 1387141674136125476) (lf 15101321425) (lf 3408255) (lf 1387141674136125476))) (node (node (lf 1140924423) (lf 17114325175) (lf 679987) (lf 1140924423)) (node (lf 10805813393) (lf 7315628109) (lf 3244315) (lf 10805813393)) (node (lf 11611185293) (lf 16846135515) (lf 3424599) (lf 11611185293)) (node (lf 1499305) (lf 13134550210374361710628) (lf 1572928) (lf 1499305))) (node (node (lf 927837190414786694) (lf 1459208065542299652) (lf 16980599003) (lf 927837190414786694)) (node (lf 125905692598437) (lf 16040730831) (lf 3309867) (lf 125905692598437)) (node (lf 16040583343) (lf 123709890863261) (lf 3424613) (lf 16040583343)) (node (lf 9224227824150620029082) (lf 127008761233574) (lf 9224227824150620029082) (lf 9224227824150620029082))) (node (node (lf 1243022086335774724) (lf 12027736550504854511622) (lf 69826438225983) (lf 1243022086335774724)) (node (lf 127005875314855) (lf 14027432137) (lf 3440955) (lf 127005875314855)) (node (lf 11879653521) (lf 15101321423) (lf 3342703) (lf 11879653521)) (node (lf 106115557187741) (lf 16980484269) (lf 106115557187741) (lf 106115557187741)))) (node (node (node (lf 4764803079) (lf 69823350956079) (lf 16040960209) (lf 4764803079)) (node (lf 6241624093) (lf 936859236700815496) (lf 3514795) (lf 6241624093)) (node (lf 12483674284) (lf 1540282755446259734) (lf 3424585) (lf 12483674284)) (node (lf 30239992635415) (lf 15101206689) (lf 3539327) (lf 30239992635415))) (node (node (lf 4899020805) (lf 1441187619047702576) (lf 2056371) (lf 4899020805)) (node (lf 15100813457) (lf 14832738501) (lf 3211559) (lf 15100813457)) (node (lf 8707709976289488437388) (lf 1810525) (lf 3178845) (lf 8707709976289488437388)) (node (lf 105565331554472) (lf 129757741858980) (lf 1753174) (lf 105565331554472))) (node (node (lf 7674638256168252850316) (lf 125907840311429) (lf 16846119099) (lf 7674638256168252850316)) (node (lf 810742502202318980) (lf 16040845519) (lf 3375413) (lf 810742502202318980)) (node (lf 35737416622097) (lf 1135028616763637916) (lf 3359079) (lf 35737416622097)) (node (lf 68723839311931) (lf 57731273269289) (lf 68723839311931) (lf 68723839311931))) (node (node (lf 3691175943) (lf 127008023109831) (lf 1720444884026638398) (lf 3691175943)) (node (lf 819750800968704134) (lf 15101206729) (lf 3375425) (lf 819750800968704134)) (node (lf 3691421747) (lf 17114587355) (lf 3252619) (lf 3691421747)) (node (lf 139101174472885) (lf 1135037413527748780) (lf 139101174472885) (lf 139101174472885))))) (node (node (node (node (lf 1204359) (lf 139100905971885) (lf 1648378493358686254) (lf 1204359)) (node (lf 14429642899) (lf 1035945575462789254) (lf 3162371) (lf 14429642899)) (node (lf 10920688686960707141640) (lf 6107619411) (lf 3522881) (lf 10920688686960707141640)) (node (lf 12550840499) (lf 1843297) (lf 3391869) (lf 12550840499))) (node (node (lf 13355786375) (lf 140200686117051) (lf 15973613744) (lf 13355786375)) (node (lf 990895282651873420) (lf 14631420108) (lf 3277079) (lf 990895282651873420)) (node (lf 4094009381) (lf 1843415) (lf 3195211) (lf 4094009381)) (node (lf 1396149973036613654) (lf 15436906723) (lf 1376296) (lf 1396149973036613654))) (node (node (lf 110510650499207) (lf 12953575613) (lf 8523849851) (lf 110510650499207)) (node (lf 55528357437477) (lf 5436465223) (lf 3457321) (lf 55528357437477)) (node (lf 7449600047) (lf 68725987057693) (lf 3408225) (lf 7449600047)) (node (lf 12819341499) (lf 13208364209916567371846) (lf 2080894) (lf 12819341499))) (node (node (lf 14161240211) (lf 56630687899719) (lf 1711436586065559612) (lf 14161240211)) (node (lf 56628540153895) (lf 53331750395977) (lf 3359031) (lf 56628540153895)) (node (lf 11215908654132681342992) (lf 69825498701911) (lf 3539303) (lf 11215908654132681342992)) (node (lf 35738221912093) (lf 68726792233005) (lf 35738221912093) (lf 35738221912093)))) (node (node (node (lf 303109) (lf 9298023808194401697948) (lf 16040911023) (lf 303109)) (node (lf 188425) (lf 12101532530700077023300) (lf 3252619) (lf 188425)) (node (lf 10920940892388331913224) (lf 14698569875) (lf 3293509) (lf 10920940892388331913224)) (node (lf 837769598330101906) (lf 193520556818512) (lf 3539325) (lf 837769598330101906))) (node (node (lf 13355901063) (lf 12819325111) (lf 1007667) (lf 13355901063)) (node (lf 999903581619568782) (lf 7315529805) (lf 3473689) (lf 999903581619568782)) (node (lf 12685025453) (lf 6376104027) (lf 3342667) (lf 12685025453)) (node (lf 855784546461073558) (lf 59930162274341) (lf 105565330604086) (lf 855784546461073558))) (node (node (lf 9731956871) (lf 869299194305052832) (lf 8523833403) (lf 9731956871)) (node (lf 55528894341157) (lf 7449862223) (lf 3195179) (lf 55528894341157)) (node (lf 12819226791) (lf 123709890977949) (lf 3539297) (lf 12819226791)) (node (lf 16845889723) (lf 131407143297191) (lf 16845889723) (lf 16845889723))) (node (node (lf 237573) (lf 47834057990151) (lf 139104999932092) (lf 237573)) (node (lf 10847144907794660253702) (lf 14027448521) (lf 3506487) (lf 10847144907794660253702)) (node (lf 11879686313) (lf 140202833862875) (lf 3211631) (lf 11879686313)) (node (lf 68723570810909) (lf 15906676941) (lf 68723570810909) (lf 68723570810909)))) (node (node (node (lf 13221798021) (lf 69823350956091) (lf 140203773452495) (lf 13221798021)) (node (lf 14698127515) (lf 13490512069) (lf 3350935) (lf 14698127515)) (node (lf 163831125229612) (lf 1540282755446358086) (lf 3342663) (lf 163831125229612)) (node (lf 12685058213) (lf 15101321377) (lf 3441023) (lf 12685058213))) (node (node (lf 2751537159) (lf 17114325167) (lf 1666398938913718322) (lf 2751537159)) (node (lf 12953329821) (lf 14027432133) (lf 3326235) (lf 12953329821)) (node (lf 15906218149) (lf 14698569883) (lf 3473751) (lf 15906218149)) (node (lf 1581237) (lf 13134568224772871192612) (lf 117660629778496) (lf 1581237))) (node (node (lf 44533509398537) (lf 1459221259950268420) (lf 16980598971) (lf 44533509398537)) (node (lf 125905424130181) (lf 14966972615) (lf 3326251) (lf 125905424130181)) (node (lf 16040452239) (lf 139103322218653) (lf 3457381) (lf 16040452239)) (node (lf 1548349) (lf 130857387475110) (lf 1548349) (lf 1548349))) (node (node (lf 1237015) (lf 127007486189767) (lf 1720444884832075870) (lf 1237015)) (node (lf 127004935774343) (lf 114912724066449) (lf 3277117) (lf 127004935774343)) (node (lf 12953460881) (lf 17114603743) (lf 3482023) (lf 12953460881)) (node (lf 103916399665309) (lf 15906480301) (lf 103916399665309) (lf 103916399665309)))) (node (node (node (lf 2617434119) (lf 69823216705591) (lf 16040960177) (lf 2617434119)) (node (lf 103914386186381) (lf 745551) (lf 3547567) (lf 103914386186381)) (node (lf 1417261) (lf 14430134471) (lf 3457353) (lf 1417261)) (node (lf 34638307581975) (lf 1013431976714698912) (lf 1179664) (lf 34638307581975))) (node (node (lf 2751602697) (lf 1441187619047702576) (lf 1859795) (lf 2751602697)) (node (lf 15101075617) (lf 15906480325) (lf 3309863) (lf 15101075617)) (node (lf 1433647) (lf 68725987057755) (lf 3277149) (lf 1433647)) (node (lf 1531963) (lf 125909249589412) (lf 1835104) (lf 1531963))) (node (node (lf 7674638256168252850312) (lf 112163609419908) (lf 2072701) (lf 7674638256168252850312)) (node (lf 1368103) (lf 16040714383) (lf 3391797) (lf 1368103)) (node (lf 35737416605737) (lf 1826911) (lf 3408231) (lf 35737416605737)) (node (lf 68723570860085) (lf 57731139051561) (lf 68723570860085) (lf 68723570860085))) (node (node (lf 5838659591) (lf 127007486173319) (lf 140204511707358) (lf 5838659591)) (node (lf 1384489) (lf 14027399313) (lf 3408193) (lf 1384489)) (node (lf 3959857203) (lf 140202699579599) (lf 3449251) (lf 3959857203)) (node (lf 106115557073053) (lf 1957999) (lf 106115557073053) (lf 106115557073053))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4722e6c44708f5 0x11ea113c2270456 0x16242a9422b885a 0x1284299831c8aa7) (w 0x14ca2e7c0910952 0x164c27345d18b26 0x161a2eac4a90ba7 0x17662a385d78b12)) (q (w 0xf8c1a1838d08c6 0xb0415e80a68bb7 0xdc01d80008bbb 0x1560ab80548bbf) (w 0x11fa0abc44107a5 0x10bc0d145e18876 0x12742cb84ef08f6 0x127629a85390936))) (q (q (w 0x11aa2f1c4350631 0x164c2c845e588a6 0x17141f685c08bcf 0x894114811c8bd3) (w 0x17ae2c484fe844b 0x1512293c5830a4d 0x15fc27045ed8b26 0xe0c116848289c3)) (q (w 0x158c2bb85368bdf 0x17b62f685328a6f 0x14142a5c54d0a95 0x17ce2f584de8be3) (w 0x10b423b45f5847a 0x17e62c485468bef 0x11ea2fdc45308d9 0x164c27e45fd8436)))) (q (q (q (w 0x18062e984fc8bff 0x11c2301c4e70341 0x1804121460587da 0x13542a1852c8c0f) (w 0x135a304c1170542 0xed226bc117092e 0x162426f460b8866 0xd641f984708c1b)) (q (w 0x18462ff85908c1f 0x11ea309c5930ab9 0xcf42374615889a 0x18661a882a68c2f) (w 0xc6226ac4d5022d 0x1804120461b8456 0x128427381a48c03 0x119c270858a8c3b))) (q (q (w 0x18860ac82448c3f 0x682311c3bd0b81 0x18040d046258436 0x17ac2c346278436) (w 0x130a2f5c2410b0f 0x1402314c4df0b12 0x110a315c4c50afe 0x187c0ca462d88ba)) (q (w 0x15ba0f7c1ef068e 0x149e20382a10a4e 0x147229ac57f0a69 0x15262a4851d8afe) (w 0x18be1c7861f8526 0x13aa318c45308fd 0x684275c5970afe 0x15f4246463388f6))))) (q (q (q (q (w 0x18de00084d10c6b 0x131231cc2070239 0x7e431c463b8afe 0x431a852883f3) (w 0x176423346358542 0x65231cc3910bb3 0x10ac1d9463d82fa 0x19061b383168c7f)) (q (w 0x25e04b83510675 0x47219dc17d0341 0x18620fdc1fb0416 0x32c1da435986b2) (w 0x125624b84948c33 0x2c224bc1890885 0x153429c46438646 0xe32322c4ef0a73))) (q (q (w 0x86c19d46478a8a 0x192e22a84428c93 0x115c15383fb0239 0x7ec238846f08aa) (w 0x111c233464d86b2 0x190e05b86428c9f 0x17e61c885f909bd 0x902328c299084d)) (q (w 0x19561c686538be2 0x119a32bc3ef0775 0x17cc12045eb8bd6 0xb441fb82a68be7) (w 0x44c32cc4270846 0x17641c6465b823a 0x109c09884208bb3 0x197e190847e8cbb)))) (q (q (q (w 0x196a330c3210909 0x198e01880fd08b2 0xb5c14181130ca1 0x3f4118866308fe) (w 0x198e1898031029e 0x19960a4811301f9 0x121416b82830ca2 0x198e18980310cc6)) (q (w 0x194409882990841 0xb5c22d8283023a 0x3e40d584850902 0xf3c01883130cc6) (w 0x116422d865a8263 0x53c0d5847f01fa 0x196e01886610642 0x16f222dc45b0239))) (q (q (w 0x4c61e781310cb6 0x91432dc58708c9 0x189a331c1e50cc3 0x692333c17d03ca) (w 0x5f418e86458c8a 0x19ae1b386698102 0xa0c336c2d1084d 0x3f40a4866f8ca2)) (q (w 0x19ce01881b30ce3 0x109a338c0310ce1 0xf8433046218c42 0x109c330c42102b2) (w 0x194233ac3cf05a2 0x19d414182990cc2 0xf3c01885ad03ca 0x111c33881b10b6a)))))) (q (q (q (q (q (w 0x1482328c3cf0ce6 0x198626485218a9a 0x19442e346718526 0x1944089866e8ca3) (w 0x16d2328c3cf0062 0x6ec2d885ad0cce 0x199e06f80f50372 0x110c0f5817b0c4d)) (q (w 0x2cc05a83390b42 0xaec15383030162 0x53c0a484270846 0xe1c07e85b102a2) (w 0x2d4056467381be 0xaec15383030672 0x19d61c384270846 0x65406180cb0c45))) (q (q (w 0xf8427f849909be 0x12660f28663048a 0x4740258139014d 0xa9c22e8339066a) (w 0x109c211859f0576 0x168424c815902c6 0x127c259433580e2 0x126603885a08673)) (q (w 0x64c08344b38cea 0x914280849b098a 0x79419a84b302b2 0x6a40d884430b5a) (w 0x37c33980f90356 0x111c1e683cf0062 0x16ec33385a70086 0x1c432185a0820f)))) (q (q (q (w 0x3f42d68151029e 0x41c2da81b3036e 0xc8419185c70cce 0x194413c827d063e) (w 0x42a083c1310062 0x20a8c3df0ce2 0x180a0c9c48f091a 0x52412743358942)) (q (w 0xaec1fe449b829e 0xa42259c423084e 0x25405644c587be 0x180e01f8090815b) (w 0x1312311c30d0c59 0x135c2ba44c58086 0x132e24f84ca8c87 0x472328c49f09e1))) (q (q (w 0x127c272466781e6 0x18de31b811689cb 0x45a338c5490721 0x10c14844d189a2) (w 0x14a629482a08ce7 0x7de10281f70239 0x125a32fc4530cbd 0x44c08e80fd08ae)) (q (w 0x1976213865d0292 0x12aa33ac3ed0779 0x146a26fc4df0b12 0x154c26146778aa6) (w 0x10f430b83908cf3 0x86c30386248c2f 0x147e2bb851e8c0f 0x1940c7467b895e))))) (q (q (q (q (w 0x189421785fc80cb 0x128625084e70b22 0x90a2c8c38f0a8a 0xfe41de467d8a02) (w 0x185c24f854e8cff 0x189c31281d709e2 0x4bc238449f82f6 0xc432e82b90cb2)) (q (w 0x115c153811d07f6 0x1754048412f88aa 0x1224243800087f7 0x12262bb84c6890f) (w 0x191418d44c7895e 0x185e03b831c89e3 0x432cc07d0121 0x1236247848d0bbe))) (q (q (w 0x1404247c57f0959 0x177e2298480895b 0xb8c153849f0c95 0x16c4213842307e6) (w 0x19b42de831f0b8e 0x127e1e683cf01be 0x127c336c3130cdd 0x52407c85df0b6a)) (q (w 0x5261e78031029e 0x51c20382170c85 0x19b224fc47708f6 0xcb2321c3cf0062) (w 0x1a0e1898681870e 0x190412285ff0a65 0x19742d0830503c6 0xa642d685c70c9a)))) (q (q (q (w 0xf34130868304ee 0x3f40d585df0362 0x5641e780310292 0x19b213bc5b50c86) (w 0xf3c01882770226 0x9e613c85bc84ef 0x5f431381e30b41 0x16c42d685c70c9a)) (q (w 0x19bc13e865f0b6a 0x37c07a81b90226 0x3d60a483cf0062 0x9f418f812f0885) (w 0xf341e78387065a 0x3d401880fd0352 0x3d60a4827704f2 0xb8c2f480cb02a1))) (q (q (w 0xc7c021865d0846 0x19ac13c85bd0b76 0x169c2d885ad0b8e 0x199407e814f0bbe) (w 0x3d40dd81b70366 0xf3c01880df04c2 0xe3207ac45f079a 0x12b4048409d813a)) (q (w 0x10c048412f848a 0x41e08385c48293 0x54606583df0215 0x41a13bc6010675) (w 0x17b41c740f581ea 0x19ec0484107863a 0xa660b9805c84f3 0x1302182c5f10721))))))) (q (q (q (q (q (q (w 0xf3e27383cd8b26 0x110a273c5f30329 0x8320e9c1d303a2 0x58c12241c98392) (w 0x83c08d8210841b 0x4c609885c6841f 0x108a108c4330765 0xf1a299c4270576)) (q (w 0x165a2f9c31b0862 0xe941ea45ff8afe 0x7d40ff811c8c87 0x19761bb848283eb) (w 0x155232fc6770521 0x17fc2b045558afe 0x158e2bb85628ac3 0x155a1e6c3cd0ab9))) (q (q (w 0x2540ea45578aee 0x15de04a80a48abb 0xf522bfc3ed08d9 0x10e42404027804e) (w 0x19ae205847e8bff 0x2c224ac4950001 0xe8c1e4466d80a2 0x141e28485068cdf)) (q (w 0x142613383a30795 0x16233bc45b0901 0xeea014c0250052 0xf4233dc3ef04b2) (w 0x104c22d4685874a 0x120a343c4850906 0x1a2622d811d0462 0x19202ac2df00a9)))) (q (q (q (w 0xf64284406583a2 0xb7e249800083a3 0x2245c48b0001 0x133408b40018922) (w 0x124e26781168923 0x71208bc4d3022d 0x13d40e244cd89e6 0x133e29282a0838b)) (q (w 0xa82269c52b0541 0x14bc15044f38a5a 0x13d62bc84368543 0x133221bc57b086d) (w 0x162427a44cd8b26 0x12c62a684b089eb 0x133a248c5810921 0x160c24544cf8b02))) (q (q (w 0x124e2c184928917 0x144a284c57d0a19 0x15c4000450d8afa 0x45e2b881168003) (w 0x143a269c57109a5 0x150c28a450f8a86 0xb7e2a182de8a27 0x12da279c54309e5)) (q (w 0x182c0ca44b789f6 0x13ee30685530196 0x14562ce86510345 0xc7418482690325) (w 0x19c414a45258632 0x38c07486368a57 0x14be22984828a5b 0x18522a1c0790325))))) (q (q (q (q (w 0x39c337454d86c6 0x15e60c3855c8ae3 0x67e048819f0219 0x18da2bdc0790c69) (w 0x42c0d080cd0306 0xdec18680968afb 0xce40cf409788aa 0x4253419f8996)) (q (w 0xdc24a4085810a 0x1e40d1437b8076 0x38426b84950306 0x43406680c701ca) (w 0x6140d144a7821e 0xdec253458180f2 0xd8c1c6437b8b02 0x6741d584f4894f))) (q (q (w 0x676048810f021a 0x11ba1d5c4350345 0x45c27b44f588ae 0x12920f9c1f309ef) (w 0x1d403e80018002 0x2440878581001e 0x132c19c8651033e 0xd061a084a6833f)) (q (w 0x129632884cb06f5 0x692253c06b05bd 0x1f42a1458381ca 0x162622584668a87) (w 0xdc048801f0215 0xfaa2c9c4cb0672 0xfae09284cf0ad2 0x59c26cc49109b1)))) (q (q (q (w 0x182e00883b882cf 0xbb617684cf0a61 0x14c612a84950a21 0x8d429746158022) (w 0x24408181a48ce3 0x1622081c3390ca2 0x403a458983ba 0x8601083ca8003)) (q (w 0x1d60a281410cdd 0x1a2e16582cf078d 0x33404880630929 0x7c0104105820a) (w 0x1a361d183b08043 0xee2305c0cd0c15 0xd2a347c2b1056a 0x134c0c9853f00d6))) (q (q (w 0x15ec081406b8a52 0xecc1dc84330022 0x40e2c9868f07d6 0xfae10b844f08f5) (w 0x11da2bdc2b50761 0x164e1b4838f0592 0x1a3e1f2812308c9 0x22348c2170481)) (q (w 0x18fc3474693802e 0xdc32c463f87ca 0x1a3e007810a8cb3 0xee066803b021d) (w 0xf5a289c51304e9 0x10ac2c946958816 0x1a661b4847a8d2f 0x18c234dc44f08f1)))))) (q (q (q (q (q (w 0xfd42fd469d8822 0xb82350c2070d3f 0x14c179840d04fa 0x5c412742e18702) (w 0x1a8e11680b70d0e 0x1a96279856b07d1 0x1a42353c575080d 0x57c26a469183ba)) (q (w 0x3e41e946a982b6 0x152414a46ab881e 0x179c23d4549871e 0x13e411146ad89fa) (w 0x16242c386908447 0x90c315810c89f3 0x1abe07082190b13 0x123c04880790125))) (q (q (w 0x90427e8501099a 0x77422582150306 0x1ac435484a48d63 0xa8414a84b70a46) (w 0x86c1b4838909e6 0x10c19f8343068e 0x196430581928713 0x194419c85550b02)) (q (w 0xf8c231858f0b16 0x56c0af84d10c12 0xdec1f182a0896f 0x174c2eb863b08c6) (w 0x90c27e84ff0a02 0x111c1b48363096e 0x9021bdc4f90436 0x187c1c844b78a0e)))) (q (q (q (w 0x79e0f384d489f3 0x90c1228217043a 0x187e35682408c17 0x85c227834b03b6) (w 0x1ab626786090a7a 0xec086801f00d5 0x1404247863b0122 0x13cc29e834b0c16)) (q (w 0xee02183df099e 0x1232035c3eb0c11 0x194419c85290b02 0x14ac2a7825304a2) (w 0xfae02183df0722 0x12360af815b0d59 0x182e121861108f9 0x19da31dc2df0d51))) (q (q (w 0x89e0b8816b044e 0x64c13082530521 0x1dc03c807d064a 0xed433c810a8cef) (w 0x9d433cc3a301ce 0x196413a46ad8522 0xce430985710a1a 0x153c2a284750a52)) (q (w 0x14ac1c883eb04a2 0xda402183df09f2 0x39c08543eb86c6 0x13e61fd81a688eb) (w 0x2ee0bb80bb049d 0xf6c2b882cd0795 0x11da295c0e70746 0x54c08e46b187fe))))) (q (q (q (q (w 0x10e422b83d507a2 0x1ace238846f07ea 0x11b235ac3390cb1 0x55434446b788ae) (w 0x1a86350852f0c62 0x16ea35cc5d50b01 0x160431d46bb8086 0x141c32886910486)) (q (w 0x18ee10d85cd0b3a 0x176235ec1b10b61 0x10e41e946bf888e 0x242360c40b08fe) (w 0x159419c85210cee 0x170c26885710ace 0xffc205843b023e 0x86424284830d0e))) (q (q (w 0x19de1ef8213042a 0x3d423f843907a1 0x159a360c6c10816 0x19bc0d086c38ca2) (w 0x11fc22183ff02f6 0x160432c800088ff 0x130426485d30962 0x1b1e11b86868d8b)) (q (w 0x30c0cc820503ee 0x26c362810b0d93 0x7ac2f546cb8322 0x94c36545eb868e) (w 0x19e2365c5a107be 0x17ac2d086cb0d92 0xf7c23f843d088a 0x39c33b86a10b8a)))) (q (q (q (w 0x19640ad857c88ff 0xce426582430b02 0x159c08f85070ca2 0xffc209866f0d12) (w 0xe9c073847f0bc2 0xf7c33b86c10b86 0x196c120447f8b82 0xda41b184f28bc3)) (q (w 0x18ec35a859c8cb7 0x1aa432d867788f6 0x42c1d785e103ba 0x94c12886c5021a) (w 0x86c22385eb07be 0xf7c1c4837a8d43 0x1964289829086f7 0xce40cf851d0d52))) (q (q (w 0x16742cb82e50306 0xdec23d85910c66 0x111c2f583df0d42 0x13ac2c043898436) (w 0xa84203849508f2 0x196c1b483630ae6 0x86c12982510c76 0x11841c64513888e)) (q (w 0x154c2a582410772 0x16542cd80cd0a0e 0xdec23d863b0b3a 0xe2407080e50a26) (w 0xe26223821b07be 0x19e41bd80cd0ced 0x111c1c480e70d42 0x42a1bdc21b07be)))))))) (q (q (q (q (q (q (q (w 0x132c2528659020a 0x56c35741058672 0xda41b185288713 0x132c354819c8773) (w 0x165421a81830672 0x11342a686330b3a 0xee42c882e50a52 0x94c128854305be)) (q (w 0x13e403e807907be 0x57c2be419d8436 0x148c0cf86510996 0xb9c1f58295068a) (w 0x1f403c83df0712 0x11860ce821b09f2 0x41406685230d59 0xee4150850d0a86))) (q (q (w 0xf7c1b4836308c2 0x67410d84f900fa 0xed4063857c820b 0x10cc32884cb0aa6) (w 0x11ec319859d0b2a 0x181c091860888c3 0x10bc227844d0c4e 0x164417282e708c2)) (q (w 0x1e403e819d020a 0xf7c1c4821b09f2 0x64c35c8090820b 0x274000419d8a86) (w 0x19442a582410b02 0x2762ce859b0a0e 0x14a416682e50c5d 0xee404e854d08fa)))) (q (q (q (w 0xf7c1298251033a 0x1a6c354409d8436 0x148c28c84a50bce 0x14342038275098a) (w 0x196c1dc82a10ae6 0xd8c1b4821b07be 0x154c0808102833b 0xd14291851b033e)) (q (w 0x67417383eb052a 0xf7c1c4836906c6 0x414072809d01ce 0x18241a081f28207) (w 0x4742cd81bf0a96 0xfd41ff840f08fa 0x48c0ac8429084e 0xea0cec2410486))) (q (q (w 0x152c2a6838d091a 0x67427e85050bce 0x152417182e505ce 0x3942e1809d0206) (w 0x17141c4810501ce 0x11fc2e3821b06f6 0x6442dd85c107be 0xee35e86bb0b6a)) (q (w 0xf5a081c3350981 0x171a0cfc40d04fa 0x7ce10d81bf8706 0x6440df81050b75) (w 0xc8434a41058b82 0x11f213ac5c70b86 0x13f41eb85e707fe 0xb94173819d0642))))) (q (q (q (q (w 0x2742e2854905c6 0x16ec2e1837b07be 0x38407282750322 0x41407381f301be) (w 0x1aec2da85c106be 0xe3201dc03b0d7a 0x131c048409d8be2 0xe420cec10d020b)) (q (w 0x5ac08e41f385d2 0x6dc01d427582e2 0x13f42e981a28077 0xcd62c3824485d3) (w 0xf541e8815301f9 0xd06247867c82a7 0xe321a2c0e70b11 0xca401d437b8a96))) (q (q (w 0xe2622384768077 0x116c08e82310901 0x1721f5c17302da 0x120202ec16d00a2) (w 0x109a0b6c413046e 0xec2de43eb87d6 0xa3c165838e8077 0xf8c1d8428f85ca)) (q (w 0x1a2c1c7444f84a2 0x86407581a088c3 0x150c07681a488ff 0x123626a84d105be) (w 0x118416482c7078d 0x4c609883d28593 0x1192230c47307a2 0xbac1c744a583ca)))) (q (q (q (w 0x131e1f6846a898b 0x11a2113c40b044d 0x9401343e387c6 0x9e1f78428804b) (w 0xc62234c42d0631 0x11c2286c38d0bda 0x3641de451387ea 0x3d41e9451987e2)) (q (w 0xe941de451b87a2 0x15261d283ba8a47 0x12522bec3a50a35 0xf2a2c3c07b00fe) (w 0x184c2f945378a6e 0x158423c45918ba2 0xd84183850c8ac3 0x20418d45eb867e))) (q (q (w 0x17c61d284428bdb 0x17ce1b3821b0939 0x1212303c4130909 0x121231dc41106e6) (w 0x5b232cc411070a 0xba4120467788a6 0x17f622385fc8cf3 0x118233ec3ff07ad)) (q (w 0x10e4230468b8816 0xef234dc40b0902 0x10404846a1832e 0xa0407b86428d5b) (w 0x1abe1f686b681ef 0xefa35ac14b0849 0x86c0d143bf874a 0x114c104857e8d6f)))))) (q (q (q (q (q (w 0xdce1b9869c8d73 0xef234ec13501b9 0x79412046bb87e2 0x1b162f181a48d7b) (w 0x108a2bcc2310af1 0x11c40fd840f02d2 0xad419782a08d93 0x1b3600b80dc8d97)) (q (w 0xef4367c3bb0266 0xfb4302846b0872 0x2042f181a28da3 0x472369c5d10ba6) (w 0x11bc2358139038e 0x86c1b3861a8273 0xd1c0f585d88dab 0x17de2fb83188daf))) (q (q (w 0x148a36cc3f30bf5 0x191418c46db87da 0x1b76040831c8c8b 0x86c36fc4eb08f1) (w 0x111c1b384768dc3 0x1b961f7825e8dc7 0xc92373c2eb0721 0xb6414146e980ee)) (q (w 0xb1c216864085b3 0xb5420d46eb8b26 0x97a16ac4230852 0xbe4214441b802e) (w 0x80c30746ed87e6 0x18fe090863e8ddf 0x18622b8c3db0ae1 0x1bc25346198746)))) (q (q (q (w 0x18c010863680df 0x4240ca81430382 0x132c272833b034a 0x129e073817d0ca2) (w 0x129c08481230329 0x39c0be84cb09ca 0x51c08181088247 0x15c407383db00ea)) (q (w 0x8403182de80eb 0x174c1da81a50022 0x5f426184c10aa6 0x39c1ed80cb0746) (w 0x48e00581228207 0x3414682b304a9 0x48c2ad83b50766 0x135428781030216))) (q (q (w 0xe8c07383db0796 0x36065817d00ea 0x1d6228830b086d 0x40e294850904a9) (w 0x1d4298430b8566 0xacc092800d0616 0x156c1da83b3051a 0x74084852b0246)) (q (w 0x39c1ed83cb0216 0xdc085401d8746 0x5cc214407581d2 0x15fc21c83bc8247) (w 0xafc238428d87da 0x174c2e886c48567 0xc2e15e841a857f 0x99c184807b0635))))) (q (q (q (q (w 0x7040e181a0886f 0xe8c13383c68383 0xfd410384708387 0x1146133831a840f) (w 0x34a253c30d0649 0xd541cf40d38242 0xba411f450985f2 0x9ca174c21b02fa)) (q (w 0xdb430442738a2e 0xab41c6451786d6 0xb9430442ad871e 0xb7c25f80ee8a57) (w 0x12fe269853e81df 0x58617681610c11 0x128a25bc4b70b39 0x12ea022c045090e))) (q (q (w 0x1082068c0d105be 0x1aa2251c3f305ea 0x12ee1208245042a 0x184c0d284330791) (w 0x88436f833a8793 0xaca269c0eb0806 0x197c1d842b3857a 0x133c29e83488763)) (q (w 0x65400780d0899f 0x45e08b822281a3 0x88e0be80810345 0x32298c0e70675) (w 0x14c40ca821f0256 0x184c2e9860d02fa 0x130c2a983b30982 0x361ed83a30196)))) (q (q (q (w 0x18a40ca41098212 0x14f6065817d021e 0x1a9a139c49504e5 0x98430b453f89ae) (w 0x1b341dd4617835e 0x17cc18e4629877a 0xeac2f6463786ce 0xc9c19582828cbf)) (q (w 0x49c09583b28d4f 0x7640f084d6824f 0x39c06581088257 0x604296410987b6) (w 0x10c2c4452d82fe 0x1b16021810e8b13 0x88a366c0310509 0x145423e46018c02))) (q (q (w 0x20410d85f30bc6 0xf1431946df86ce 0xd9c2f986370bc6 0xf16040821b0dbe) (w 0x145204ec09d0489 0x17f424ec49d0bc6 0x65228ac21b0102 0x86c1a246338196)) (q (w 0x914315810e868b 0x1bc601582848dbf 0x1b72379c54309a1 0x1b431a46dd86ce) (w 0x1bde0bf81948deb 0x11da0d0c1830341 0xc5a37cc3690802 0xc1e133830706d6))))))) (q (q (q (q (q (q (w 0x43a248c4910ad1 0xe422b4c0c702be 0xa5617382950562 0xb9c128857b0721) (w 0xe424584da8af7 0x64a01ec165007a 0x135237dc4d101ca 0x7ca37ec21d042e)) (q (w 0x40419d41f38686 0xb341c44101847e 0x1212166c36d062e 0xc5e2058377046a) (w 0x3c237fc3e508c9 0x3c6085810f0282 0x432380c21b08f1 0x7c2069c10b01a6))) (q (q (w 0x7fc343410d89ee 0x7a437f41f18d46 0x106411b85de89ef 0x3ee07d83d48bbf) (w 0x3c2347c00b0d1d 0x113415040f1897a 0x1a8e2058684897b 0x1a7237bc1df0ded)) (q (w 0x51c20440138026 0xe9420583d28d3b 0x1c0e21c83ba8dff 0x1692382c21909a9) (w 0x1aea05fc0b7017e 0x5b434446bb81aa 0x181e11b86068e0f 0x472384c3a30765)))) (q (q (q (w 0x10bc0ca470b846e 0x7640f084d4885f 0x10be21784668e1b 0x47201ac0350121) (w 0x109a117c233045e 0x5340fc470f8826 0xbd4251846d0852 0xe14153414d87e6)) (q (w 0x33c0ca44a386fa 0x51c20340cf83c2 0x4a609481948e23 0x472178c2f1073d) (w 0x1c0a389c22f015a 0x47c304470387da 0x19fe06a867e8e2b 0xf4a28bc1830a2d))) (q (q (w 0x116c2bc4717881e 0x14dc2f64579823a 0xbc61ba82f08a6f 0x19ba1bac41908c1) (w 0xd0404847198d86 0x18c40aa81388683 0x1c6e22981398a5e 0x1a2238ec4530cb9)) (q (w 0x1b1c344437586ea 0x1a7e0fd869e8d8f 0x1c7e1f782590781 0x1c5a390c33106b5) (w 0x115c333c11d0cce 0x158433747238872 0x124624883e88ac3 0x2b217cc2f904bd))))) (q (q (q (q (w 0x8cc0d740ad8462 0x9c413686348cdf 0x19f6130867c8e4b 0x47235bc17d0d6d) (w 0x1ca6238872787ea 0x19d2382c2150e09 0x17ea395c4c70872 0x1c5c08e43f987f2)) (q (w 0x8bc0d784410312 0x1ac6358851a8bf7 0xe7a396c6130039 0x1cb216bc2d705a2) (w 0xecc2ad85510996 0x1cb60be83a30196 0x1044397c3850c61 0xb6616c81528e63))) (q (q (w 0x1cce19682ff0851 0x190a39ac225049d 0x1c5a39bc26101be 0xfe4344449b8936) (w 0x8de297823703f2 0x4721fcc43908dd 0x1034213452f8aba 0xa9c17784288d13)) (q (w 0xeec22a827504b2 0xfb42bf86af0872 0x6bc07c852e88ab 0x1abe25580908a5f) (w 0x11ba177c2ef0d11 0x103c08e435186a2 0xfd421c84570a36 0x14be117852e8d13)))) (q (q (q (w 0x10e422b86ab0e51 0x8c408e472988de 0x17ec04482828e73 0x2e407c82f107ae) (w 0xf6c384408983f6 0x1c2609684288bf7 0xeec31483bd0536 0x18a438483bc8537)) (q (w 0x18a409683bc8e13 0x19f606f867c8e77 0xa2c39ec3130659 0x8c6118870a8e7f) (w 0x7ec105840f0111 0xef4159841a8113 0xfb42bf84390776 0x2c611780b08567))) (q (q (w 0x111621c84450d61 0x242358c2df0e19 0x3e4337470b806e 0x2b6056811c8cdf) (w 0xc423a0c0c50329 0x754033c067066e 0x129a19bc189092e 0xf6c30c437986f2)) (q (w 0x15e60fb8578894f 0x1cb20f8c22d03e1 0x32c00e461987b6 0x70e1ec81c2803b) (w 0x1c9a1bdc35f06f5 0x7ec237847108ae 0x11be12f83c088af 0x1c9e30984890039)))))) (q (q (q (q (q (w 0x1c4a21ec43d035d 0xf2a336c22f0cda 0x187425446c38d86 0x14dc21984f08c3b) (w 0xfc1a045378102 0x52c19884848683 0xfb40a6842306b6 0x7e420986b9098e)) (q (w 0x11820a5c4530afe 0xe7a0a6c3a5082e 0x1b4c27e43318172 0x104c21044618486) (w 0x52c2bf82fd03f2 0x148a0a5c3ed08a6 0x11f217ec3a50d9e 0x11041ff81af0426))) (q (q (w 0x98403b83d507ae 0x17442f386410632 0x13d408e41af86ce 0xfd429741f983f2) (w 0x224394446d88da 0x2262df85a106ae 0x16fa24fc593093d 0xfb414d44f58656)) (q (w 0xbf43024523874a 0x6cc2da42fd87da 0x126a35cc5b10a5f 0xbfc213449b87f2) (w 0x1c4e20784268d9f 0xa9a139c2cb04e5 0xf5a165c34d06a6 0x55c30b434d8506)))) (q (q (q (w 0x11dc10983ff07ae 0xd9c0d7842d0456 0x16820abc5e70ba2 0xc0438941af86ae) (w 0x79a115c45702ea 0x19f42fb41db83b6 0x17442f386dd057e 0x115a0f3c3670102)) (q (w 0x9a42e7435381f2 0x122c07843578072 0x17de03f870a81e3 0x1b521abc07f06ad) (w 0xd9c32346178102 0xc4c27a80888c8f 0x6b40fd846c8113 0x55c22280f90352))) (q (q (w 0x188207cc3670bce 0x115c394840f03ae 0xe3c1c682e3067a 0xd9c07c84fd0a8a) (w 0x16c42d086b90112 0x13ac30d408980e2 0xd9c10d86b70be6 0x167c25886ac81f3)) (q (w 0x6f435b822b09de 0x126a0abc19b0b6a 0x115c0ab82030182 0x16fc27a81af0b76) (w 0xd4415340c18b42 0x1ccc177868902af 0x169c301859f02ee 0x12a40dd86ef0406))))) (q (q (q (q (w 0x3e40f3832d0b6a 0xc4c2d080c1070e 0x226044808100e2 0x91412082170d51) (w 0x22604485ac8183 0x55a07cc4170e5d 0x177c07c81fb0db2 0x2242e385a108a6)) (q (w 0x3e62d6808980e2 0x55e11080e10675 0x160a02dc04f00b5 0x84431940838106) (w 0x17d431942118196 0xbbe0be86328457 0x180a0c0c1810c29 0x132c34743518102))) (q (q (w 0x32c30c85fb0ab6 0x190220bc0e707b6 0xf340a84445886a 0x9e414943cd83a2) (w 0x69421886c284f3 0x11b629b843509e2 0x181a24dc0e703a1 0x94c1da4385870a)) (q (w 0xed61ef80cd819a 0x11b2275c22d0cb1 0x13c6073846d8102 0x14de073826708d9) (w 0x181436884390d41 0x197a2c1c3ed098e 0xf5c2e985d104c2 0x13e404880df0952)))) (q (q (q (w 0x81c0fc45df8102 0xa9c1b7813883f3 0xdcc165846b07e6 0xf7429b413988a6) (w 0xdbe0888642840f 0xdce32c83850e71 0x90a1c2c1db0975 0xe1410c845382b6)) (q (w 0x114e10e8452870b 0x13ea235c4bf0695 0xe3a0c0c6330302 0x12ee2f385d10dd6) (w 0xb1c2cb85350c81 0x1c4423b42c78b26 0x15d4071840888ef 0xc5424a83c70796))) (q (q (w 0x6c0c943158612 0x1cc0368494878f 0x102603982de8797 0xaee15d82b70775) (w 0x1ada25fc2670ce5 0x1bc0ed45378102 0x1fc138831c80df 0x136626c816483b7)) (q (w 0x1fc01b82710b9d 0xf142f98468806f 0x139a1e2c3670102 0x57c35486fd02fe) (w 0x11a6206868482ff 0x6922c9c0e10df5 0x1b403985930a86 0x3ac2b045f582fa))))))))) (q (q (q (q (q (q (q (q (w 0xc407e45618442 0x8e2303c3d307a2 0x804289415582aa 0x167c02085ba8403) (w 0x5440a0810e8473 0x18a2289c0cb0086 0xa1a09ac3bd026a 0x2c04842878646)) (q (w 0x3b4138846c8c33 0x57c0f486de84e3 0x24402b838e8c37 0x20436984a90a8a) (w 0x18641e380908c43 0x194419c8581034e 0xd9415081f30a9e 0x57426884d70c42))) (q (q (w 0x90412181e903ba 0x18d21e3c0810bd6 0x186404881f30036 0x152c2c081a706ca) (w 0x14142e986d3091e 0x17ac1e384fd0a02 0xc437f41f38102 0x7b43a043c78d46)) (q (w 0x5760ae82ec8c43 0x15a431980cd0a59 0xe8c26084dd0aa2 0x1cc18a42ed87b2) (w 0x164418e8451059e 0x3a417685d10c26 0x6d42d38043079a 0xf641d1847303ca)))) (q (q (q (w 0x170409c85c504ce 0x6c42d641398a5e 0xf3209cc139062b 0x16b40da85a70086) (w 0x197421e81b101be 0x170409c8077046a 0x4e418b85c28273 0xe1c39f41398e7e)) (q (w 0x11460388314862f 0xe7c1ff835f0711 0x8342cf83010842 0x193c1f0833d0172) (w 0x175c2f385030422 0x1304244860d0aa6 0x8422c8c1e50986 0x163c2c584e50aaa))) (q (q (w 0xc0421483e1094a 0x43c0ac81630b3e 0x79422380cb0b22 0x6c42d680f90b8a) (w 0x6cc2da84510b42 0x16fc02181390b8e 0x8462e083df062e 0x125420083070541)) (q (w 0x33421b81c304a2 0x154c2e88613094e 0xe8c1ef84c30982 0x100621b86b084a3) (w 0x14b427285d10c66 0x17ec129855b0aa2 0x99c1d183df0762 0xf3407180e90196))))) (q (q (q (q (w 0x33420042538086 0x184c2a9853905da 0xffc0e1855f0aca 0xc0412983e1084a) (w 0x43c0ac81630b3e 0x3a407182510ad2 0xf7c02180cb079a 0x6cc2da83150746)) (q (w 0x171c2e082110b86 0x33618b85bf0272 0x334071c1b50b4d 0x3a601d85a8819b) (w 0xc92087c2b5099d 0x121421d8411050a 0xb4414241398906 0x137439384e28387))) (q (q (w 0xb5c141421182fa 0x94e045866c84a3 0xb460be81e50cf1 0x122a16bc42d0635) (w 0x11c02d42ed80da 0x18342eb842e808f 0xe8c1ed82c880b7 0xb9c1a18390862f)) (q (w 0xf3613e84688763 0x464096813705a9 0x18f426f80908803 0x79427344258102) (w 0xbac182820c885f 0xd94172810685d7 0x3b430e8090860b 0x10c23a44378072)))) (q (q (q (w 0xe400f809088a3 0x10c0828150803f 0x4160ef85928073 0x136c03f803502c9) (w 0x50c26a849305be 0x45a01ac2450482 0x72405441438286 0xaac12b40a38146)) (q (w 0xe9409886848153 0x7261b386be8263 0x146a23ac2fb00b9 0x7d412744858bfe) (w 0x124e03381d28917 0x7c2267c1830b25 0x103c25941f18706 0x17320ffc1f503fe))) (q (q (w 0x204286449d893a 0xd9c040849c89bf 0xf4c01882508a1b 0x14b619583a50d0a) (w 0xf441e980310cc9 0x9e17a80268063 0xf1e35183c70505 0xdfe208837f0c61)) (q (w 0x94a1e8c47708f5 0xe9433f4253816a 0x54160825e8823 0xb0603982ec802b) (w 0x11a176c3670975 0x9ec07d404785ee 0xbde187862c84f7 0xc3e2da81eb0b41)))))) (q (q (q (q (q (w 0x192a07dc28101f5 0x18ac3624281861a 0x152418586da88ef 0xcfc295430b87da) (w 0xe36156838d071e 0x7a411f812508c9 0x17340a38388847f 0x25604a80ae828f)) (q (w 0x12fa017c02f050d 0x5f400e40af87ba 0xa1e1318304803b 0xd02182c3dd08a1) (w 0x1f421b434182c6 0x6063068180886f 0xcc20aec15d02c1 0xf420b0c34f06e2))) (q (q (w 0x12f42ba82a106d6 0x112419784668663 0xa9c13f846886e3 0x11a13fc3a50cae) (w 0x2c1084047809a 0x39c006863d0216 0x12dc380400b8196 0x2a414842118436)) (q (w 0x5341e340a98526 0x67601f819c8523 0x158c24480730039 0xa4e0d2801d89da) (w 0x40632885070201 0x120a1e3c40b0909 0xff21bec45906fa 0x51a09dc13b0586)))) (q (q (q (w 0x111c380414786ce 0xf461b385148587 0x60e0ee81830cf1 0x7762e985d10cbd) (w 0xa9a1fec59d0e01 0xb340354451869e 0x17442f3845309ee 0x151c2a285070bae)) (q (w 0xe3a035c4470a9e 0x13da163c367058e 0x7a60f4815f066a 0x51e2298611028d) (w 0x13f4282854b05d9 0x19c0328442859b 0xb94131862e80cb 0x48e1f8812280cf))) (q (q (w 0x4f2025c04b0531 0xabc231413d802a 0x1bc2131c3430716 0x111c0f7429985b6) (w 0x7f60fe85ac83df 0x1462008c0110205 0x178c33c4103874a 0x18f2157c5f306ce)) (q (w 0x133a080c4e50202 0x6dc2d642ed830a 0xfe01f8166866b 0xafc0f380e70b85) (w 0x12420b3c3670102 0x119413186210c66 0x59c2c284dd0a8a 0x4fc223849d043e))))) (q (q (q (q (w 0x168410181f50b8a 0x2040be81d700e2 0x167a15fc5bd06ce 0x84c25480bb0c06) (w 0xd9c040849d02ce 0x59e07382928177 0x22422a85c30b82 0x64415f80bb0b8a)) (q (w 0x2ee2de808102fa 0x167c0d285d506a1 0x93c2e1817701ce 0x169c1168081078e) (w 0x1c3a0bbc17d0376 0x16842cf81f505fe 0x13bc25880710c06 0xf1c2e180e7034a))) (q (q (w 0x171c0bb824d048e 0x16c40be80810176 0x6cc0dd85bd0b4e 0x70401f40bb866a) (w 0x2c085812502ae 0x105c084800d003a 0x2e07380cb07b6 0x2ea006c01d0a61)) (q (w 0xfc416a401d8652 0xfe12482250452 0x7fa00ec01d0b75 0x107c39d40bb849a) (w 0x42e20581308213 0x13d2092c5430771 0x168200ec5bb003a 0xcd400e8071016e)))) (q (q (q (w 0x4c60be8166803b 0x16b20b3c6510755 0x7d42bb41778932 0x5ae05b816b04ea) (w 0xbf20ffc3470b41 0xc2c26342258616 0x160a114c4110e46 0xc421342478616)) (q (w 0x93600b82f88493 0x1bd213ac39d0491 0x11140ca429380e6 0x16742cb84e50a6a) (w 0xadc21442bf8dc6 0x1cec16ac01704be 0x148c12342f98776 0x114c38680c085fb))) (q (q (w 0xef414d82d48183 0x146c0d881b50212 0xbdc15342d5874a 0xa9c311832c85ef) (w 0x47417b800904b6 0xe1c16a83f107de 0xe9428d840d0d56 0x9ec07d832c85ab)) (q (w 0x9ee1d2838705aa 0x16142f386e30b79 0x4742238623094a 0xf841f885c7054e) (w 0xffc13d85490cae 0x146c20686ab0d16 0x9ee0d885ad074a 0x7bc02c80b50b45))))))) (q (q (q (q (q (q (w 0x3ec012802b057e 0x30c2e382b70606 0xa6c21481350d26 0xfc413083bb077a) (w 0x6240d4811d0c86 0xe1c13d817b0316 0x1034355868b07fe 0x146c0da810903ca)) (q (w 0x17140d885ad074a 0xae03680d0804b 0x6c401281b505f9 0x6d411240258b62) (w 0x9429740598362 0x97415340258b62 0x6c4291805881f7 0xa9c16d846880b3))) (q (q (w 0xcda04ac34f012a 0x83c1ae813588ba 0xe941cd8393012a 0x2e405140958362) (w 0xc9c11780950932 0xfc4009811d0b7e 0x16b42a483bf0cae 0xe9435581b30362)) (q (w 0x934384409580b2 0x1074296417b877a 0x62e1938399073a 0xf5415381ab0269) (w 0x14b4128820f05ba 0x6c41d280a3073e 0x2e410740a38006 0xf4c0d680b2826b)))) (q (q (q (w 0x3ec234840d05b6 0xe94249845d039e 0xa9435386428353 0x17c40ea83110356) (w 0x28c1cb81350352 0x140c4801500b2 0x62c1f7825f0006 0x5ec1f8811d0926)) (q (w 0xc9c19586ab0362 0xccc2f840a3874a 0x2820c5c45d026b 0xc441ae84970396) (w 0x124c051839b0316 0x47412f8189000a 0x540bd83f107de 0x1aac0d8832b064e))) (q (q (w 0x6cc2df8059074a 0x6d401285b1012a 0x3342dd40258b62 0x25622385e080b3) (w 0x16f2050c03b0b59 0x3e42de405980b2 0xcac01280588147 0x16c42df83270b7e)) (q (w 0x1ae03582c6819b 0x14ca07cc1b90b59 0x16c2089c3d70226 0xa5432d417b836a) (w 0x3042298189871a 0x19ba0c5c0430c36 0x103c22083d70646 0x6a61a984570d56))))) (q (q (q (q (w 0x544192837b0991 0xf5c21f80df035a 0xd64206827d0a36 0x1c42d081a9067a) (w 0x17142e085a70086 0x6c42d6817b019a 0x6a62dd80250b62 0xcb20d5c235078d)) (q (w 0x6a606683870352 0x6a419480a30b89 0x45a0d4c5b10362 0x1bdc28986bd0316) (w 0x122428f85050a9e 0x12bc25883390c1a 0xf7c021861b0956 0x54400f80f0822f))) (q (q (w 0x50a078c04307be 0x1bdc35e82450316 0x1834290854b0a06 0x3c426184c90912) (w 0x186c0368073022e 0x16ec06583df0086 0x16d40f285c10b4e 0x941e185bd0652)) (q (w 0x6a40d9817b019a 0x3c62d881b10b5a 0x50e2d881ab0199 0x62e2a38595093d) (w 0x1824039826f05bd 0x62c30686f709aa 0x7a40a385db067e 0x111c0f2806d0bb2)))) (q (q (q (w 0x6ae2d680cb06ce 0x18cc29f843500d5 0x176c0c5860d0dee 0x32c0d582bf03d2) (w 0x7942ec833f028e 0x17041b385ad088e 0x3c401283c30b6a 0x16c40d881b30352)) (q (w 0x10240604025819a 0x3360bd85a680d7 0x960a185c7004a 0x3c635e86110b99) (w 0x3ce1fc80f30e2d 0x65412281210069 0x174c30684b109fa 0x1cc03684e909de))) (q (q (w 0x1b2c233403583ca 0x174416b84d7094a 0x12a409083650bae 0x109409785cf0956) (w 0x3bc00d80230122 0x86410a8035034a 0x5f404081e50c02 0x16d42e2807300da)) (q (w 0x2241e1802501fe 0x8540c1401b8322 0x6ec00d80f88047 0x24c22584cc8037) (w 0x3be03280b2806b 0x4261d281090061 0x66c12483990a59 0x69a097c3a5004a)))))) (q (q (q (q (q (w 0xfa20a1c1a305da 0x15ac08a815b0456 0xad416784f30a4e 0x11942fe8479065e) (w 0x4042c7859d0c9e 0x4060f2817d088e 0xc430381190965 0x4160f68104822b)) (q (w 0x3d438b4147832a 0x80c359845707f2 0x171c10d810081eb 0x40601283c30d16) (w 0x84c10d83c70b8d 0x7ac108415b804a 0x60e0f3864682f7 0x111c2d1817b0b6d))) (q (q (w 0x3a607485c882f7 0x36e06d80fb077d 0x14d40d387370bd9 0x1c042ce85970ca2) (w 0x3ee01280810436 0x1c0407d81670b39 0xd5422840fb8436 0x3ea052c0b9014a)) (q (w 0x5ec2da80250102 0x103c08e8493014a 0x40c01283ff081a 0xcb434585c7088e) (w 0x4ba052c5ad074a 0xe94012819b04ea 0xef437283be81f7 0xb640528003032e)))) (q (q (q (w 0x6e412385c501f6 0xe942d680250336 0x16fa052c4f5065a 0x29605280fb864e) (w 0x171a097c6e909f1 0x94109821b0d36 0x16f404086ae82cf 0xcac2dd8043004a)) (q (w 0xffc1fe417b8b7e 0x1a2c08a86510b8e 0x10cc21583a10346 0x4560b380250336) (w 0x19442e3859d0585 0x10840a183ff0816 0x59c01283e107ca 0x31c1fd81428317))) (q (q (w 0x4541da818b0766 0x17041ef80ff08be 0xd042cf83010086 0x31e012808102ce) (w 0x103420782cb03f1 0x59c06385c50bbe 0x10c01285bd0b5a 0x154c2df832b0b76)) (q (w 0x6e42d340c782f6 0x29407d85b5018e 0x2962d681b70b5a 0x1772063c28b0d06) (w 0xa9c13f81f703a6 0x4740c38623079a 0x15f420785ad0206 0xa2c0528387065a))))) (q (q (q (q (w 0x10ec2ae4115874a 0x4740c381f7022a 0x15f420785ad0206 0x74c0344115814a) (w 0x54c18f83230012 0x61c31180db022a 0xe94012819b023a 0xcb41e685ad0206)) (q (w 0x15f4207828b070e 0xec2d34069814a 0x2942d6806901b7 0x3a2034c0f9018e) (w 0xe1c2d6873f0706 0x1b04239810b01f2 0x177432b40c7814a 0x40e186832c81d3))) (q (q (w 0x17c408180e9054d 0xa2c0528387074a 0x73c0e385ad030e 0x55406d8069039a) (w 0x940cd85ad081a 0x29419a806901f2 0x15f406d4069818e 0x29407c85ad00d2)) (q (w 0xa2c05283870e7a 0xa2c34080a480d3 0x141c1878240818f 0x86c22387010b3a) (w 0x42c2e340db8b8a 0x1a401280db01d3 0x2942be83ff066a 0xc4c01d828b048e)))) (q (q (q (w 0x16d405285ad018e 0xee07c85a7066a 0x11842cf81590d9d 0x1b04109835f03e6) (w 0xf442e3840b078e 0xca42de8025014a 0x1182034c03b0b76 0x1b04213835f02b2)) (q (w 0x31e05280250816 0xcf413081d70d65 0x171c0c18637055e 0xd042cf82ff018e) (w 0x20403485c502ce 0x169c2dd83290b7a 0x16d407c80a5004a 0x16f201dc03b003a))) (q (q (w 0x2962dd80698652 0x22601d81910112 0x28e01d81910145 0x66c22b80f30379) (w 0x31e01d8191004a 0x2241458229048d 0xe84206803081b7 0x25c05b824f054e)) (q (w 0x43410986ef024e 0x1c40bb81d70382 0x174c17781570676 0x130c260860d0aa6) (w 0xf7c0de81510476 0x6440cd80ff0086 0xb842cf403188be 0x31c19e83590dce)))))))) (q (q (q (q (q (q (q (w 0x189c03881d70b42 0x152c19385bf02fa 0x6ec2da864909de 0x36c2e080310b4e) (w 0xec01280a30112 0xfcc04b82a68063 0x16841ac86c90113 0x940cd81bd00e2)) (q (w 0x37c0cf803b0322 0x3d2063c0a30062 0x67c063817706b2 0x6442df803101be) (w 0xc605183270076 0x31e2e381bf0d81 0x28c19385bf0062 0x1f407280388063))) (q (q (w 0x199c0c682f68073 0x111c37086b68147 0x3ce1a183e281b7 0x1c1407ac01d0b69) (w 0x3cc12a83b707ca 0xb7c24381050a16 0x163c1118083034a 0x138c27285d30aae)) (q (w 0x16fc065817d09ba 0xc24039842d0656 0x171405280810862 0xec012828b0062) (w 0x6540f280f48107 0xc42e2817d0106 0x94145803b0196 0xd9c36085c68107)))) (q (q (q (w 0xec0be864506be 0x294040832b0b7e 0x40e04180250516 0x174418d82730631) (w 0x39408282ef09ba 0x20c081807300da 0x941e180a50102 0xec14580310b8a)) (q (w 0x16fc00d85a68107 0x20c00dc32b00d2 0x2d420c80ac8107 0xc7436e835f0b8e) (w 0x168401280690102 0x170419585bf0afa 0x51c0d240ad8106 0x3960be865109ca))) (q (q (w 0x1064118845b01dd 0x2b41af85c700aa 0x54c130831d0dba 0x3740028003011a) (w 0x3fc19481910336 0xe9419585bf0afa 0x39429d80830b82 0x20403680730186)) (q (w 0xc42e2801b00d2 0x29a002c0250076 0x1c032818f026a 0xa5c153815308b2) (w 0x171c2a4814d04b2 0x1b8c08d81370266 0x4c072859d000a 0xca40c8819b0186))))) (q (q (q (q (w 0x6c07f80310b8a 0x168401280690102 0x16fc2be83ff074a 0x1b404185c10656) (w 0x3a2002c03b00e6 0x694328859d0dc6 0xefc14b864301be 0x17042be83ff000a)) (q (w 0x5f403480810b7e 0x171419580250076 0xec03880830062 0x4e00e85b2800b) (w 0x171200dc0710075 0x2542e340558062 0xef41f0868b02ce 0xe9401d81e501ae))) (q (q (w 0x1aec1f780a280cb 0x3dc00483a5079a 0xc841ba85c68013 0x44427386430436) (w 0x241de80c301aa 0x794012817d00ca 0xe9402a803b0b6a 0x2408085a68013)) (q (w 0x16d402a803b074a 0x19622380c68013 0x12542a1801f034d 0xcfc14782a10a52) (w 0x17840798467075e 0x142dd807300ca 0x5f40f2806d085e 0x175c27e85d3004a)))) (q (q (q (w 0x1404247851d09fe 0xec35e85050a96 0xeb403285e0803f 0x940be842f003e) (w 0x17040ad803b03ca 0x2602a85b50012 0x7142f3854d0125 0x1bdc10f84dd09c2)) (q (w 0x7e223817d03be 0x1a6423c863f0a7d 0x155c2c7821302ae 0x139412785d30bce) (w 0xbbc0ac84dd09c6 0x55a032c4470a7a 0x4142688151079e 0x12d400f806503da))) (q (q (w 0x64a00fc3df0196 0x1b4039801f0072 0x2ec2e085a70086 0x6ec2d080b7003a) (w 0xc401283c30b8e 0x1a6a00fc03b00aa 0xef200fc01f045a 0x1401d819105f2)) (q (w 0x7d439a4039874a 0xe4084840f07e2 0x644012819b016e 0x168407f857d0076) (w 0x6ec2d3401f803e 0x6c004801f0073 0x1342004c5bd01f6 0x174c0d280e10bea)))))) (q (q (q (q (q (w 0xd3200dc17d0102 0xcc406f83ff058a 0x9a42cd86690dc6 0x14940c985390032) (w 0xc4c1e184d709a2 0x1434110821f0102 0xd9c223858504c6 0x1cc03681e70a8a)) (q (w 0x7b409484648033 0x79c2c284dd0032 0x16cc00cc17d088e 0x6400e401f87a2) (w 0x14012803b003e 0xefa00cc0550012 0x4ec027828306de 0x18402f840d002a))) (q (q (w 0x5d418084270852 0x1401885a70472 0x10c01980090626 0xec0c881770172) (w 0x2401280810122 0x5f4310801a802b 0x7e01c85b48037 0x88c29b821f0036)) (q (w 0x12ac254860d0ba6 0x171c012803b002a 0x193a00ac00900aa 0x175c29384a5056a) (w 0x13a41b5836d028a 0xba429b851501b6 0x111c04085b903ca 0x16ac02183fa8037)))) (q (q (q (w 0x5400d80810376 0x9401d800900aa 0xce2e380190786 0xe9408487170915) (w 0x4140ac853c809f 0xf7c039824f00da 0x37c02785cb0176 0xcc11181a50426)) (q (w 0x10c03885a5017e 0x5400d81bb0b56 0x5f40c8819b0786 0x9404080310076) (w 0x2402a85c70032 0x128a00ac0050b76 0xc74130840b0226 0x84c11184ef0a72))) (q (q (w 0x19ac1af803b0d36 0x94040868b0872 0xa200cc0150012 0xe5416983030276) (w 0x92c21385330846 0x640de80fd044e 0xc741308695029e 0xd7c11184ef0a72)) (q (w 0x10e434d866b0426 0x66c148868b0816 0x14018803b0322 0x5401280810626) (w 0xcac2dd40058012 0x5622386628013 0x192200cc21b05a1 0x194419d401b8e32))))) (q (q (q (q (w 0x104c35a8480804b 0xc61c186c68053 0xce224833f0bb1 0x7ea01dc23506f9) (w 0xa9c307804d00ba 0x2f418082f102c2 0x16b2026c09b035e 0x6440c7404f840a)) (q (w 0x1760cc85ac80ab 0x6f202fc0d90b59 0x64406e40618322 0x1a60cb85ac80cb) (w 0x16b2041c2090b59 0x8dc2d6408d8af2 0x2560a585ac8127 0x170a051c5190b59))) (q (q (w 0x55c37940a7800a 0x15fa056c17d034a 0xadc1e040bb8e06 0x2b205ec3ef0852) (w 0x324062833b043e 0x174c2448305015b 0x1b5a05fc4dd09c6 0x2e428440c3885a)) (q (w 0xd0c19f86a48173 0x111c23384650df2 0x64c1568528818f 0x198405440c980e6) (w 0x143c16f826b00ea 0x11da054c04307ba 0x1b405480c102fe 0x31a054c3dd00e6)))) (q (q (q (w 0x13f427f85e70bae 0x129415a83e8818f 0x62206bc1e508ce 0x162c2c6851d0a96) (w 0x1a4426b856d01ae 0x31406384530182 0x79422380430152 0x79413b40a987ba)) (q (w 0x35e2fb83ca818f 0x18f202ec05f00b9 0x1a7c01840d98242 0x15c12240db8cee) (w 0x376145801c80af 0x29a06fc2070b75 0x169c2dd80e1840e 0xc9c0dd80dd0b7a))) (q (q (w 0x1684037824081bb 0x12a4356859f009a 0x13604081dd09fa 0x84c10d871d0b8d) (w 0x11b413880eb009a 0x170c1ec85bd04ce 0x3742da85c1000a 0x1e403e8486809b)) (q (w 0x1f60ff85c480df 0x141c265807500d5 0x1a603482b280eb 0xd6a06ec0f90b4d) (w 0x135a072c2a3054a 0x904122821702be 0x11a074c4530256 0x100c2b04047816a))))))) (q (q (q (q (q (q (w 0x19e1b2806681df 0x169a079c16f0b4d 0x3542d340f782d2 0x19607f806481ab) (w 0x18207cc0ff02f1 0x3dc08e406181fe 0x86c00640fd81e6 0x1c140d040ff8016)) (q (w 0x76a080c15f0d52 0xa141bc410386ce 0x19d4376841a820b 0x72c21c80fd0776) (w 0x3f61f68605098e 0x192084c1b30b61 0x3cc2144017802e 0xdf4153410b87e2))) (q (q (w 0x11ba088c63b021b 0x13c02e411387e2 0x23c25c80d2809f 0x69202ec68f00de) (w 0x1882031c18500c6 0x10401e406f82fa 0x1b340168324807b 0x2cc0038098805b)) (q (w 0xbe14c802f050a 0xe0404f8475054d 0x8cc02882530156 0x2d404581fb0416) (w 0xe040584041812e 0x22c17980530096 0x3a4150404b816a 0x1792028c36305ce)))) (q (q (q (w 0x92029c37f0112 0x11f4305859d0282 0x9610d8369080a 0x159c2ce86970591) (w 0xaec15340898a9e 0x33c01e8294811f 0x152c121847f0b02 0x141c32884e50a42)) (q (w 0x5f4346855b0ab2 0xe3c0958652807b 0xda417280250a82 0x9610d846b0696) (w 0x13140f081d909b1 0x141c2a582410486 0xd8c2a6859d0b36 0x17a41ec803c8133))) (q (q (w 0x25c15384150846 0x9415482b1056a 0x29c2e3821b0132 0x4fc07b85b100a6) (w 0xc4c22b80e3014a 0x9604d845f067a 0x126201ec3830e35 0x1cc0924025804a)) (q (w 0x14e10d801901e2 0x8e413c80730a85 0x9941fb842905f6 0x182426882a705ca) (w 0x86410a865906fa 0x25e08f85bb0426 0x150c24684b50069 0x1e400780eb0ba6))))) (q (q (q (q (w 0xb4421780c709fa 0x3e0f2817d0d7a 0x10a41ec82bb0b81 0xa9c21c83f7012e) (w 0x84c32c837d0906 0xc408f80f3001e 0xd0c07185b1037e 0xd1c2e385bb067e)) (q (w 0x14c0664035814e 0xd619480350686 0xfc406a813d0781 0xd42e2407981e6) (w 0xb421e4025804a 0x196424181390876 0xb600282350116 0x8ec2e381bf00c2))) (q (q (w 0x1d42b38020806b 0x1cc0a4806d010a 0x2a406583a3022e 0x16ec1ee803500a6) (w 0x941a18313014e 0x141c03540218652 0x19d400b83ba806b 0xfb400bc4c70872)) (q (w 0x21601e85c680a7 0x1042cf408b8b8a 0xf841b18471098a 0x2242bd85fb08d6) (w 0x1d42d8854f0ab6 0x26c19e806d01fe 0x32c2dd83dd0b8a 0xcf4194808b0746)))) (q (q (q (w 0x17042f480168113 0x171422b81190112 0x29c0128021067a 0xe0c01640178932) (w 0x3ea012c0610043 0x342d84017802e 0x422006c0a70b82 0x29c005c5c10016)) (q (w 0x16d4100803900a6 0x2fa016c33d002e 0x1be4352408981ce 0x19442eb859d08ca) (w 0x75c31e80ad09d2 0x224037816b049e 0x16c407380b7007e 0x11cc00283a90366))) (q (q (w 0xcfc0058447003a 0x29c2df807d0686 0xe42da833d0b8a 0x2e00b802d0b6a) (w 0x1f2016c33d0109 0xb42da85c703e2 0xc9c2df800b002e 0x77c0f684d08017)) (q (w 0x18e417383b8802f 0x10dc0c980170bb2 0x5e223817d09a6 0xee42a582e70721) (w 0x90432a85430a0a 0x142016c21b0cf2 0x17642c782e50a0e 0x794223864f0c72)))))) (q (q (q (w 0x170407f85c68073 0x14610182b2807f 0x171c02880170b89 0x29c039849900da) (w 0xfc0534017803a 0x7c0058109002e 0x104159401781f6 0x5e00b85b4807f)) (q (w 0x10e422c808f0851 0x13ac2f7817107e2 0xbc19240518062 0x8b408d843b08b2) (w 0xc41c184eb0bde 0xbe03b800503e2 0xbe01781310b81 0x29c01780210b61))) (q (q (w 0x9400b801f00a2 0x171a00bc01f002e 0x860be8073005a 0x75c15981e50b89) (w 0x16fc2dd80cd0042 0xfc2cf402d864e 0xacc0eb82eb0932 0xbe016823b00c2)) (q (w 0x171c01cc0390b89 0x16fc2dd802d005e 0x3ac00d402d864e 0x1b416f870d0806) (w 0x10dc2e083d900e6 0x16c42e1802102fa 0xb42dd80e3000a 0xdc0fb0b8e))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,234202574994063364),(2,231),(4,1843272),(5,14429167669),(6,1026920774759784489),(7,2535556243307780888642191326806044),(8,405366852517691461),(9,13422362688),(10,4686036004053637832752),(11,118210922283061),(12,4686035980413466746902),(13,76774722546251155072524328),(14,1581128),(15,524328),(17,562985691509088278),(18,9408807861475804094505),(19,125907840344240),(20,1148555359772344495),(21,762601289559132622183368818694),(22,76775239122698588790464565),(24,17114521772),(25,563003286044237884),(26,130870905739041445976883206),(27,463922444504473607),(28,623960166773687144627363553321),(29,17114554551),(30,140204712886487),(32,9335020879133048807569),(34,21762140573662811898560516),(35,923348435066822791),(37,968387731620339857),(38,9335079445721493610551),(39,1031422182813835316),(41,9335083946569523175465),(42,837769598262722613),(43,11806281034482084618249),(44,125358688501943),(45,15385147558008749203492),(46,732891939017851644410293698583),(47,125905692565556),(48,105565330513961),(49,170427993604115),(50,774709854475821097),(51,3837359664329499680776),(52,1139536613229240372),(53,96718751334928171791433734),(58,8782597826587023412181642483367954),(60,1031434278448504872),(65,139100905775156),(70,1148513574035103796),(73,1148557008570138676),(74,1148557008569966644),(78,3579091739246523285552),(80,1026874047126208553),(81,125909249400884),(82,704584),(83,102),(87,12101528030948740333609),(92,123709957972125),(93,139103590449340),(94,125907840139428),(96,14906410433261427138601),(97,4612122919273859915805),(100,871539107576426620994839527430),(104,6247229764068414440926157362839558),(107,1842126185061326889),(108,11363464595622852960301),(109,140204712845469),(110,426024),(111,900776556161851433),(112,47833655205929),(113,1499176),(114,123160135065756),(119,38387896246749454301323311),(120,4686035996357056512053),(121,11879686184),(122,589888),(124,7084346957107567919145),(125,1761376),(126,9335083949321524674600),(128,122112945055167462204842022),(129,12618144960201368461319),(130,631418941350814072843887886470),(131,3579091736498750930966),(133,125908041441320),(134,140201558638782),(135,4021822604766240948252),(136,140202833707198),(137,8449527630045732176004),(145,125908041441425),(151,549710364954037386146134409224),(174,222853690697250034379781521457),(182,17114808495),(192,8458022326779099100543935393898502),(206,3837138962656239206417),(215,139103322218524),(223,14967038078),(225,1035942826683719814),(228,4686035998008136097852),(232,13208332683068834390054),(238,15237402456538739040278),(244,4612235513111626752041),(254,139101174472756),(255,85770296369245),(259,463918595274367017),(262,1441187618913329169),(273,1396163717401862197),(280,17114325164),(287,114859759342613973703311405),(312,468430991934283783),(316,3837283095438648590344),(320,1139534965237276850),(323,436896997912944662),(326,139103590383780),(329,405366852517535750),(336,224306412503116),(342,193520556818509),(345,139103590482108),(352,26374217734),(358,1445725305884565583),(360,4611978786491718869014),(367,222652312633348),(387,12618144960200965808201),(391,105563586273341),(394,1499188),(395,108211847827263496127111209),(410,1581108),(418,314468205850118613582657953800),(427,51682885574663),(428,139103053660317),(440,1711436584253612092),(441,17114456236),(446,17114554558),(447,140204712845519),(450,14906410399175895490589),(452,1720444885033402462),(472,1585335794821341257),(482,4685936918815998222391),(484,1022632168259496368033604354070),(485,27447959558),(488,4686035998007800373303),(501,140203706155153),(512,139653413183653),(539,463910897484972039),(551,107599010100150317097787465),(588,1278005),(589,108202661339699891323461673),(592,15237582613718174720038),(595,13134545706772720951337),(598,2629913),(600,3514649),(623,3579091739247999860791),(632,3837386685926659776553),(633,222657145061452),(634,1646688),(636,279253416017051656),(637,126034354072493372836585513),(643,3547457),(651,314465485176778209904411656236),(654,3449161),(655,3481929),(667,11437553330685716389941),(668,3514711),(677,3514721),(681,3416421),(689,3481959),(696,13208364209366676987945),(707,224855966539780),(708,31434764827383183998001190),(743,423386198426435592),(745,3383607),(747,3416445),(754,140204713017564),(755,3383679),(756,15905816676),(757,563003285842878486),(764,169881056804944),(765,13134568225872583925796),(766,14093884498192558989367),(769,153934379532305),(778,342313158729416710),(779,115465033918153988346748983),(780,18790662149),(783,4686022485558174400572),(786,11437553318590417354790),(791,31435650401713008532832264),(806,139102046765213),(807,1711437685778513980),(808,3547447),(810,3579091739246523301948),(812,17114456254),(813,1824027674583752780),(820,3468379737511575330854),(824,140204712902839),(826,139103590695076),(827,17114833071),(829,125909249663177),(832,14362935393),(835,140202632265900),(846,1648386740299874367),(852,1819489987478298665),(854,153936527015953),(862,1441220604597878837),(883,1585320401322975249),(892,14093884496543895789647),(894,1819524072808636460),(898,1819489987813892140),(899,140204511576236),(906,6382978816356022435886),(911,125907840344228),(912,1008928926910218396),(914,31133160660864922755940356),(917,139103590645924),(920,17114833103)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2733156,get4 s2733156 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2733156 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (w 0x362d8821b0019 0x104025835908e1 0x1b9c2fd859f07c2 0x32c03a854f0ab6) (w 0xf7424c806d0b82 0xb4002800d0b86 0x16ec00b800b0036 0x3401c85ba801b)) (q (w 0x171c00580170036 0x17e4015400d81f6 0x1e408581d705c6 0xc40be83a9023e) (w 0x16c40be85c3086e 0x6e00280e30b76 0x15400380870209 0x10a415c835b0502))) (q (q (w 0x36c08d80f307ea 0xf4071837f0062 0x1e00283a7070e 0x3c27f85d706e1) (w 0xb7c38286bd0caa 0x1cc0f2807100da 0x3e0be84370b8a 0x16c4007811f0061)) (q (w 0x1c2e180e30b76 0x92003c0050036 0x5c00680070476 0x1e19480fb0016) (w 0x14ea005c2e70525 0x1ec0058307006a 0xd9c1ab85cf0c5e 0x10c1ee806704ce)))) (q (q (q (w 0x8d405c8110801b 0x193c0878464801f 0xa7c2034017888e 0x16c1a48389015e) (w 0xf9c2f3851d04ae 0x13fc28081e9018a 0x30437e801509fa 0x15bc28885410d52)) (q (w 0x1b416083cb05be 0x187c10e821700e6 0x5622381e506ae 0x129a00dc50700ad) (w 0x156c08182ad0c2a 0xf6c03a853b0a9e 0x180a010c06d0196 0x44a012c20d095a))) (q (q (w 0xddc007402b817a 0xa1c0058106801f 0x2e0be8081086e 0x157c06b83170541) (w 0x5a016c4ab0a8e 0x20400c40178bae 0xbe00385bc8033 0x14e42ce86170b7d)) (q (w 0x7c29b84ef0ca2 0x19dc3264035805e 0x171c24c80398e62 0x59201ec0350b8a) (w 0x1ab406881d101d6 0x12a426e8563047a 0x88c0ee84ed09fa 0x10dc13380810e0a))))) (q (q (q (q (w 0x1c54343403f82fa 0x112020c35f06ca 0x41c076853b0036 0x19a418e85cf0016) (w 0xa9c15487250082 0x84c10c865906fa 0x8c2f5807300da 0x170c2df85c705a2)) (q (w 0x20400f803d03ca 0x16c4002802f006a 0x3f403881ae8017 0x6e1458007009a) (w 0x13f426e80d90479 0xddc343402383ba 0xfc08f80230426 0x1b416082df09b6))) (q (q (w 0x2040be843700e6 0x642e3826703ca 0x7c00d85c50b86 0x66017800b000a) (w 0x16c400c80090015 0x1be40ae400981c6 0x14e4283859b048a 0x1c94083831d0a76)) (q (w 0xcc223807300da 0x85c0f281c90686 0x16c2005c36701e2 0x29c0178009040e) (w 0xa2c00386808033 0x6400e80608037 0x7e0d980198012 0xa8416f82cd0181)))) (q (q (q (w 0xd610580528047 0x2bc06082ab09e5 0x12bc258851f0a0a 0xf7402182790122) (w 0xf61b6836b04ce 0x1ac038801709fd 0xdb401e807b00fe 0x5e0f2800d06d6)) (q (w 0x3400b80710029 0xd0c2c38022802b 0xcc039807b00fe 0xd9c0f2800b0392) (w 0x5e00f85b48017 0x1400b800d0b85 0x3d4006c009005e 0x27419e8052803f))) (q (q (w 0x171437e86a9023e 0x142e1800d0016 0x85c017800906ce 0x11340644023803e) (w 0x1414166861f0a96 0x1cc16f80c10046 0x142e1803700da 0xbc0048367003e)) (q (w 0x96c20080648047 0x8c0eb80bb051a 0x2c2e285bb08e6 0x2400285c3001a) (w 0x1702005c02f003e 0x7c2e1800b0042 0x240028367001a 0x6bc01a400b805e)))))) (q (q (q (q (q (w 0x2415980710b42 0xa2c00c800700b2 0x1712006c00b0b7e 0x142e1800d002a) (w 0x36004802f002e 0x2c00ac4f50b75 0x12414e400b801a 0x9640b9828900ca)) (q (w 0xa9c01380470e3e 0x1c11a86590076 0xbfc00c8009000a 0x171c0078498800f) (w 0x6c2df80190016 0x2e00585c6801b 0x42007c3610065 0x60427d803706ca))) (q (q (w 0x272008c3db005a 0x1794214833d02b2 0x168417a83f303c6 0xe439882a706be) (w 0x5c00c803b0ce2 0x6e00685bb0016 0x4b421c802901f1 0x9c38f867b07de)) (q (w 0x5c11d8009000e 0x8d432c82a705ea 0x1702003c0190076 0xa9c15480070022) (w 0x29c11a803b0cb2 0x3c2dd800b0032 0x171403885a103ca 0x2400b800d0036)))) (q (q (q (w 0x1e0068015005e 0x1104051400981ba 0x4041d8865a8017 0x13242e984a10a96) (w 0xd1427c805d0982 0x86c02180e707ba 0x1c027400d800e 0x137a005c0070016)) (q (w 0x174c1e4400f8186 0x8c41b9810c8023 0x56003867b0146 0x2542de83c50b8d) (w 0x29c2da85c50652 0x16c4003828b003a 0xa1410d812e802f 0x97c04980030b8e))) (q (q (w 0x39415e87210b7a 0x39c1038043087e 0x19d439583c10b6a 0x1a40fe808301ba) (w 0x17a42dd85c50566 0x141c383a9014e 0x5e00b85b1000e 0x6614583d10149)) (q (w 0x10e40b6800b0119 0x3a005c007002a 0x10e4091870706be 0x942cf801505fe) (w 0x2c2d081ff061e 0x642e380a50102 0x7414585b50012 0x2e00b85b10516))))) (q (q (q (q (w 0x10a419280030385 0x13e40ac80770056 0x10fc24182130b12 0x17c1f880a30872) (w 0x16f42e381bf0062 0xf7402180e7001a 0x29c2dd8009040e 0xe00380050752)) (q (w 0x16d2002c0070669 0x2c00280170006 0x1c18a40038b62 0x600380008017) (w 0x16fa003c0070141 0x3619380038006 0x16f2001c32b0005 0xc053800f81be))) (q (q (w 0x16ba001c00d0012 0xc2d8400d800a 0x1c00440038016 0x170200ac5bf0006) (w 0xf142d840178006 0x16d400a80a70016 0xc9c002c5bf000a 0x1342d840158b7a)) (q (w 0x145c2fe40198006 0x166411f8625089e 0x141c32885530bae 0x3bc2b3855f0ac6) (w 0x29c1d1849b01ce 0x5c22383df002a 0xcac00240178436 0x171400c85ba8037)))) (q (q (q (w 0x2400b85ba8033 0x54189801b0032 0x22002c5b1000a 0x1400d801301c2) (w 0x2c002800d002a 0x240b1819c800b 0x4434e81a6801b 0x15cc1c284fd0ba6)) (q (w 0xb7c004800501ce 0x186432880630002 0x442b884a90ace 0x167c17f83eb07fe) (w 0x39c278800d04da 0x2942d882710102 0x741ed800b0b6a 0x171c05385c10b76))) (q (q (w 0x60048003000a 0xc0048207000d 0xc4c0034005814e 0x16fc00285b100b2) (w 0x2400180010516 0x16c4193800e800b 0x14000828b014e 0xc9c02c40078012)) (q (w 0x14000828b000e 0x6 0x0 0x0) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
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
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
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
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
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
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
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
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  intro h10 h12 h15 h16 h28 h42 h44 h58 h59 h64 h79 h106 h116 h120 h122 h123 h128 h188
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u74 := (R u10 Z459 10)
  have u76 := (R u12 Z565 12)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3995 u42 42) u106 106)
  have u81 := (R (R Z3996 u42 42) u106 106)
  have u33 := (R (R Z4081 u42 42) u106 106)
  have u97 := (R (R Z4082 u42 42) u106 106)
  have u53 := (R (R Z4118 u42 42) u106 106)
  have u117 := (R (R Z4119 u42 42) u106 106)
  have u124 := (R (R (R Z4121 u42 42) u60 60) u106 106)
  have u108 := (R (R u124 (R (R (R Z3099 u116 116) u122 122) u123 123) 124) u128 128)
  have u92 := (R (R u124 (R (R (R Z3100 u116 116) u122 122) u123 123) 124) u128 128)
  have good : Claims4 f s2733156 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z1541,Z2823,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨(R u12 Z522 12),Z1811,(R (R Z3259 u123 123) u128 128),(R u12 Z522 12)⟩,⟨Z990,(R u120 Z2057 120),Z3616,Z990⟩,⟨(R u57 Z1245 57),(R u79 Z2426 79),Z3866,(R u57 Z1245 57)⟩⟩,⟨⟨(R u1 Z103 1),Z1571,(R (R u120 (R Z2906 u116 116) 120) u128 128),(R u1 Z103 1)⟩,⟨(R Z718 u74 74),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z3341,(R Z718 u74 74)⟩,⟨(R u21 Z1077 21),(R u108 Z2201 108),Z3658,(R u21 Z1077 21)⟩,⟨(R (R Z1363 u28 28) u59 59),Z2488,(R (R Z3950 u42 42) u106 106),(R (R Z1363 u28 28) u59 59)⟩⟩,⟨⟨(R u12 Z159 12),(R (R (R Z1629 u16 16) u28 28) u64 64),(R u121 Z2943 121),(R u12 Z159 12)⟩,⟨Z819,(R u101 Z1938 101),Z3508,Z819⟩,⟨(R u21 Z1130 21),Z2333,Z3749,(R u21 Z1130 21)⟩,⟨(R u21 Z1449 21),(R (R Z2593 u116 116) u122 122),(R (R Z4116 u42 42) u106 106),(R u21 Z1449 21)⟩⟩,⟨⟨Z405,Z1765,Z3178,Z405⟩,⟨Z941,Z2009,Z3566,Z941⟩,⟨Z1196,Z2383,Z3787,Z1196⟩,⟨Z1511,Z2753,Z1511,Z1511⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z1545,(R (R Z2830 u53 53) u56 56),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨(R u79 Z555 79),(R Z1817 u97 97),Z3318,(R u79 Z555 79)⟩,⟨(R Z1011 u28 28),(R u57 Z2080 57),Z3620,(R Z1011 u28 28)⟩,⟨(R u121 Z1274 121),Z2437,Z3875,(R u121 Z1274 121)⟩⟩,⟨⟨(R u65 Z126 65),(R u79 Z1587 79),(R (R u120 (R Z2911 u116 116) 120) u128 128),(R u65 Z126 65)⟩,⟨(R Z723 u74 74),Z1905,Z3432,(R Z723 u74 74)⟩,⟨(R u21 Z1083 21),(R u124 (R u108 Z2257 108) 124),Z3665,(R u21 Z1083 21)⟩,⟨(R u92 Z1369 92),Z2541,Z4024,(R u92 Z1369 92)⟩⟩,⟨⟨Z180,(R u92 Z1637 92),(R u57 Z3111 57),Z180⟩,⟨Z897,(R u37 Z1961 37),Z3514,Z897⟩,⟨(R u85 Z1156 85),(R Z2351 u42 42),Z3760,(R u85 Z1156 85)⟩,⟨(R u85 Z1481 85),(R Z2616 u59 59),Z4124,(R u85 Z1481 85)⟩⟩,⟨⟨(R Z455 u74 74),Z1774,(R Z3183 u58 58),(R Z455 u74 74)⟩,⟨Z946,Z2026,Z3574,Z946⟩,⟨(R u120 Z1215 120),Z2390,Z3810,(R u120 Z1215 120)⟩,⟨Z1515,(R (R Z2776 u53 53) u56 56),Z1515,Z1515⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z44 1) 10),Z1552,(R u120 Z2840 120),(R u10 (R u1 Z44 1) 10)⟩,⟨(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),(R Z1842 u44 44),Z3323,(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44)⟩,⟨(R u92 Z1017 92),(R (R Z2112 u97 97) u106 106),Z3641,(R u92 Z1017 92)⟩,⟨Z1288,(R (R (R Z2461 u16 16) u44 44) u64 64),Z3880,Z1288⟩⟩,⟨⟨(R u65 Z130 65),(R u79 Z1595 79),(R u57 Z2926 57),(R u65 Z130 65)⟩,⟨(R u79 Z775 79),(R u37 Z1910 37),Z3437,(R u79 Z775 79)⟩,⟨(R u85 Z1106 85),(R u101 Z2304 101),Z3689,(R u85 Z1106 85)⟩,⟨(R u124 (R u92 Z1424 92) 124),(R Z2562 u58 58),(R (R Z4054 u42 42) u106 106),(R u124 (R u92 Z1424 92) 124)⟩⟩,⟨⟨(R u79 Z334 79),Z1724,(R u57 Z3124 57),(R u79 Z334 79)⟩,⟨(R Z906 u17 17),(R u101 Z1985 101),Z3521,(R Z906 u17 17)⟩,⟨(R u85 Z1167 85),Z2365,Z3775,(R u85 Z1167 85)⟩,⟨(R u85 Z1490 85),(R (R Z2641 u116 116) u123 123),(R u85 Z1490 85),(R u85 Z1490 85)⟩⟩,⟨⟨(R u12 (R u10 Z471 10) 12),Z1785,(R (R Z3210 u122 122) u128 128),(R u12 (R u10 Z471 10) 12)⟩,⟨(R Z962 u17 17),(R u120 Z2045 120),Z3579,(R Z962 u17 17)⟩,⟨(R u120 Z1223 120),(R u79 Z2412 79),Z3823,(R u120 Z1223 120)⟩,⟨Z1524,(R u120 Z2792 120),Z1524,Z1524⟩⟩⟩,⟨⟨⟨Z88,Z1558,Z2850,Z88⟩,⟨(R Z669 u69 69),(R u108 Z1849 108),Z3331,(R Z669 u69 69)⟩,⟨(R u85 Z1060 85),(R (R Z2193 u44 44) u59 59),Z3652,(R u85 Z1060 85)⟩,⟨(R (R Z1339 u74 74) u122 122),(R u108 Z2472 108),Z3884,(R (R Z1339 u74 74) u122 122)⟩⟩,⟨⟨(R u12 Z150 12),Z1601,(R u121 Z2939 121),(R u12 Z150 12)⟩,⟨(R u79 Z807 79),(R u101 Z1933 101),Z3488,(R u79 Z807 79)⟩,⟨(R u85 Z1111 85),(R u101 Z2322 101),Z3722,(R u85 Z1111 85)⟩,⟨(R u124 (R u92 Z1435 92) 124),(R Z2567 u58 58),Z4070,(R u124 (R u92 Z1435 92) 124)⟩⟩,⟨⟨Z400,Z1750,(R u121 Z3143 121),Z400⟩,⟨Z927,(R u101 Z1996 101),Z3545,Z927⟩,⟨Z1182,Z2375,Z3782,Z1182⟩,⟨Z1501,Z2650,Z1501,Z1501⟩⟩,⟨⟨(R u12 Z515 12),Z1799,(R (R Z3233 u59 59) u64 64),(R u12 Z515 12)⟩,⟨Z980,(R u120 Z2051 120),Z3610,Z980⟩,⟨Z1229,Z2420,Z3835,Z1229⟩,⟨Z1533,Z2797,Z1533,Z1533⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1542,Z2824,(R u65 Z19 65)⟩,⟨Z532,(R Z1813 u97 97),(R (R Z3260 u123 123) u128 128),Z532⟩,⟨Z995,Z2059,Z3617,Z995⟩,⟨(R u57 Z1248 57),(R u79 Z2427 79),Z3868,(R u57 Z1248 57)⟩⟩,⟨⟨(R u1 Z104 1),(R Z1579 u15 15),(R (R u120 (R Z2907 u116 116) 120) u128 128),(R u1 Z104 1)⟩,⟨(R Z719 u74 74),(R u101 Z1889 101),Z3351,(R Z719 u74 74)⟩,⟨(R u21 Z1078 21),(R u108 Z2205 108),Z3660,(R u21 Z1078 21)⟩,⟨(R (R Z1364 u28 28) u59 59),(R u57 Z2490 57),Z3951,(R (R Z1364 u28 28) u59 59)⟩⟩,⟨⟨(R u12 Z161 12),(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R u121 Z2945 121) u122 122) u123 123),(R u12 Z161 12)⟩,⟨Z883,(R u101 Z1941 101),Z3509,Z883⟩,⟨(R u21 Z1131 21),Z2343,Z3756,(R u21 Z1131 21)⟩,⟨(R u21 Z1452 21),Z2594,(R (R Z4117 u42 42) u106 106),(R u21 Z1452 21)⟩⟩,⟨⟨(R u10 (R u1 Z408 1) 10),Z1770,(R (R Z3179 u58 58) u64 64),(R u10 (R u1 Z408 1) 10)⟩,⟨Z943,Z2011,Z3568,Z943⟩,⟨Z1199,Z2385,Z3789,Z1199⟩,⟨Z1512,Z2770,Z1512,Z1512⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z1546,(R u120 Z2837 120),(R u10 (R u1 Z37 1) 10)⟩,⟨(R u79 Z557 79),Z1818,Z3319,(R u79 Z557 79)⟩,⟨(R Z1013 u28 28),(R u57 Z2083 57),Z3632,(R Z1013 u28 28)⟩,⟨(R u121 Z1277 121),(R (R Z2456 u44 44) u64 64),Z3876,(R u121 Z1277 121)⟩⟩,⟨⟨(R u65 Z127 65),Z1588,(R u57 Z2923 57),(R u65 Z127 65)⟩,⟨(R u79 Z771 79),(R u37 Z1906 37),Z3433,(R u79 Z771 79)⟩,⟨(R u21 Z1085 21),(R u124 (R u108 Z2266 108) 124),Z3666,(R u21 Z1085 21)⟩,⟨(R u92 Z1372 92),Z2551,Z4025,(R u92 Z1372 92)⟩⟩,⟨⟨Z287,(R u92 Z1638 92),(R u57 Z3112 57),Z287⟩,⟨Z898,(R u37 Z1969 37),Z3515,Z898⟩,⟨(R u85 Z1157 85),(R Z2354 u42 42),Z3762,(R u85 Z1157 85)⟩,⟨(R u85 Z1482 85),(R Z2618 u59 59),Z4133,(R u85 Z1482 85)⟩⟩,⟨⟨(R u12 (R u10 Z460 10) 12),Z1775,(R (R Z3205 u122 122) u128 128),(R u12 (R u10 Z460 10) 12)⟩,⟨Z954,Z2029,Z3575,Z954⟩,⟨(R u120 Z1217 120),Z2394,Z3816,(R u120 Z1217 120)⟩,⟨Z1516,(R (R Z2777 u53 53) u56 56),Z1516,Z1516⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z1553,(R u120 Z2841 120),(R u65 Z67 65)⟩,⟨(R (R Z640 u5 5) u15 15),(R Z1843 u44 44),Z3325,(R (R Z640 u5 5) u15 15)⟩,⟨(R u92 Z1020 92),Z2170,Z3645,(R u92 Z1020 92)⟩,⟨(R u10 Z1296 10),(R u108 Z2462 108),Z3881,(R u10 Z1296 10)⟩⟩,⟨⟨Z141,(R u79 Z1596 79),(R u57 Z2927 57),Z141⟩,⟨(R u79 Z776 79),(R u37 Z1911 37),Z3439,(R u79 Z776 79)⟩,⟨(R u85 Z1107 85),(R u101 Z2307 101),Z3716,(R u85 Z1107 85)⟩,⟨(R u124 (R u92 Z1427 92) 124),(R Z2563 u58 58),Z4067,(R u124 (R u92 Z1427 92) 124)⟩⟩,⟨⟨(R u79 Z335 79),Z1728,(R u121 Z3132 121),(R u79 Z335 79)⟩,⟨(R Z908 u17 17),(R u101 Z1986 101),Z3522,(R Z908 u17 17)⟩,⟨(R u85 Z1168 85),Z2369,Z3776,(R u85 Z1168 85)⟩,⟨(R u85 Z1493 85),(R (R Z2642 u116 116) u123 123),(R u85 Z1493 85),(R u85 Z1493 85)⟩⟩,⟨⟨(R u12 (R u10 Z473 10) 12),(R Z1788 u33 33),Z3211,(R u12 (R u10 Z473 10) 12)⟩,⟨Z969,(R u120 Z2047 120),Z3589,Z969⟩,⟨(R u120 Z1224 120),Z2416,Z3824,(R u120 Z1224 120)⟩,⟨Z1525,(R u120 Z2793 120),Z1525,Z1525⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z1560,(R Z2858 u117 117),(R u1 Z91 1)⟩,⟨Z671,(R u108 Z1855 108),Z3333,Z671⟩,⟨(R u85 Z1062 85),(R (R Z2194 u44 44) u59 59),Z3653,(R u85 Z1062 85)⟩,⟨Z1341,(R u108 Z2474 108),Z3885,Z1341⟩⟩,⟨⟨(R u12 Z155 12),Z1606,(R u121 Z2940 121),(R u12 Z155 12)⟩,⟨(R u79 Z811 79),(R u101 Z1934 101),Z3495,(R u79 Z811 79)⟩,⟨(R u85 Z1112 85),Z2325,Z3724,(R u85 Z1112 85)⟩,⟨(R u124 (R u92 Z1438 92) 124),(R (R Z2588 u116 116) u122 122),(R (R Z4103 u42 42) u106 106),(R u124 (R u92 Z1438 92) 124)⟩⟩,⟨⟨Z401,Z1754,(R u121 Z3144 121),Z401⟩,⟨Z929,(R u101 Z1997 101),Z3546,Z929⟩,⟨Z1187,(R Z2377 u106 106),Z3783,Z1187⟩,⟨Z1503,Z2651,Z1503,Z1503⟩⟩,⟨⟨(R u12 Z516 12),Z1801,(R (R Z3234 u59 59) u64 64),(R u12 Z516 12)⟩,⟨Z982,(R u120 Z2053 120),Z3613,Z982⟩,⟨Z1235,(R u79 Z2421 79),Z3841,Z1235⟩,⟨Z1536,Z2799,Z1536,Z1536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1543,Z2826,(R u65 Z21 65)⟩,⟨(R Z538 u15 15),(R Z1814 u97 97),(R (R Z3262 u123 123) u128 128),(R Z538 u15 15)⟩,⟨Z1001,Z2064,Z3618,Z1001⟩,⟨(R u57 Z1251 57),(R u79 Z2428 79),Z3873,(R u57 Z1251 57)⟩⟩,⟨⟨(R u65 Z117 65),(R u79 Z1582 79),(R (R u120 Z2909 120) u128 128),(R u65 Z117 65)⟩,⟨(R Z720 u74 74),(R u101 Z1895 101),Z3417,(R Z720 u74 74)⟩,⟨(R u21 Z1080 21),(R Z2222 u123 123),Z3661,(R u21 Z1080 21)⟩,⟨(R (R Z1365 u28 28) u59 59),(R u121 Z2516 121),Z3952,(R (R Z1365 u28 28) u59 59)⟩⟩,⟨⟨Z164,(R (R (R Z1632 u16 16) u28 28) u64 64),Z3105,Z164⟩,⟨Z894,Z1958,Z3510,Z894⟩,⟨(R u21 Z1133 21),Z2344,Z3758,(R u21 Z1133 21)⟩,⟨Z1470,Z2613,(R (R Z4122 u42 42) u106 106),Z1470⟩⟩,⟨⟨(R u65 Z449 65),Z1771,(R (R Z3180 u58 58) u64 64),(R u65 Z449 65)⟩,⟨Z944,Z2016,Z3570,Z944⟩,⟨(R Z1205 u56 56),Z2387,Z3791,(R Z1205 u56 56)⟩,⟨Z1513,Z2771,Z1513,Z1513⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1548,(R u120 Z2838 120),(R u1 Z39 1)⟩,⟨(R Z562 u76 76),Z1822,Z3321,(R Z562 u76 76)⟩,⟨(R Z1014 u28 28),(R u121 Z2102 121),Z3635,(R Z1014 u28 28)⟩,⟨(R u121 Z1280 121),(R (R (R Z2458 u16 16) u44 44) u64 64),Z3878,(R u121 Z1280 121)⟩⟩,⟨⟨(R u65 Z128 65),(R u79 Z1589 79),(R u57 Z2924 57),(R u65 Z128 65)⟩,⟨(R u79 Z773 79),(R u37 Z1907 37),Z3434,(R u79 Z773 79)⟩,⟨(R u85 Z1103 85),(R u108 (R (R Z2271 u76 76) u106 106) 108),Z3668,(R u85 Z1103 85)⟩,⟨(R u92 Z1375 92),Z2554,(R (R Z4039 u42 42) u106 106),(R u92 Z1375 92)⟩⟩,⟨⟨Z288,(R u92 Z1643 92),(R u57 Z3117 57),Z288⟩,⟨Z899,(R u37 Z1970 37),Z3517,Z899⟩,⟨(R u85 Z1159 85),Z2358,Z3763,(R u85 Z1159 85)⟩,⟨(R u85 Z1487 85),Z2636,(R u85 Z1487 85),(R u85 Z1487 85)⟩⟩,⟨⟨(R u12 (R u10 Z462 10) 12),Z1782,(R (R Z3206 u122 122) u128 128),(R u12 (R u10 Z462 10) 12)⟩,⟨Z956,(R Z2034 u56 56),Z3577,Z956⟩,⟨(R u120 Z1218 120),Z2399,Z3817,(R u120 Z1218 120)⟩,⟨Z1518,(R u120 Z2790 120),Z1518,Z1518⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z1554,(R u120 Z2842 120),(R u65 Z68 65)⟩,⟨(R u79 Z647 79),(R Z1844 u44 44),Z3327,(R u79 Z647 79)⟩,⟨(R u21 Z1044 21),Z2181,Z3649,(R u21 Z1044 21)⟩,⟨(R (R Z1310 u28 28) u58 58),(R u108 Z2466 108),Z3882,(R (R Z1310 u28 28) u58 58)⟩⟩,⟨⟨(R u12 Z146 12),(R u79 Z1598 79),(R u57 Z2928 57),(R u12 Z146 12)⟩,⟨(R u79 Z805 79),(R u37 Z1913 37),Z3445,(R u79 Z805 79)⟩,⟨(R u85 Z1108 85),(R u101 Z2310 101),Z3719,(R u85 Z1108 85)⟩,⟨(R u124 (R u92 Z1429 92) 124),(R Z2565 u58 58),(R (R Z4068 u42 42) u106 106),(R u124 (R u92 Z1429 92) 124)⟩⟩,⟨⟨(R Z349 u69 69),(R (R Z1734 u33 33) u42 42),(R u121 Z3137 121),(R Z349 u69 69)⟩,⟨Z922,(R u101 Z1987 101),Z3524,Z922⟩,⟨(R u85 Z1170 85),Z2370,Z3778,(R u85 Z1170 85)⟩,⟨Z1496,(R (R Z2644 u116 116) u123 123),Z1496,Z1496⟩⟩,⟨⟨(R (R u10 Z484 10) u42 42),(R Z1791 u33 33),Z3231,(R (R u10 Z484 10) u42 42)⟩,⟨Z971,(R u120 Z2049 120),Z3593,Z971⟩,⟨(R u120 Z1227 120),(R u79 Z2417 79),Z3825,(R u120 Z1227 120)⟩,⟨Z1529,(R u120 Z2794 120),Z1529,Z1529⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z1562,(R u120 Z2888 120),(R u1 Z92 1)⟩,⟨(R u10 Z690 10),(R Z1867 u116 116),Z3337,(R u10 Z690 10)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R (R Z2195 u44 44) u59 59),Z3654,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨Z1355,(R u108 Z2479 108),Z3886,Z1355⟩⟩,⟨⟨(R u12 Z156 12),(R (R Z1627 u16 16) u28 28),(R u121 Z2941 121),(R u12 Z156 12)⟩,⟨(R u79 Z812 79),(R u101 Z1936 101),Z3500,(R u79 Z812 79)⟩,⟨Z1128,Z2329,Z3742,Z1128⟩,⟨(R u92 (R Z1441 u76 76) 92),(R (R Z2589 u116 116) u122 122),(R (R Z4114 u42 42) u106 106),(R u92 (R Z1441 u76 76) 92)⟩⟩,⟨⟨Z403,Z1757,(R u121 Z3150 121),Z403⟩,⟨(R Z930 u81 81),(R u101 Z1998 101),Z3563,(R Z930 u81 81)⟩,⟨Z1190,(R Z2380 u106 106),Z3784,Z1190⟩,⟨Z1504,Z2657,Z1504,Z1504⟩⟩,⟨⟨(R u12 Z520 12),Z1808,(R (R Z3236 u59 59) u64 64),(R u12 Z520 12)⟩,⟨(R Z983 u81 81),(R u120 Z2054 120),Z3614,(R Z983 u81 81)⟩,⟨(R u57 Z1239 57),(R u79 Z2424 79),Z3854,(R u57 Z1239 57)⟩,⟨Z1539,(R Z2804 u117 117),Z1539,Z1539⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1544,(R (R Z2829 u53 53) u56 56),(R u65 Z25 65)⟩,⟨(R u79 Z551 79),(R Z1815 u97 97),Z3317,(R u79 Z551 79)⟩,⟨(R Z1010 u28 28),(R u57 Z2076 57),Z3619,(R Z1010 u28 28)⟩,⟨(R u121 Z1268 121),Z2435,Z3874,(R u121 Z1268 121)⟩⟩,⟨⟨(R u65 Z118 65),Z1583,(R (R u120 (R Z2910 u116 116) 120) u128 128),(R u65 Z118 65)⟩,⟨(R Z722 u74 74),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3427,(R Z722 u74 74)⟩,⟨(R u21 Z1081 21),(R u124 (R u108 Z2255 108) 124),Z3663,(R u21 Z1081 21)⟩,⟨(R (R Z1366 u28 28) u59 59),(R (R (R Z2537 u81 81) u97 97) u117 117),(R (R Z4023 u42 42) u106 106),(R (R Z1366 u28 28) u59 59)⟩⟩,⟨⟨Z174,(R u92 Z1633 92),(R u57 Z3106 57),Z174⟩,⟨Z896,(R u37 Z1959 37),Z3512,Z896⟩,⟨(R u21 Z1144 21),Z2345,Z3759,(R u21 Z1144 21)⟩,⟨(R u85 Z1475 85),(R Z2615 u59 59),(R (R Z4123 u42 42) u106 106),(R u85 Z1475 85)⟩⟩,⟨⟨(R u65 Z450 65),Z1773,(R (R Z3181 u58 58) u64 64),(R u65 Z450 65)⟩,⟨Z945,Z2022,Z3572,Z945⟩,⟨(R Z1206 u56 56),Z2388,Z3792,(R Z1206 u56 56)⟩,⟨Z1514,Z2773,Z1514,Z1514⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z1549,(R u120 Z2839 120),(R u10 (R u1 Z43 1) 10)⟩,⟨(R u12 (R u10 Z567 10) 12),(R Z1839 u44 44),Z3322,(R u12 (R u10 Z567 10) 12)⟩,⟨(R Z1015 u28 28),(R u121 Z2109 121),Z3639,(R Z1015 u28 28)⟩,⟨(R Z1282 u81 81),(R (R (R Z2460 u16 16) u44 44) u64 64),Z3879,(R Z1282 u81 81)⟩⟩,⟨⟨(R u65 Z129 65),(R u79 Z1591 79),(R u57 Z2925 57),(R u65 Z129 65)⟩,⟨(R u79 Z774 79),(R u37 Z1908 37),Z3436,(R u79 Z774 79)⟩,⟨(R u85 Z1104 85),(R u37 Z2278 37),Z3670,(R u85 Z1104 85)⟩,⟨(R Z1393 u123 123),Z2560,Z4050,(R Z1393 u123 123)⟩⟩,⟨⟨(R u79 Z331 79),(R Z1656 u128 128),(R u57 Z3118 57),(R u79 Z331 79)⟩,⟨Z901,(R u37 Z1972 37),Z3519,Z901⟩,⟨(R u85 Z1166 85),Z2359,Z3764,(R u85 Z1166 85)⟩,⟨(R u85 Z1488 85),Z2639,(R u85 Z1488 85),(R u85 Z1488 85)⟩⟩,⟨⟨(R u12 (R u10 Z470 10) 12),Z1783,(R (R Z3207 u122 122) u128 128),(R u12 (R u10 Z470 10) 12)⟩,⟨(R Z959 u17 17),(R u120 Z2043 120),Z3578,(R Z959 u17 17)⟩,⟨(R u120 Z1221 120),Z2411,Z3820,(R u120 Z1221 120)⟩,⟨Z1519,(R u120 Z2791 120),Z1519,Z1519⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z1557,Z2849,(R u65 Z71 65)⟩,⟨(R u79 Z648 79),(R u108 Z1846 108),Z3328,(R u79 Z648 79)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R Z2191 u44 44) u59 59),Z3651,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨(R u92 Z1325 92),(R u108 Z2468 108),Z3883,(R u92 Z1325 92)⟩⟩,⟨⟨(R u12 Z149 12),(R u79 Z1599 79),(R (R (R u57 Z2929 57) u58 58) u59 59),(R u12 Z149 12)⟩,⟨(R u79 Z806 79),(R u101 Z1932 101),Z3449,(R u79 Z806 79)⟩,⟨(R u85 Z1109 85),(R u101 Z2320 101),Z3721,(R u85 Z1109 85)⟩,⟨(R u124 (R u92 Z1433 92) 124),(R Z2566 u58 58),Z4069,(R u124 (R u92 Z1433 92) 124)⟩⟩,⟨⟨Z372,(R (R Z1737 u33 33) u42 42),(R u121 Z3138 121),Z372⟩,⟨Z925,(R u101 Z1995 101),Z3525,Z925⟩,⟨(R u85 Z1171 85),Z2371,Z3780,(R u85 Z1171 85)⟩,⟨Z1500,(R (R Z2645 u116 116) u123 123),Z1500,Z1500⟩⟩,⟨⟨Z512,Z1797,(R (R Z3232 u59 59) u64 64),Z512⟩,⟨Z972,Z2050,Z3602,Z972⟩,⟨(R u120 Z1228 120),(R u79 Z2418 79),Z3830,(R u120 Z1228 120)⟩,⟨Z1532,(R u120 Z2795 120),Z1532,Z1532⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1566,(R u120 Z2889 120),(R u1 Z102 1)⟩,⟨Z705,(R u37 Z1879 37),Z3339,Z705⟩,⟨Z1076,(R u108 Z2198 108),Z3656,Z1076⟩,⟨Z1358,(R Z2485 u128 128),(R (R Z3907 u42 42) u106 106),Z1358⟩⟩,⟨⟨(R u12 Z158 12),(R (R Z1628 u28 28) u64 64),(R u121 Z2942 121),(R u12 Z158 12)⟩,⟨(R u79 Z813 79),(R u101 Z1937 101),Z3505,(R u79 Z813 79)⟩,⟨Z1129,Z2332,Z3746,Z1129⟩,⟨Z1447,(R (R Z2591 u116 116) u122 122),(R (R Z4115 u42 42) u106 106),Z1447⟩⟩,⟨⟨Z404,(R (R Z1760 u97 97) u106 106),Z3158,Z404⟩,⟨Z936,(R u101 Z2000 101),Z3564,Z936⟩,⟨Z1193,Z2382,Z3786,Z1193⟩,⟨Z1507,Z2663,Z1507,Z1507⟩⟩,⟨⟨(R u12 Z521 12),Z1810,(R (R Z3258 u123 123) u128 128),(R u12 Z521 12)⟩,⟨Z989,(R u120 Z2056 120),Z3615,Z989⟩,⟨(R u57 Z1242 57),Z2425,Z3861,(R u57 Z1242 57)⟩,⟨Z1540,Z2806,Z1540,Z1540⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
