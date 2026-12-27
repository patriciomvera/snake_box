import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1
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
private def s2753257 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 105563585773596) (lf 57349) (lf 57349)) (lf 3288703013) (lf 125908377182341) (lf 129757741613220)) (node (node (lf 95118293049477) (lf 139654889193596) (lf 95118293049477) (lf 95118293049477)) (lf 7084346957107568115856) (lf 5436465223) (lf 137454121795762)) (node (lf 14429642887) (lf 1116994424628740264) (lf 118761551708308) (lf 3178773)) (node (lf 55528894275589) (lf 35738356211759) (lf 12839492374438240419868) (lf 3342663))) (node (node (node (lf 9463472261) (lf 139649252048936) (lf 9463472261) (lf 9463472261)) (lf 15906349229) (lf 13490512007) (lf 68726792429645)) (node (lf 7674566190327676371080) (lf 33538661834789) (lf 16040845519) (lf 17114816731)) (node (lf 33537319477269) (lf 12550824091) (lf 122609976533143) (lf 3211553)) (node (lf 30239724216359) (lf 140200686117039) (lf 123710025162959) (lf 3342685))) (node (node (node (lf 4764917767) (lf 109964048269376) (lf 4764917767) (lf 4764917767)) (lf 16040468655) (lf 119310502125765) (lf 201218077605934)) (node (lf 14161240211) (lf 846776247694688404) (lf 123709085556937) (lf 69827243532351)) (node (lf 14966841505) (lf 33538661785629) (lf 1008925627905638600) (lf 3326247)) (node (lf 1384489) (lf 35738289143840) (lf 6510223393) (lf 3342701))) (node (node (node (lf 40134926016521) (lf 125358553464916) (lf 40134926016521) (lf 40134926016521)) (lf 11215841098488869093392) (lf 1794255) (lf 130857723101360)) (node (lf 117108525670533) (lf 855785096552530070) (lf 12470404365078758055954) (lf 3227907)) (node (lf 10805813393) (lf 139101174472885) (lf 8389402715) (lf 3326269)) (node (lf 101716705222821) (lf 55531042054213) (lf 59930162520133) (lf 1277980)))) (node (node (node (node (lf 1106053) (lf 123155772080156) (lf 1106053) (lf 1106053)) (lf 3020201997) (lf 1026937276964839556) (lf 15973761190)) (node (lf 1216014783430647814) (lf 3557187603) (lf 7449731143) (lf 16711876792)) (node (lf 1270064576834273307) (lf 4228358203) (lf 1761367) (lf 3326229)) (node (lf 95119098552453) (lf 69823216672815) (lf 69825498701915) (lf 3260747))) (node (node (node (lf 10000375941) (lf 123157382692916) (lf 10000375941) (lf 10000375941)) (lf 3288719399) (lf 14430036103) (lf 16980484325)) (node (lf 1204243) (lf 32988906012708) (lf 1712209) (lf 2072701)) (node (lf 2213753419977885646860) (lf 35738222026805) (lf 999917878962077846) (lf 3326241)) (node (lf 1324087980348203014) (lf 17114325179) (lf 15101321423) (lf 3162467))) (node (node (node (lf 13355786375) (lf 125357211287616) (lf 13355786375) (lf 13355786375)) (lf 12819226767) (lf 119310502109321) (lf 17114718415)) (node (lf 46731190509587) (lf 34638307680279) (lf 14027432081) (lf 69826371108926)) (node (lf 999887088542466190) (lf 95509714830349899919687708) (lf 1117015867454554312) (lf 3260715)) (node (lf 26940786663433) (lf 106115557171377) (lf 123709622460577) (lf 3309935))) (node (node (node (lf 92918464454791) (lf 123159664394326) (lf 92918464454791) (lf 92918464454791)) (lf 11879702697) (lf 663629) (lf 1007699)) (node (lf 954848892909928580) (lf 106115288719541) (lf 14698602707) (lf 3318163)) (node (lf 15100813457) (lf 103915996946589) (lf 8389353501) (lf 3326271)) (node (lf 828755251310133384) (lf 55531042021381) (lf 57731139018789) (lf 1572928)))) (node (node (node (node (lf 1089541) (lf 139648446742556) (lf 1089541) (lf 1089541)) (lf 3984766962290204639244) (lf 47833655336967) (lf 66527500738633)) (node (lf 11745222791) (lf 12282405043) (lf 7449731087) (lf 8523849851)) (node (lf 14698127515) (lf 4228341787) (lf 52232641372183) (lf 3293463)) (node (lf 125905424130181) (lf 11732696719070832541742) (lf 69825364451415) (lf 3211601))) (node (node (node (lf 13221666949) (lf 105565330604086) (lf 13221666949) (lf 13221666949)) (lf 3154436111) (lf 57729259987013) (lf 16980484269)) (node (lf 1812127763) (lf 103915996995749) (lf 53331750363153) (lf 68727664902204)) (node (lf 846764701413228684) (lf 68723570860085) (lf 136903762043093) (lf 3260709)) (node (lf 100616656707719) (lf 17114325167) (lf 17114587355) (lf 3342691))) (node (node (node (lf 13355901063) (lf 116561655005256) (lf 13355901063) (lf 13355901063)) (lf 1450033) (lf 972891882211819656) (lf 17114718383)) (node (lf 46732801187861) (lf 34088551858198) (lf 15101206673) (lf 140204511707326)) (node (lf 1318945) (lf 106115557187765) (lf 745499) (lf 3227955)) (node (lf 468400752277372964) (lf 869299194305118384) (lf 123709957996704) (lf 3187075))) (node (node (node (lf 110510650499205) (lf 139652339056726) (lf 110510650499205) (lf 110510650499205)) (lf 106114751766697) (lf 630797) (lf 679987)) (node (lf 47832446984199) (lf 136902151184567) (lf 1744981) (lf 3227913)) (node (lf 123708011454621) (lf 7084401006900703232156) (lf 8389402701) (lf 3227973)) (node (lf 483373) (lf 117111747322053) (lf 468429893160960036) (lf 1835104)))) (node (node (node (node (lf 1409392645) (lf 117659019165736) (lf 1409392645) (lf 1409392645)) (lf 12684992677) (lf 13893181639) (lf 1621361843598295080)) (node (lf 1187857) (lf 12282388627) (lf 14027448463) (lf 13946306041455445753914)) (node (lf 981886983818403986) (lf 12685107355) (lf 51682885550102) (lf 3277083)) (node (lf 810742502202318980) (lf 106115691372719) (lf 12913288357382577635406) (lf 3178845))) (node (node (node (lf 1543577607) (lf 123157516910646) (lf 1543577607) (lf 1543577607)) (lf 7449468943) (lf 468414498119122952) (lf 139104127393965)) (node (lf 10134659219) (lf 103915996881045) (lf 14027448521) (lf 16980590780)) (node (lf 12819112091) (lf 68723839311925) (lf 123709622493385) (lf 3211559)) (node (lf 12282355879) (lf 35738356260897) (lf 17114587343) (lf 3178861))) (node (node (node (lf 22541129293831) (lf 136352864600136) (lf 22541129293831) (lf 22541129293831)) (lf 35737416605737) (lf 745551) (lf 15906513073)) (node (lf 99516339626131) (lf 105015777091751) (lf 6107603027) (lf 3162371)) (node (lf 53330676293649) (lf 139100906021045) (lf 14967070931) (lf 3178813)) (node (lf 97318121824421) (lf 869298094524989600) (lf 23757357155) (lf 3342715))) (node (node (node (lf 9887797121271134789636) (lf 139653010145376) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 11879686289) (lf 13758931085) (lf 2056371)) (node (lf 12282159251) (lf 136901614280873) (lf 46734747664404) (lf 3244301)) (node (lf 29139809902597) (lf 9298023808193998979228) (lf 5704884253) (lf 3162439)) (node (lf 1532077) (lf 125907571875973) (lf 129757741859012) (lf 2080894))))) (node (node (node (node (node (lf 155653) (lf 109961632350236) (lf 155653) (lf 155653)) (lf 4094042157) (lf 954875284611965060) (lf 15235342503)) (node (lf 112710479093893) (lf 1466419) (lf 6376005711) (lf 2039929)) (node (lf 14429905047) (lf 1116998273120780456) (lf 972894631594852500) (lf 3227925)) (node (lf 10773348923201055662084) (lf 69823350956087) (lf 12839492371139302883356) (lf 3162443))) (node (node (node (lf 10000343173) (lf 100067638165556) (lf 10000343173) (lf 10000343173)) (lf 15906218125) (lf 14430101703) (lf 68726792429613)) (node (lf 7674638256168252850316) (lf 33538661834773) (lf 14966972559) (lf 17114816699)) (node (lf 2214830101) (lf 16845856923) (lf 999917878962176198) (lf 3244321)) (node (lf 25841275035655) (lf 17114341567) (lf 140202833862871) (lf 3211615))) (node (node (node (lf 4765048839) (lf 116561118134336) (lf 4765048839) (lf 4765048839)) (lf 12819226791) (lf 119311039013063) (lf 2089199)) (node (lf 7748434236364146507923) (lf 846777897163456660) (lf 14027432137) (lf 69827176546398)) (node (lf 14966546583) (lf 68723570810925) (lf 1117015867454570708) (lf 3162411)) (node (lf 26940786663461) (lf 35738289045536) (lf 53332622835744) (lf 3211631))) (node (node (node (lf 9740061023700435124228) (lf 136353669906516) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 11215908654132681342992) (lf 14631420108) (lf 15973613744)) (node (lf 117110136348821) (lf 828762948696850582) (lf 14430150867) (lf 3252619)) (node (lf 12953329821) (lf 106115557073053) (lf 6510305309) (lf 3211583)) (node (lf 101716168319113) (lf 46734143692805) (lf 59930162520101) (lf 1376296)))) (node (node (node (node (lf 1204357) (lf 125354795368476) (lf 1204357) (lf 1204357)) (lf 7315234853) (lf 1630279) (lf 15168225446)) (node (lf 9731956871) (lf 3959873587) (lf 5302181903) (lf 16711876792)) (node (lf 1270064576834265106) (lf 4094124083) (lf 52232641470535) (lf 3211543)) (node (lf 125905692598437) (lf 11732417495893935570990) (lf 53332690001999) (lf 3293515))) (node (node (node (lf 11074117765) (lf 125356405981236) (lf 11074117765) (lf 11074117765)) (lf 4228259887) (lf 963883583378350214) (lf 15906676941)) (node (lf 1543675923) (lf 32988906012692) (lf 53331750412361) (lf 8389615725)) (node (lf 6936696433977169445004) (lf 35738222026781) (lf 999917328870719638) (lf 3178789)) (node (lf 100617059377319) (lf 12819292335) (lf 17114603743) (lf 3195235))) (node (node (node (lf 11208351879) (lf 136352327729216) (lf 11208351879) (lf 11208351879)) (lf 16040583343) (lf 972891882211819716) (lf 17114718383)) (node (lf 46732801122323) (lf 30239992635415) (lf 15101206729) (lf 572024230268092478)) (node (lf 999903581619568790) (lf 95509714830349899919622172) (lf 1794139) (lf 3309867)) (node (lf 57727649128487) (lf 106115557171361) (lf 123709958062288) (lf 3342703))) (node (node (node (lf 110510650499207) (lf 125358687682646) (lf 110510650499207) (lf 110510650499207)) (lf 106114751783057) (lf 7315529805) (lf 1007667)) (node (lf 954862087049461892) (lf 101717107974313) (lf 14430134419) (lf 3326211)) (node (lf 15101075617) (lf 139100905971885) (lf 6510256205) (lf 3350935)) (node (lf 828759099802173576) (lf 11953868503918762827780) (lf 59930162274341) (lf 1638472)))) (node (node (node (node (lf 1409359877) (lf 98967321215016) (lf 1409359877) (lf 1409359877)) (lf 11879686309) (lf 1468216364308684806) (lf 66527500738601)) (node (lf 13892706439) (lf 12550840499) (lf 14027448519) (lf 8389615675)) (node (lf 120409073885339) (lf 8254906427) (lf 51682885648454) (lf 3326231)) (node (lf 99517413499013) (lf 106115691405495) (lf 69825364418639) (lf 3293521))) (node (node (node (lf 13221798021) (lf 109963377180726) (lf 13221798021) (lf 13221798021)) (lf 7449468967) (lf 40136939708425) (lf 15906480301)) (node (lf 3422740499) (lf 103916265447589) (lf 12396644407632502292552) (lf 139105067180221)) (node (lf 846763051944411276) (lf 68723570860061) (lf 123709622509769) (lf 3309861)) (node (lf 12282306727) (lf 9371810785588751548590) (lf 140202699579599) (lf 3178857))) (node (node (node (lf 13356032135) (lf 117661166649416) (lf 13356032135) (lf 13356032135)) (lf 35737416622121) (lf 972891882211803272) (lf 16040714415)) (node (lf 46732801122309) (lf 30239925518358) (lf 8265082710607389065360) (lf 140204511576254)) (node (lf 35736342732817) (lf 106115557187741) (lf 6376087635) (lf 3277107)) (node (lf 468396903785332744) (lf 869299194305118368) (lf 1013431976446263456) (lf 3219847))) (node (node (node (lf 110512261111941) (lf 125359358771296) (lf 110512261111941) (lf 110512261111941)) (lf 11879686313) (lf 14027432133) (lf 67076786634802)) (node (lf 1252030384766599174) (lf 136901614297257) (lf 5704933445) (lf 3293449)) (node (lf 1351717) (lf 9298023808194401697964) (lf 6510190621) (lf 3260741)) (node (lf 483375) (lf 125907840344261) (lf 486444291670442020) (lf 1867876)))) (node (node (node (node (lf 2483200005) (lf 123156577386536) (lf 2483200005) (lf 2483200005)) (lf 11611185293) (lf 113812943986823) (lf 1621353596925313064)) (node (lf 2951695233922430500872) (lf 12550824083) (lf 14966972615) (lf 17114833147)) (node (lf 1286173) (lf 16845873339) (lf 119311441748167) (lf 3293467)) (node (lf 1026915284316102788) (lf 12953575607) (lf 123710025195735) (lf 3244381))) (node (node (node (lf 2617319431) (lf 125356540198966) (lf 2617319431) (lf 2617319431)) (lf 4058562945784431820814) (lf 468418346611163144) (lf 1135037413527748780)) (node (lf 14161191059) (lf 846777897163571364) (lf 114912858284177) (lf 139105000063164)) (node (lf 14966595739) (lf 35738221912093) (lf 136904298930389) (lf 3227943)) (node (lf 11745419399) (lf 35738356162593) (lf 1843297) (lf 3195245))) (node (node (node (lf 40133315338247) (lf 138551887888456) (lf 40133315338247) (lf 40133315338247)) (lf 26941055115281) (lf 181425459019852) (lf 15973843152)) (node (lf 117108525670547) (lf 105015777091735) (lf 5704933395) (lf 3187075)) (node (lf 1297071879269613584) (lf 139100906021021) (lf 14698569883) (lf 3244349)) (node (lf 101716168335525) (lf 1613893) (lf 1876195) (lf 1179664))) (node (node (node (lf 86321394720901) (lf 138553766936676) (lf 86321394720901) (lf 86321394720901)) (lf 12953460905) (lf 15906480269) (lf 1859795)) (node (lf 14429642899) (lf 136902151184553) (lf 119311307530389) (lf 3326221)) (node (lf 55528894308389) (lf 1564735) (lf 8389304349) (lf 3211591)) (node (lf 1532079) (lf 125908377247941) (lf 129757741858980) (lf 92369446043676))))) (node (node (node (node (node (lf 155655) (lf 116558702215196) (lf 155655) (lf 155655)) (lf 7315267629) (lf 1026932878649892996) (lf 16040648871)) (node (lf 112711552966797) (lf 3691421747) (lf 7449747535) (lf 2040024)) (node (lf 118209782145159) (lf 1116998273120764072) (lf 117112082825364) (lf 3277077)) (node (lf 10773348927599370608644) (lf 69823350956079) (lf 1826911) (lf 3195211))) (node (node (node (lf 11074084997) (lf 105565196386356) (lf 11074084997) (lf 11074084997)) (lf 8707709976289488437388) (lf 118211393151111) (lf 1639370194458083372)) (node (lf 7674638256168252850312) (lf 29140480991253) (lf 16040714383) (lf 16846119099)) (node (lf 4093911069) (lf 9224227824150620029082) (lf 999917878962176150) (lf 3277089)) (node (lf 30239321546759) (lf 12819325111) (lf 15101321431) (lf 3318163))) (node (node (node (lf 10134560903) (lf 117660629778496) (lf 10134560903) (lf 10134560903)) (lf 11745419407) (lf 114912455614601) (lf 1958095)) (node (lf 1220629) (lf 1499191) (lf 114912724066449) (lf 69827176546366)) (node (lf 14966841499) (lf 68723570810909) (lf 1117012018962530504) (lf 3195179)) (node (lf 22542605918217) (lf 35738154827808) (lf 123710025179345) (lf 3244399))) (node (node (node (lf 9740205138888510980100) (lf 138552693194836) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 106114751783081) (lf 1679437) (lf 15839396016)) (node (lf 117110136283269) (lf 855785096552431766) (lf 14698586323) (lf 3260675)) (node (lf 15100813469) (lf 139101174472877) (lf 8389353557) (lf 3277119)) (node (lf 828759099802173604) (lf 55530236715013) (lf 55531981545509) (lf 1474612)))) (node (node (node (node (lf 1204359) (lf 136349911810076) (lf 1204359) (lf 1204359)) (lf 4094009357) (lf 47834058006599) (lf 15973531814)) (node (lf 11745239183) (lf 3691405331) (lf 7449862223) (lf 16711876792)) (node (lf 10537361555) (lf 8254890043) (lf 52232641470487) (lf 3227927)) (node (lf 99517145063557) (lf 11732696719620923932726) (lf 69825498701911) (lf 3342667))) (node (node (node (lf 13221601413) (lf 138550545711156) (lf 13221601413) (lf 13221601413)) (lf 7449485359) (lf 1646665) (lf 15906676909)) (node (lf 3422724115) (lf 29140413874196) (lf 53331750412305) (lf 8389615677)) (node (lf 720662262378037388) (lf 68723839311931) (lf 123709622509781) (lf 3195173)) (node (lf 96218610196615) (lf 140200551833775) (lf 140202699612375) (lf 3228003))) (node (node (node (lf 13355835527) (lf 138551351017536) (lf 13355835527) (lf 13355835527)) (lf 16040452239) (lf 936859236700815496) (lf 16040714415)) (node (lf 29139004465157) (lf 34638307581975) (lf 123709085524113) (lf 140203773386943)) (node (lf 999903581619536014) (lf 95509714816837451367415836) (lf 778331) (lf 3326251)) (node (lf 26940786647049) (lf 106115557105825) (lf 1013431976446263456) (lf 3252619))) (node (node (node (lf 110512261111943) (lf 136353804124246) (lf 110512261111943) (lf 110512261111943)) (lf 12953460911) (lf 630853) (lf 811091)) (node (lf 1237015) (lf 136901614297269) (lf 14698569875) (lf 3350935)) (node (lf 106113677893777) (lf 139100905971869) (lf 8389402709) (lf 3178821)) (node (lf 828759099802157192) (lf 11953940561512800755716) (lf 486445941139456068) (lf 1736788)))) (node (node (node (node (lf 2483101701) (lf 100066832859176) (lf 2483101701) (lf 2483101701)) (lf 12685025453) (lf 1468220762757849094) (lf 57731139051561)) (node (lf 13892968591) (lf 12148170899) (lf 14966989007) (lf 8523833435)) (node (lf 12550627475) (lf 4501284810151336230938) (lf 51682885648406) (lf 3162395)) (node (lf 125906229502117) (lf 12953575611) (lf 12913153249393756520526) (lf 3227987))) (node (node (node (lf 7231862348606289805445) (lf 116560447045686) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 4228243471) (lf 468418346611163204) (lf 139104127590605)) (node (lf 5570224147) (lf 103916265447573) (lf 12396644407632502292496) (lf 16980590828)) (node (lf 846764701413179532) (lf 35738221977645) (lf 136904298930391) (lf 3326245)) (node (lf 11342766215) (lf 1581121) (lf 14967038159) (lf 3211625))) (node (node (node (lf 7305658333200028598407) (lf 123158724870216) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 26941189333009) (lf 647245) (lf 16040960209)) (node (lf 10182836931262867980292) (lf 34088551759894) (lf 1728595) (lf 140203706269886)) (node (lf 53328528777233) (lf 139101174472891) (lf 8255168603) (lf 3309875)) (node (lf 468400752277372936) (lf 869299194305052832) (lf 123709555343520) (lf 3277179))) (node (node (node (lf 110512261177481) (lf 136354475212896) (lf 110512261177481) (lf 110512261177481)) (lf 106114751766673) (lf 15906513101) (lf 2056419)) (node (lf 1252047976952643590) (lf 106115288703145) (lf 5704933397) (lf 3326217)) (node (lf 29140078370853) (lf 9298023808194401697948) (lf 8389402653) (lf 3293509)) (node (lf 163831125229612) (lf 125908377215173) (lf 486445941139210276) (lf 2031736)))) (node (node (node (node (lf 4630683653) (lf 125355600674856) (lf 4630683653) (lf 4630683653)) (lf 15906218149) (lf 14430052551) (lf 1621361843598065704)) (node (lf 2951695242168969052172) (lf 837769598330101906) (lf 16040714439) (lf 16980599003)) (node (lf 2214830107) (lf 12819325083) (lf 122610110881991) (lf 3326235)) (node (lf 1026919682362613892) (lf 140200686117047) (lf 140202833862875) (lf 3277149))) (node (node (node (lf 4764803079) (lf 138550679928886) (lf 4764803079) (lf 4764803079)) (lf 11879702695) (lf 468418346611146760) (lf 1957999)) (node (lf 14161207443) (lf 846777897163571348) (lf 15101206735) (lf 16980476092)) (node (lf 10805764239) (lf 68723839311917) (lf 136903762026697) (lf 3260711)) (node (lf 12282290311) (lf 35738221944865) (lf 6510338129) (lf 3244397))) (node (node (node (lf 40134925950983) (lf 139651399532616) (lf 40134925950983) (lf 40134925950983)) (lf 35737416605713) (lf 1695949) (lf 15973843120)) (node (lf 117110136283283) (lf 101717107859607) (lf 6107619411) (lf 3195139)) (node (lf 1297089471455658000) (lf 106115557138605) (lf 1126021967331868826) (lf 3277117)) (node (lf 92919941079177) (lf 46734412161093) (lf 1876069) (lf 117657408552976))) (node (node (node (lf 95118293082253) (lf 139653278580836) (lf 95118293082253) (lf 95118293082253)) (lf 11879653521) (lf 1062963875027648652) (lf 1859763)) (node (lf 118209782145171) (lf 864792845495992488) (lf 119311307415701) (lf 3211535)) (node (lf 55528088969221) (lf 35738356244535) (lf 8389238813) (lf 3227975)) (node (lf 12483674284) (lf 117111747289221) (lf 125909249589412) (lf 98966515908636))))) (node (node (node (node (node (lf 141838207991812) (lf 117658213859356) (lf 141838207991812) (lf 141838207991812)) (lf 4094009381) (lf 1026937276696404100) (lf 15973761222)) (node (lf 918828891648401540) (lf 3959857203) (lf 6375989319) (lf 2039992)) (node (lf 1270064574820999186) (lf 1531963) (lf 118761551593620) (lf 3293461)) (node (lf 99517413531813) (lf 69823216705591) (lf 53332690034775) (lf 3244363))) (node (node (node (lf 13221568645) (lf 109963242962996) (lf 13221568645) (lf 13221568645)) (lf 1433647) (lf 13893165191) (lf 1639378441399271468)) (node (lf 7674638256168252833928) (lf 33538661720085) (lf 8781650092566125265038) (lf 1144052860663316666)) (node (lf 4093878293) (lf 1548349) (lf 972895731106496662) (lf 3293473)) (node (lf 1324083581899038726) (lf 140200551866551) (lf 140202833862863) (lf 3342687))) (node (node (node (lf 11208302727) (lf 123158187999296) (lf 11208302727) (lf 11208302727)) (lf 16040452263) (lf 119311039013061) (lf 1958063)) (node (lf 29139004465171) (lf 34638307680295) (lf 15101206733) (lf 69827176415294)) (node (lf 855771900466610318) (lf 68723570745373) (lf 1117015867454570696) (lf 3244331)) (node (lf 57727112241189) (lf 106115691421881) (lf 123710025179297) (lf 3285391))) (node (node (node (lf 9740205152082650513412) (lf 139652204838996) (lf 9740205152082650513412) (lf 9740205152082650513412)) (lf 97318524493969) (lf 5436448837) (lf 1007715)) (node (lf 810733704834072708) (lf 855784546461073558) (lf 14295916691) (lf 3293443)) (node (lf 12953329809) (lf 139101174472861) (lf 6107602973) (lf 3309887)) (node (lf 792726454291169416) (lf 55531042086981) (lf 59930430971973) (lf 1490998)))) (node (node (node (node (lf 9798992004) (lf 138548935098396) (lf 9798992004) (lf 9798992004)) (lf 7315365933) (lf 43435608825863) (lf 130857051930790)) (node (lf 13892722831) (lf 11289668611578937106450) (lf 6375989263) (lf 2056315)) (node (lf 12550643867) (lf 4228341811) (lf 47834326425623) (lf 3277079)) (node (lf 125906229469349) (lf 11732696719620923899950) (lf 69825498701903) (lf 3178833))) (node (node (node (lf 11074183301) (lf 139650057355316) (lf 11074183301) (lf 11074183301)) (lf 4228243495) (lf 44535120453701) (lf 16980484301)) (node (lf 5570207763) (lf 32988905898004) (lf 44535388905489) (lf 8389500989)) (node (lf 846764701413228692) (lf 33539064504349) (lf 119311441764553) (lf 3227941)) (node (lf 11745435815) (lf 17114325175) (lf 14967070935) (lf 3309923))) (node (node (node (lf 11208417415) (lf 139650862661696) (lf 11208417415) (lf 11208417415)) (lf 8781505959783715618958) (lf 972888033719779464) (lf 17114718415)) (node (lf 46731190509573) (lf 34088551858214) (lf 14027399313) (lf 140204511707358)) (node (lf 999903581216882830) (lf 95509714830349899516968988) (lf 1007707) (lf 3178801)) (node (lf 216195324652584968) (lf 7121298999747529801888) (lf 123709958062240) (lf 3162491))) (node (node (node (lf 92918464454789) (lf 138552827412566) (lf 92918464454789) (lf 92918464454789)) (lf 11879702673) (lf 893005) (lf 811059)) (node (lf 47832446984211) (lf 106115288719529) (lf 981902380739747986) (lf 3178761)) (node (lf 123705863938193) (lf 139100905906333) (lf 6510256157) (lf 3195205)) (node (lf 385069) (lf 11953940565911115702276) (lf 486445941139456036) (lf 1753174)))) (node (node (node (node (lf 4630585349) (lf 109962437656616) (lf 4630585349) (lf 4630585349)) (lf 15906250925) (lf 118211393167559) (lf 66527500509225)) (node (lf 927837190414786694) (lf 12550856883) (lf 16040730831) (lf 8523833403)) (node (lf 14698373275) (lf 12819341499) (lf 47834259308566) (lf 3195163)) (node (lf 125906229436549) (lf 140200686117051) (lf 12913288357932669026382) (lf 3277139))) (node (node (node (lf 1105927) (lf 117659958689846) (lf 1105927) (lf 1105927)) (lf 7449600047) (lf 360328107062231048) (lf 139104127590573)) (node (lf 3025491222364862709779) (lf 101716973625493) (lf 123709085573321) (lf 139105000063164)) (node (lf 10805797015) (lf 35738221977629) (lf 136903762043081) (lf 3162407)) (node (lf 100617059360903) (lf 35738356260913) (lf 17114587351) (lf 3342697))) (node (node (node (lf 1122313) (lf 125357748158536) (lf 1122313) (lf 1122313)) (lf 35737416622097) (lf 745549) (lf 16040960177)) (node (lf 10182981046450943836164) (lf 101717107957927) (lf 5839167571) (lf 1148555359906676926)) (node (lf 53330676293661) (lf 103916399665309) (lf 6376087579) (lf 3326259)) (node (lf 468400752277356552) (lf 869299194036617376) (lf 1859683) (lf 3309947))) (node (node (node (lf 900812293645844612) (lf 138553498501216) (lf 900812293645844612) (lf 900812293645844612)) (lf 12953460909) (lf 15906480325) (lf 2056403)) (node (lf 1252047979033059334) (lf 136902151184565) (lf 5704818709) (lf 3178765)) (node (lf 55528357437477) (lf 9298023808194401632412) (lf 8389304397) (lf 3342661)) (node (lf 1433773) (lf 117111478853765) (lf 130307497435301) (lf 2064508)))) (node (node (node (node (lf 4630814725) (lf 138549740404776) (lf 4630814725) (lf 4630814725)) (lf 12684992653) (lf 118210990497927) (lf 1941613)) (node (lf 6493974569610265067656) (lf 1482805) (lf 13893165199) (lf 16980598971)) (node (lf 4093878299) (lf 16845889723) (lf 119311441649815) (lf 3178785)) (node (lf 1368103) (lf 12953575599) (lf 15101321435) (lf 3293533))) (node (node (node (lf 2617434119) (lf 139650191573046) (lf 2617434119) (lf 2617434119)) (lf 12819243183) (lf 114912455614661) (lf 69826438094895)) (node (lf 12013756563) (lf 828761849185206420) (lf 14027448465) (lf 2089087)) (node (lf 14966595735) (lf 68723839311901) (lf 136904298930377) (lf 3309863)) (node (lf 819750800968704134) (lf 35738289143856) (lf 6510338081) (lf 3309933))) (node (node (node (lf 40134925950981) (lf 123159530176596) (lf 40134925950981) (lf 40134925950981)) (lf 35737416572945) (lf 1794253) (lf 130857723101360)) (node (lf 99516339626117) (lf 855785096552530086) (lf 5839151123) (lf 3219847)) (node (lf 1297089473536073756) (lf 106115557138589) (lf 6510305365) (lf 3309885)) (node (lf 101716705222823) (lf 55530505183301) (lf 57731139264549) (lf 139647641436176))) (node (node (node (lf 112710479126669) (lf 139654620758136) (lf 112710479126669) (lf 112710479126669)) (lf 12953460881) (lf 1695823) (lf 1728691)) (node (lf 12282159239) (lf 1116998273120780468) (lf 118761551708356) (lf 3244303)) (node (lf 55528894341157) (lf 69823350956091) (lf 12839366270349736509468) (lf 3293511)) (node (lf 1417261) (lf 125907840311429) (lf 1062975421309026468) (lf 100066027552796))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x37c0c983690585 0x221614882e09107 0x1452443c6910d8d 0xe840fe488989ae) (w 0x19a43634397872e 0x223623c80869117 0x7d41c481a1059d 0x1b8c39587470306)) (q (w 0x1c36c86e10db6 0x22461268096911f 0x1b3a449c67d0c11 0xc420248958cee) (w 0x1ad427f85010c52 0xb4244bc4e50d3a 0x167c23148998cd6 0x145244ec5a91137))) (q (q (w 0x36c007489f8ce2 0x228e33b85009143 0xa1416848a58d6a 0x22a634d86b4914f) (w 0x22ae08680d90255 0x22b62d084170a51 0x22be07283f70a05 0x46614c82970231)) (q (w 0x20aa39ec7c70e79 0x2132458c82d0c52 0x7f2459c87702d6 0x1fb21cac395073e) (w 0xe7e3fa87eb0a7a 0x1fd43f5853f0fe1 0x22de34d86b8916b 0x22e643a816b1095)))) (q (q (q (w 0x22a245dc4d70a25 0x213c42488bd8c52 0x22f440e48bf909a 0x1e1240fc821103e) (w 0xd8445b48c18fa6 0x1a6c1b586b89187 0x231e1d881fc918b 0x17c2464c3af05c9)) (q (w 0xebc17048cb8cda 0x1f8c17787e8919b 0x107429348cf8fce 0x1fa417d87f491a3) (w 0x19a436148d38fc6 0x1fa246bc51311ab 0x13fa46cc7e305ea 0x1a6c35b48db87e2))) (q (q (w 0x237e20f852891bb 0x1c5a470c3830d8d 0x1c2c07947178fa6 0x239613881fc91c7) (w 0x8c611a8231059d 0x1752473c3f10a0d 0xa1415648e98996 0x23b631486bc91d7)) (q (w 0x1e2a374c6e90e21 0x7d422d874b0f4a 0x23be0d882e28e23 0x23c606e82950579) (w 0x235a479c0dd001d 0xf42248c48b0922 0xdec17048d784f6 0x23de1b086b891eb))))) (q (q (q (q (w 0x1d360fa86ed0e99 0x17c247cc4e30a01 0xdb435c48fb8cde 0x23fe34f81fc91fb) (w 0x1c32480c37b0785 0x11cc228470d8f9a 0x1bb43894903889e 0x241610981fc8e27)) (q (w 0xaf2483c62f0d79 0x6ac172490986da 0xe9e1d381fc9217 0x1a1a486c56d0fed) (w 0x187c35e490f85f2 0x244e26b84f89223 0xb8a48ac6950d8d 0x1a742ae49178cfe))) (q (q (w 0x246e33884f89233 0x7aa3a5c74b03e9 0x9cc332491d836a 0x222c28a491f8c62) (w 0x242614889089243 0xaaa491c27b03d5 0x3944794925866e 0x249e14282aa91e7)) (q (w 0x24a63f282ed0fcd 0xb3a495c3830785 0xfd42fe492d8706 0x24c63528680925f) (w 0x24ce1f884c308a5 0x1a1249ac3450551 0x163428949378a7a 0x116c46087c29273)))) (q (q (q (w 0x74249ec6411277 0x19ac470493f82e6 0x250e2c6892d1283 0x1f844a2c3370789) (w 0xa040a6816102a2 0x198c32d8251042e 0x5642e14281876a 0x6e416c8280928f)) (q (w 0x24a43f382dd05e6 0x198a140c19f1286 0xb6412181bf03be 0xa0614087f90daa) (w 0x198a4a1c69b0d9d 0x70417881bf047a 0x1a0c14088d30fd2 0x252603087da8503))) (q (q (w 0x1d1c4a5c7cd0dc1 0xdac0fe494d800e 0x252c3c3494f86b2 0x1ac24a5c45b000e) (w 0x1b7c47149518c3e 0xaa236fc0070dba 0x1f343c348e3850a 0x255633385ee92a7)) (q (w 0x124c24d82810d0d 0x14c43f7842b093e 0x181402989370d0a 0x255e26b89388503) (w 0x17ea4acc1110ab9 0xa14167495b8c6a 0xd6c1b781fc92bb 0x52418e83b292bf)))))) (q (q (q (q (q (w 0x1bb437543b3829a 0x1bb614a80c28dd7 0xe944b0c21903f9 0xa4444282bf057a) (w 0x37c06c800e92c7 0x259e14b868092cb 0x25a61bd868f0d8d 0x7f24b5c17b03a1)) (q (w 0xe0c4ae496d852e 0x118c31c81fc92df 0x1af435c869d0d3e 0x102c49c497192be) (w 0xa043f684d712e7 0x25de2b687ec92eb 0x118a4bcc66b059d 0x1af434e897b8c5e))) (q (q (w 0x1f844bec36d11fa 0x1f944bb87f70ade 0x1fbc21182810fda 0x25c43f0497f92ea) (w 0x260619c83370fee 0x260e142819f1259 0x198c32e847509a5 0x8f42dd814d02ce)) (q (w 0xbec0df82450486 0x14c16289830fd2 0x147c20e84230c0a 0x25d43f786850a3a) (w 0x134e3fc897f0d0e 0x11d4231869d1219 0xf124c1c6630cba 0x1fb4302898304a2)))) (q (q (q (w 0xbc43f489810502 0x1a04211897f0372 0x1a1428d868705ae 0x25fe30189750fde) (w 0x25c4088810f0d4d 0x5440ab87e10296 0xb5c3f4868112fe 0x1f9c0dc82f105b2)) (q (w 0x146c28f851d09a6 0x108c30186850d0e 0xb5e3fc89750fde 0x5ec269c6150be1) (w 0x147e1c983d28a37 0x1b3a301c1630fc1 0x110c33149758b6e 0xa044bb497f8856))) (q (q (w 0x161445d87ee9303 0x1a6c34286cf0a3a 0x26043fb49838816 0xa043f682d71306) (w 0x18ac2fc42818c0a 0x124c319846285af 0x196a4c0c6630cba 0x1a124c1c663042e)) (q (w 0x1a124c2c6d50a3a 0x260c31d49878a62 0x77c0df49898cb6 0x110c4c1498b847a) (w 0x263e35181fc931b 0xe524c8c5af0a49 0xf641eb899386c6 0x18540e9499582c6))))) (q (q (q (q (w 0x1b8c3708006932f 0x90c11e83d48dc3 0x26661cd82e08dc7 0x197433184750c75) (w 0x2676087814a9337 0x1f2a4cfc4e91261 0xf8441949a18e9a 0x25b417049a39076)) (q (w 0xa4415d49a58372 0x26a60d781fc934f 0x7d24d5c37b0d89 0x6544d3494d929a) (w 0x5cc1ed85fc935b 0x26c633582aa935f 0x17b23a3c74703e9 0x1e1c22d49b38cce))) (q (q (w 0x26d61a881fc8f0f 0x26de1b4835703f9 0x26e635085b112b1 0xaf24ddc6290bf5) (w 0x2fc14e49bd8432 0xa761768884817f 0x1b1a4dfc6370bf5 0x1b6400349c18cd6)) (q (w 0x3b428c46d98db6 0x1a842d886d68db7 0x271614b83249387 0x145a4e3c69b0da1) (w 0x14f421549c989ae 0x19041bf89a09397 0x273636186c7046e 0x265a4e7c28505a5)))) (q (q (q (w 0x314280499782f6 0x274e29e868a93a3 0x275628b867105a5 0x25424ebc4010bf9) (w 0x43409749518672 0x1c563e8871493b3 0xb824edc6711271 0x12c44a349dd8506)) (q (w 0x277e2008506928f 0x20824f0c2510cbd 0x30a40cc8190b1a 0x1b5a4f1c0db021a) (w 0x261c4e549e58752 0x44409749cb8d0a 0xd1406882aa93cf 0x27ae271852493d3))) (q (q (w 0xc8e19183210d01 0x1e8a4f6c25f0789 0x1664460c45b1182 0xc6618c83728b33) (w 0x25a1b9c6a313c9 0x3b428b49e5848a 0x26d61ae89b493df 0xde24f8c21906ed)) (q (w 0x1a121bac37503f2 0x261436a849b12fe 0x14c4c581bf0486 0x1a844c0898e86f3) (w 0x27ce2d586ce92ff 0x262c1bc81af12fe 0xa043f880530c0a 0x1a144c6842a86f3))))))) (q (q (q (q (q (q (w 0x1b4436a898f0936 0xde40dc82d9130a 0xde6343860500a6 0xaba4bfc2ed0d0d) (w 0xde43fc498582e6 0x26362d285cc86f3 0x17ba4fac3db0a0d 0x27e615689f78cde)) (q (w 0x27ee33184750cb9 0x27f621184190a81 0xaea4ffc5350d11 0x85c35b86790426) (w 0x280e13683d69403 0x1a22502c08d0149 0x176c3054a078a76 0xe4c1cc81fc9413))) (q (q (w 0x283603e81349417 0x283e274859b0a45 0x284607e84eb0a4d 0x232e1f088cb09f1) (w 0x7f2509c0fd001d 0x7f21a9c35306c6 0x9dc1ec4a1584ee 0x1dbe3e9876e942f)) (q (w 0x7e4149819b0575 0x14402982e283f3 0x286e26584529433 0xd4a50ec5db0c11) (w 0x287e1eb83d90732 0x9b40fe83530a3d 0x26d228fca1f04ee 0xd7450b4a1f84da)))) (q (q (q (w 0x285e26085d486bb 0xf4c1ec82770729 0xaf418b89f09443 0x8f41eb49f1857e) (w 0xf6413a83949447 0x2341274a2587a6 0x28a633c82bc944f 0xf641c983991429)) (q (w 0x6e416f4a1587a6 0x28b608783249457 0x17c24f5c52d13d5 0x941614a2f87b6) (w 0x18f430340258046 0x28ce087812e9463 0x1ada51ac04f037d 0x8fc4824a378c52))) (q (q (w 0x28e6024860a920b 0xaf416182931209 0x19d43684a3b87b2 0x28fe1cb8a02947b) (w 0x198a520c6430d9d 0x1bac0034a438996 0x2916030843c8dd7 0x288e1cc8a2305bd)) (q (w 0x532523c1bd05c5 0x22c0524a49811a 0xe9e1d683a69497 0xb7a1d6c197057d) (w 0x90c1714a4d848e 0x7f4527c291110a 0x26f415f4a518d3e 0x294e2d18524937b))))) (q (q (q (q (w 0x53252ac31b0d01 0x295e1d582e5048a 0x258a52cc02b0269 0xe744424963949e) (w 0x29764c786d094b7 0x27a52fc4cb08a1 0xf5a530c0470096 0x280a531c16b072a)) (q (w 0xd941aa81fd0732 0x18ac1f985f89407 0xd941aa81fc94cb 0x28c62058a3094cf) (w 0x1b12534c5db0c0d 0x108452f4a6b8d22 0x20f419f87fe94bf 0x1b4c325898e94db))) (q (q (w 0x254c3b84a6f8daa 0x29ba4a9c3ed08b6 0x29c63218373118e 0x29ce35a86750bfd) (w 0x263c0fe83a90da5 0xd8451d83d294eb 0xac10d819a9477 0x1296252889094ef)) (q (w 0x2792446c02d1119 0x14cc45648918096 0x2fe19080be915b 0x2472190c2e914b5) (w 0xdac500491d80da 0x28060b38a2493cb 0x1a248c5930921 0x1b7400346e78dce)))) (q (q (q (w 0x1e37280068dbb 0x7d2372c74303e9 0x1d240fa47438e8a 0x1d163a8828e83eb) (w 0xa3a3a4c753051d 0x1d5c14747518eaa 0x1d4e3c1845a851f 0x116a3aac78508b5)) (q (w 0x1e2c22d47578f12 0x116e3c6845a8f07 0x13823c2c79509c1 0x1eb42ec44e18f2e) (w 0x1e2e3d885d88f13 0x17623c6c7ab0bb1 0x1ea42ec47958f5e 0x1e5e3ea86988bb3))) (q (q (w 0x1a623d4c7d90d31 0x1f3c34c47ab8fae 0x1cde3e887368d33 0x1b923bcc7d10ef1) (w 0x1f443a946e58fa2 0x17663e885d88ea7 0x1cb234cc7d10d31 0x1f4c3dd472d8fa6)) (q (w 0x1b763e986dc8f5b 0x1d523a1c7d30e85 0x1f4c3c647558fa6 0x1bc63e686f08f1b) (w 0x1cba381c7cd0e05 0x1f3439d472f8f9a 0x1dc63e687708e77 0x1d123bec7cd0ef9)))))) (q (q (q (q (q (w 0x1f343c247458f9a 0x1e263e687888f0b 0x1dca398c7c70e61 0x1f1c00347738f8e) (w 0x7d63e381f4800f 0x1bca3abc7c70ead 0x1e9438346f38f4a 0x1c6e3d2871a8e0f)) (q (w 0x1dd2393c7a50e4d 0x1e943bf47758f4a 0x1e4e3d287928eff 0x1b9a3cfc7a50f3d) (w 0x1e943c146e78f4a 0x1da63b587688f07 0x1c7239ac76b0e69 0x1dac3a0471d8ed6))) (q (q (w 0x1bd63b586f48e83 0x1d82384c76b0e11 0x1dac37d47618ed6 0x1ca63b587288df7) (w 0xb92147c76b051d 0x117c44b476b934a 0x1ebe0bd89f88f4b 0x1ec644a864908c5)) (q (w 0xaa23ddc17b0be9 0x118a3e3c17b11f6 0x139431787b10b4e 0x3a3d8c501114a) (w 0x141c27387cd87ee 0x184c42b47cf8a02 0xa1c4a647d18c2e 0x6cc30547d38512)))) (q (q (q (w 0x1a7c13983708fab 0x18a435e86b50cca 0x18ac263865a8faf 0x215e1d382e08fb3) (w 0x225626a83db0a05 0x1b8244bc6430cb9 0x145428c84df0822 0x26960c682be929b)) (q (w 0x184443e49f98522 0x6c40074a5b90ba 0x12f42e54917922e 0xf5a53dc5a714f3) (w 0xf6c28243998732 0x41453082e294fb 0x29fe31e86c494c3 0x2a0633a868f0c1e))) (q (q (w 0xa4c541c02f0575 0x8fc0fe81f983f2 0x28ec1ec83d313ca 0x28ee53b813493cb) (w 0x136626d84d91295 0xaaa26dc5850a55 0x85c47f4a859236 0x1b4a47fc6bd0d72)) (q (w 0xd844f24a878d36 0xbc10e819a93cb 0x1ae433c82bb057a 0x67c0e84a898d7a) (w 0xa4c0fc82bc9517 0x9d413581fc83f3 0x24562c4891484eb 0x149a058c0b1020d))))) (q (q (q (q (w 0xa4c5164a8d8cee 0x16bc2748958951f 0x3ec0614a918d3a 0x43414a80c389d6) (w 0x1c3874a9381b2 0x2a5e14682d0952b 0xa4417481031331 0x2a662f086729333)) (q (w 0x2a1a54dc0c509f1 0x7cc1c74a9d8b6e 0xe8c41f438d871a 0x1a7c35c438f8736) (w 0x2a860fa875c953f 0xe8c5434aa3869a 0x2a9e0198404954b 0x3942804aa988ee))) (q (q (w 0x2ab62d784629557 0xb4a557c1770bdd 0x1c40534ab1834a 0xe8c1ea4ab380f6) (w 0x2ade17482e0956b 0x101246fc10111bd 0x4d42828479005a 0x14bc2804ab981c6)) (q (w 0x19ca55ec0e31577 0x4040074abf8516 0x4145094ac181f6 0x8ac11686c49587) (w 0x8ac11686c8958b 0x2b2631e8660958f 0xb0c16082910605 0x2b360b18ab49597)))) (q (q (q (w 0x2b3e3a987b90c4d 0x2b3a235c20508d6 0x25e45624ad1840a 0x1d3a4bcc22b0452) (w 0x98e131874f8dca 0x1e3a569c01d0be9 0x1074291478f8ea6 0x2b5e102862695ab)) (q (w 0x741f586eb0eed 0xa4417482bc95b3 0x138c297852495b7 0x2b7e1d58a2695bb) (w 0x1d1a570c3af150d 0xb52571c30f0e8a 0xb3a572c22b0452 0x1d143394ae78456))) (q (q (w 0x178e2f1867295d3 0x2bae1b0835f101d 0x2202576c36115b5 0x190c3314aef8b6e) (w 0x2b4e0be8ad295e3 0x269a579c4ab0f0d 0x17d257ac2e906c2 0xb9a57bc46d08de)) (q (w 0x138c55d4af98206 0x2bee31883949577 0xb0457ec6790d71 0x2c063a687c095ff) (w 0x1a5c3634b0395ae 0x11bc2f64b0586fe 0x2c2632186d4960f 0x2c2e321841d0c0d)))))))) (q (q (q (q (q (q (q (w 0x17d2586c4e30a09 0x12143614b0f8c46 0x2c4e2c785c31623 0x2c5631182030d61) (w 0x2af258bc37f0781 0x1aac2f14abd89c6 0x2c664d986b08bc7 0x10ea55bc291156d)) (q (w 0xcc0074b1b8956 0x2c7e35785f4963b 0x2c5631189551629 0xbc35e86310335) (w 0x74a590caf515da 0x190c36b4b238036 0x138c29788d0964b 0x138c071850491a3))) (q (q (w 0x28ee51d8aca964f 0x1b5a594c1730be9 0x1f143204b2b8d1e 0x2cbe2c786c6965b) (w 0x250a598c6970d89 0x12fc0514b338c92 0x18f44d54b35811e 0x191421184a6966f)) (q (w 0x129e2da808f097e 0xf5259cc1070629 0xe8c0b18a6f04ee 0x1e0c3df86249677) (w 0x2cfe3e58640967b 0x2c5a5a0c69f1459 0x9643a54b17865a 0xe141e14b4384a6)))) (q (q (q (w 0x191c0dc8608968b 0x2d261b688b6968f 0x2d2e174839b07a1 0xe425a6c3910781) (w 0x19ec3034b4f8eca 0x2d4620e86430a56 0xf025a9c3810785 0x1b5a5aac32d06fa)) (q (w 0x4142934b578cea 0xe9c3694b59883e 0x1c425adc69b118a 0x1a7c35d4b5d960a) (w 0x25064a082d096bf 0x29725b0c39714dd 0x297613b826d072e 0x2d8e1af80e315b5))) (q (q (w 0xf525b2c7c90c81 0x27ea5b3c27f02ce 0x190c52e8b698c86 0x14bc2718ad496d7) (w 0x2db631e86c295ab 0x182c303824703f9 0x1ae431886750d3e 0x130c2314b6f8d7a)) (q (w 0x3742804b718972 0x250c1258a7496e7 0x221a462c8c5150e 0x191c3064b758706) (w 0x2de631886b696ef 0x752587c177161d 0x19d43044b7b8346 0x181a5bec6430d9e))))) (q (q (q (q (w 0x2e063678b7f8cea 0x2df65be86430502 0x2e0e2c785890f05 0x16243c34b858d8e) (w 0x12ac2e14b878b1e 0x2e2e1b689069713 0x1b5a466c1031199 0x9b40fe4b8d893a)) (q (w 0x15b441e4b8f84ee 0x2e4e20b84629723 0x2e561608a770255 0x148a5cbc4e3115d) (w 0x25025ccc4170b6a 0x91c0df49418706 0x112a5cdc60b0c0e 0x140a013c451004e))) (q (q (w 0x2a0c15e450381ba 0x107c08285289507 0x2e76275800e883f 0x1b425cfc6910d85) (w 0x9bc4c781fd0752 0x19244c44ba184f2 0x2e8e31788a89313 0x2e96137808d0145)) (q (w 0x2e9e32583b10da1 0xaf2515c3ab1455 0x198a5d4c0e3136e 0x19fc1604ba19742) (w 0x121c2e14bab94ee 0xf125d6c4ab086a 0x11dc2024baf867a 0x29401080a29763)))) (q (q (q (w 0x2ece321865e8043 0xb7a5dac25d0789 0xde43044bb78356 0x1ac21bcc6bf0c0e) (w 0x1ee43124bb98672 0x66a5dec6e51777 0x12dc2e94bbf87ea 0x25a5e1c5a91783)) (q (w 0x167c0a581490492 0x13bc340409788c2 0x2f1631486b48493 0x10aa501ca031429) (w 0x190c52e4a158926 0x28e60238a3894bb 0x17b25e3c62b0cc9 0x18c435e4bc98c3e))) (q (q (w 0xd741cb83d29797 0x2efe1fb8bbe979b 0x2f3e36c876d07d9 0x2f4615f89bd0335) (w 0x1aea5e9c07d014d 0x6542fd4bd58c6e 0xa043044bd78c5a 0x176c2fd42818c0e)) (q (w 0x2f6e2ed85f897b3 0x3a526c24b1499 0x2f7e07c8bdd81fe 0xa025dfcbbf0a0d) (w 0xfd427f4be18bb6 0x2efe29c8bbe97c7 0xafa47cc52d11f1 0xda44d64be5977e)))))) (q (q (q (q (q (w 0x4fc0a1812c935b 0x2f9e26585d28287 0x176c3404be98a66 0x2fb6348867297d7) (w 0x2fbe27f80310a01 0xb0c15e82951639 0x192c36a4bf18a0a 0x1b54126814c97e7)) (q (w 0x132c29985ca97eb 0x3841fb850697ef 0x2fee26885d097f3 0x193c5fec4190c0d) (w 0x30061868abe97ff 0x2fb2601c2850ce5 0x169c36a4c05850a 0x3444924c078c92))) (q (q (w 0x662605c2851813 0xd9c35e4c0d843a 0x30461b386b8981f 0x9a609c5f70a09) (w 0x1b5260ac41d0996 0x16e436a4c178b56 0x9ec5664c198c92 0x307634d8ba69837)) (q (w 0xf0260fc383077d 0x97c1e14c218706 0x30960b885d09847 0x1492529c10114a5) (w 0x14a2613c52300a2 0x14aa614c101084a 0x14d43424c2b8202 0x30be26385d4985b)))) (q (q (q (w 0xde2618c1650b9d 0xacc2fd4c338c86 0x101261bc6b7186b 0x2dd261cc6290c5e) (w 0x14bc46d4c3b8b1a 0x10942954c3d89c6 0x30fe1a282aa884b 0xf52620c4b908a5)) (q (w 0x310e36a88dd0cae 0x30fa622c5a511bd 0xd844764c3f850a 0x31260628912988f) (w 0x1402625c5a30b95 0x54c1e24c4d89ce 0x31463148b5e989f 0x2462629c5db0bf9))) (q (q (w 0x309c00749198b36 0x315e33b86b498ab 0x11cc23a8c5989fe 0x317620e860c98b7) (w 0x29a62fc38305a1 0x1a1a630c4c900fe 0xdb451b4c6385ee 0x12e43314c658d36)) (q (w 0x31a6326865c98cf 0xf02635c41908a1 0x19243314c6d82ae 0x2646274899098df) (w 0x17e2638c4e90a49 0x19ec606c5fd181a 0x31d60d981e898e7 0xb8a63bc62d0c01))))) (q (q (q (q (w 0x169c5994c798366 0x31ee39d81a89667 0x17ea63ec21b0331 0xebc1734c7f8c5a) (w 0x320e17582bc9903 0x112c01384770811 0x117425e8988990b 0x262644f82d288bb)) (q (w 0x263c4db83a9151d 0x9e41378a8f83fa 0x14942148b9c990f 0xa4c15d4b9d8a52) (w 0x9944724c89831e 0x191c134865c91cb 0x7aa645c6bd12be 0x116a646c1af04d2))) (q (q (w 0x32462378c8f8a9a 0x1c42649c6430c19 0x1a1264ac3870712 0xcc0cc4c978a76) (w 0x17ec2fc82191933 0x23b435a86751937 0xdb44004c9d8c52 0x32862ed87d4993f)) (q (w 0x2d7e0fe895f16bd 0x328e06580d30dd5 0x118a48cc4e91231 0x271a652c4b70982) (w 0xc5c0fe4ca7874e 0x32a635c86b50442 0x1b7a3e9c7d30555 0xabc1428289003e)))) (q (q (q (w 0x60a655c4f70556 0x1b9c39780f11562 0x145a656c74b0e8e 0x32be07882d30086) (w 0x2482658c4810825 0x134a490c3830b1a 0x163444444d387c2 0x32d626b86729967)) (q (w 0x23ba4d2c0e51349 0x14bc5cb48ef820a 0x63401181e8972f 0x7a61d582e48047) (w 0x145250ec1b91439 0x176c58548d591aa 0x32de33f82be9617 0x271a65cc195137d))) (q (q (w 0x61c0f24cbb8c86 0x32fe23b8402997b 0x3306348858d0d85 0x1ac2661c58d11c1) (w 0x6bc5bb4cc58c4a 0x331e321899a96ef 0xd4617a83511911 0x2f341ae8a3f1369)) (q (w 0x2f3624e842a947f 0xfd42824c898c12 0x322664487d49993 0xf52633c64918cd) (w 0x14fc3424ccb82da 0x333e1938910999b 0xd2c1f687730eb9 0x334633b85048ebb))))))) (q (q (q (q (q (q (w 0x17524fac0c513e9 0x1a543394495892a 0x132c29c85d499a7 0x1204334893899ab) (w 0xa5c5164cd79626 0x336e25485c299b3 0x199266ec0330805 0x241a66fc62f098e)) (q (w 0x1a9c3404ce186ce 0x2fe19180bf0222 0x1f3a353c5331889 0x80458a47cf8a72) (w 0x2f964de8be4962b 0x23aa5b9c4e716e5 0x15ac22d4c4582f6 0x19dc6094ce38abe))) (q (q (w 0xdb435c86bd15fe 0x19342314c1381c6 0x784223866319cb 0xcc23b819b080a) (w 0x140428282bd03fa 0x19e434f869d043a 0x23f457f86bd0cee 0x1faa0f0c0e306da)) (q (w 0x333c3dd44479292 0x19ca4a4c6110f8e 0xb243758ce78f16 0x1454443841101de) (w 0x6041564ce98a26 0x33b6179868699d7 0x29de53b81650269 0x1af2677c69d11f9)))) (q (q (q (w 0xbb43444cf188ee 0x174426585448d13 0xc2c1674cf38b9e 0x135453e4cf58612) (w 0x33e6289843519ef 0x33ee318836b0d79 0x33f626585390b95 0x132c29c81710ba9)) (q (w 0x3406309882099ff 0x340e3aa87a30b2d 0x1414682c4410a01 0xa341694d0791e6) (w 0x1c0406a4d0981de 0x120c21d4d0b8db2 0x612686c40d1176 0x96c25a4d0f8402))) (q (q (w 0x344e32886d69a23 0x342a24ac4950b9d 0x174268ac0ef01e2 0x14b427f4d17898e) (w 0x12dc2d385d09a33 0x13862a984e09a37 0x3d22a9c2911905 0x320e16882cf007e)) (q (w 0x1b0a507c41d141d 0x1b1268ec6950b22 0x1e0420948999132 0x16442c987109a3f) (w 0x348e30884349a43 0x170a692c67b0a09 0x12ac3884d2788d2 0x1fd429887ee9a53))))) (q (q (q (q (w 0x1b9c39f81a69a57 0x34be3ab879c9a5b 0x34c63418d2b0fd9 0x34ce2ed81b30c11) (w 0x34d610e82130cbd 0x1cca69bc6d90ddd 0x1b2269cc1830dce 0x16343644d3b8b26)) (q (w 0x196a69ec6730f2e 0x2d0a69fc62f0986 0x35061e083c506fa 0x350e255840d0869) (w 0x149627580fd0a49 0x4d26a2c6290cc9 0xab209dc1330276 0x31143f34d4782f6))) (q (q (w 0x1fd43f482f111a6 0x7ac039800e9a93 0x19e435a4d4b923a 0x88c11081349a9b) (w 0x35464d4860c9a9f 0x354e3a987990afd 0xaa4155801b1a71 0x88410b83d49a73)) (q (w 0x29ac119895c842f 0x15dc2b28c950e22 0x17d26aac3430662 0xf8430884f9054e) (w 0x164c20685129aaf 0x1044651878a9ab3 0x7dc0fd83709ab7 0x2d3e0fa8b4e9abb)))) (q (q (q (w 0x269a6afc17f0551 0x2ac6854d6185d6 0x162c2c387869ac7 0x359e11686409acb) (w 0xb9442b81ab12d9 0x35a61ee894a90af 0x14124d2c2eb1349 0x19bc28d4d6b81ca)) (q (w 0x1634443451b855a 0x35be024842a9adb 0x35c630480530c0d 0x35ce3c3877d0825) (w 0x252a615c4291855 0x35de0778d7581e2 0x347a6bcc16b0299 0x1d3459f4d1f8dd6))) (q (q (w 0xb9c20586da9af7 0x100a6bfc60f1afb 0x32642fc4d818062 0x1e243394d838bf6) (w 0x361e07785149b0b 0x3626028804d0765 0xb3a6c5c6df0a2d 0x14fc2154d8d9382)) (q (w 0x138c68c4d8f8a6a 0x36462718bee9a33 0x364e39c82070e85 0xb7a517ca2f0a09) (w 0x83c2f74d958522 0xce41df4d97840e 0xca419a874c9b33 0xcb419e87109b37)))))) (q (q (q (q (q (w 0x367e0bc81d69b3b 0x1926d0c0ed05cd 0x1cbc3a34d379a6e 0x369606586de9b47) (w 0x1cfa6d3c6910d61 0x5ec1544da98dce 0x5f41f285f09b57 0x36be1f084f89b5b)) (q (w 0xaaa6d8c02f0331 0xa1c1544db3864e 0x36de3738b429b6b 0x36e60bb825903ad) (w 0x278a3c7c78f0969 0x278e273829901f2 0x36ee0be83e90be1 0x26326dec37f1661))) (q (q (w 0xc24535498d8a66 0x1d1c0d286e09b7f 0x1a4c19886b09b83 0x37161ed89129b87) (w 0x4226e3c2ef07ad 0x1d0c39c43118622 0xdfc3a54dc9834e 0xe6c6e34dcb870a)) (q (w 0x373649d8d669b8f 0x75407880150dc1 0x116a6e7cd0903a2 0x3844ef4dd18912) (w 0x374e10082a893bf 0x10ea6eac3e10f8d 0x95c5a94dd780c2 0x376607886e096a7)))) (q (q (q (w 0xaa26edc1c312b9 0xefc6eec95d0386 0x2a546414ddf850a 0x5ec1f0851a952b) (w 0x320e0ac8c228a37 0x25726f0c0490a55 0x1b826f1c37b033e 0x10c0ea4de581a6)) (q (w 0x372a6f3c413007a 0x358a6f4c3c50676 0x135c44485130082 0x4c0be81d69bd7) (w 0x37be2d58ae09bdb 0xefa6f8cd730a2d 0x27226f9c3c30242 0x372c69d4df58072))) (q (q (w 0x37de1f689530eea 0x1d44187830b077d 0x2c1e1f38b069bf3 0x2e7a6fdc54f0ce5) (w 0x164c2898dfd8912 0x1d5c3ce85809bff 0x113426585429c03 0x11642c04e03889e)) (q (w 0x381e2d58bfa9c0b 0x190c2d583af0da9 0x382e1d78cba9c13 0x164c706cd671661) (w 0x38343a34e0f9b96 0x199c36247c58f8a 0x1f2c22d8d67160e 0x19bc58387549c1b))))) (q (q (q (q (w 0x1a5c32083150f86 0x1c743a681071662 0x1e1a583cd031c1a 0x144c69384810abe) (w 0x28ea706c4d70b86 0x159422d4a3b86da 0x2e863218ba09c23 0x1ac2709c1651475)) (q (w 0xd8464f4e158c46 0x1ffc1908800993f 0x22dc42743219022 0x20c46f7884e8fff) (w 0xc3c3a84e17908e 0x17440888ca49c33 0x32960b585ab0296 0x74c0eb82290351))) (q (q (w 0x2bd401780e89c37 0x164c70b4e1d95da 0x38861bd8a6a9c3f 0x2a22711c04303a5) (w 0x5c46794e2586c2 0x38a63cc85809c4f 0x1d460c281f10ea1 0x38ae35d868f0d85)) (q (w 0x33126a2c4cd1a89 0x1c443dc8e2d8d26 0x3202717c5650ea6 0x1a4c3584e318522) (w 0x7540f781a89c67 0x38d670d8d0f030a 0x116c71bc7411c35 0x1d4c7178e289c73)))) (q (q (q (w 0x38ee05883149c53 0x1b12716c32d1c59 0x1a6c4084e3d8706 0x38fe4768bc506da) (w 0x38d2720c7ab0ce5 0x1b7437387390e66 0x116c1ee8d1e9c87 0x16441c182d5034a)) (q (w 0x391626b8517090e 0x343e0e98d0f03a9 0x21ec0b183a31885 0x310e575880b10fa) (w 0x391e00b8433179d 0x29ca724c5ab19e5 0x37a41e14e4b8c52 0x2c14726cb431bd3))) (q (q (w 0x5ec19b82ae9c9f 0x2a86550834a9ca3 0xabc729c20f0c4d 0x2e7c24487109cab) (w 0x2cec1b18a6e9caf 0x164c2bb845a9677 0x12dc2314e598b22 0x18d434e8e5b8a8a)) (q (w 0xd9c35c85d10b9e 0x386a72ec171181e 0x8a472fc7430e72 0x398e0e981d71cc3) (w 0x399619a817f055d 0x1b1c364854f1ba1 0x399e3738dcb1ba3 0xf5447f86e305cd))))))))) (q (q (q (q (q (q (q (q (w 0x221c11b8e569cd3 0x6f46bf4e57973e 0x19cc06f85d7001e 0x59405480b31476) (w 0x18f43f386df0522 0x1b1c68e88e106f6 0x1fa43f887e10fee 0x144c02086830fca)) (q (w 0x1dfc5b24a3b8bba 0x159451d4b658826 0x222426b854f0ace 0x1a3c47e4a3b87d2) (w 0x1e643a984890d86 0x144c23687e10b02 0x36e46e54e6b8fee 0x54c0928065077e))) (q (q (w 0x1e0c37a8b431c9e 0x1ae2736cb0508b6 0xb9a737c6c30d1e 0x253c3f381b90522) (w 0x34ec1bd8e6f0706 0x1fdc7358e6d0912 0x144c020846d01da 0x13e41f083e91112)) (q (w 0xcf470a4e6b89ae 0x39ac3488e571c2b 0x144c3f287e9160a 0x39ae26b84f908da) (w 0x2e7c736c4891ae5 0x28ec7354e6f8082 0x1fda51dc4d709f2 0x1fe45a4c7e11692)))) (q (q (q (w 0x1f9a738c7e51cd7 0x30744a74e739bde 0x5947244e75916e 0x39d43fb857b0fc2) (w 0x1a0c3f287f10ff2 0x28ee51d850909e2 0x25ea724c4cb0895 0x1f9c0778d1f08fe)) (q (w 0x389435e869d05d2 0x1f943fb836111ee 0x144c44485dd0082 0x25ee1f083e909ae) (w 0x1f843fc83a31949 0x39bc73bc7eb0fe2 0x28ec4bd857b0aca 0x11b4289888901da))) (q (q (w 0x25ee26b84f907c2 0x19251dc4590825 0x16047278e3502a6 0x1cd437a879b1476) (w 0x1dd43b887370ef2 0x11b41f6876d0eee 0x1e2a37ac5130082 0x67c3398d0f0e6a)) (q (w 0x18f436f860f0166 0x38d23bcc54f1a3a 0x1d4c3c3872b0e76 0x10cc2ed87790f37) (w 0x102c23686f5081a 0x1bd63f985130082 0x2f3c2a78d0d0f0d 0x3bc47086e11c8e))))) (q (q (q (q (w 0x144c020846d0dea 0x1f6a37ac88909ae 0x75c128825f1a8a 0xf8c00b801f0fd6) (w 0x1fcc3f887f70dea 0x1d040d481d08deb 0x1224358845b0416 0x1a440f78259067a)) (q (w 0x159472b8b9f16ea 0x1042368b050dea 0x1bd644484d70a26 0x1fe43f988bd0fed) (w 0x190c59547798dea 0x17642d583af0ce6 0x3bc059876d0fce 0x2cae0208bcf07da))) (q (q (w 0x1d0437580ef1c69 0x1034219845b0e6a 0x118a595c0411656 0x2fec3158d458b3a) (w 0x13340b786651a36 0x75c128825f0fb6 0xf8c00b801f0fd6 0x15ec2b287e11656)) (q (w 0x222437a87f90ef2 0x135c27c846d0a26 0x38d2266c7f30fe2 0x1a444a9843319d2) (w 0x1bd622d87410e6a 0x122437a83e31ae5 0x311c3fb8565173e 0x135c289804108da)))) (q (q (q (w 0x1bd63f987e51112 0x5ac65285450b9d 0x15ec3f085ab0746 0x1bd43fc88c30fee) (w 0x1f943f884cd0fd2 0x3b428484f10d06 0x133626b84f91112 0x1bd633982cb1a1d)) (q (w 0x1e2c39587411c69 0x153c3cd47798bb2 0x390c05987790ce6 0x1ccc2a786f48f37) (w 0x22f441546f58f16 0x1e2a595c82d105e 0x1ba40794ca59c6e 0x1c441968e2899d3))) (q (q (w 0xcb47194d1b8aca 0x1eb471687429c53 0x96470d87390f5b 0x7c0eb81d30452) (w 0x252a716c46d002e 0x1bd271bc3e3081a 0xf8c71b86eb0dce 0x1040778e4709ae)) (q (w 0x25ec26646f588da 0x25ee3758e66899b 0x23f62b788fd0fc1 0x1b0a721c56d0fee) (w 0x157c721868f1cda 0x399e45b87f89c9f 0x1fdc3f0836d1c9e 0x135c28980410fca)))))) (q (q (q (q (q (w 0x393e2b7856d1112 0x1ffa63dcc7b0e8d 0x19ca3ffc84d193e 0xf847274e6d861a) (w 0xc0794e4f88da 0x39be67189530e26 0x1a3c36188e10912 0x157c020846d1c86)) (q (w 0x1bd43cd4e438fd2 0x135c1f1840d0866 0x1fe237ac04108da 0x1fdc3f08e4318ca) (w 0x15bc2b687e50fe6 0x222426b85130dea 0x74c1668d3a8f37 0x2f3c6b9801f0912))) (q (q (w 0x319602080ef1c8e 0x390e2af846d1cdd 0x2c823cdce4f0f35 0x2abc3a54b218bba) (w 0xe1c1c486670c3e 0x122469d86c31c56 0x3bc37586e719c6 0x1fdc5758b210fce)) (q (w 0x15bc2b680410fca 0x2abe44484d70a26 0x1f943fb88c30ff1 0x15b41f48aaf1187) (w 0xe6c3b54aaf8f36 0x1f9c17489ad01da 0x31943f287f30fc2 0x2abc37a88c30a26)))) (q (q (q (w 0x135c28988890f36 0x15bc2b6855f08da 0x133626b84f9099a 0x182a37ac8c30fd1) (w 0x25a41e9479b837a 0x282c17049698d72 0x2bfc30f8b28955f 0x15e44a54b218d7a)) (q (w 0x2c8a594c0cf0ace 0x31961668b238026 0x75a715c0cf0dbd 0x359a727c0130036) (w 0x37ac72782591342 0x363424482331652 0x10405583830d92 0x2c1444484d70a26))) (q (q (w 0x33a66748b429cdf 0x1b7c02080ab1c9e 0x2ac3f48b051cde 0x135c2898041099a) (w 0x353c3304e6f9112 0x2fec17386cd074e 0x1f6c14884d102de 0x1fc43fc87e70fc2)) (q (w 0x74c128825f033e 0x37ac009801b1c9e 0x38ac44480ed018a 0x135c28980410156) (w 0x5bc70346cd9112 0x1fc43fc87e10fb6 0x37ac727816f84be 0x1fdc73a87f89cf3))))) (q (q (q (q (w 0x39bc3f48e790af6 0x2c843f94e6f899a 0x38e273cc361188e 0x2e7c4438489059a) (w 0x1043fb85770aca 0x4c00d8e7903a6 0x133427b80c51bd6 0x144c14f8e6f1112)) (q (w 0x31473c4e7b89ae 0x39ec2bd87f709ee 0x39be14f84cd1cde 0x144c73cc0410dbd) (w 0x1a5432086ca9cf7 0x135c73d4e7d88b2 0x2bb43f34e7b9112 0x39fe12a874695db))) (q (q (w 0x3a060ba8335055d 0xabc0eb83b71381 0x3a0e00b801f055a 0xc9c742c8ed0fe5) (w 0xab4155817b1d0f 0x3a04741897b0512 0x144c02084f908da 0x25ee3f2888909ae)) (q (w 0x25ec6d2c0d31b49 0x222426b85130082 0xcd460f497b8fca 0x1b8437387471686) (w 0x34c74184f89d13 0x3bc4b781a11d12 0x1f943f48b0512f6 0x135c28980411cde)))) (q (q (q (w 0x80c157497b9112 0x1a5422d4e8382ea 0x3a2e10281d69d13 0x38dc0f983871cf9) (w 0x5d43e58bcf111e 0x3bc47586eb02f6 0x22242898041050a 0x39f626b84f908da)) (q (w 0x1b2c746c4890c81 0x1b2e0f983870d2e 0x1eba737ce6f0fc9 0x1f8272ac17b1caa) (w 0x23b471b83670ace 0x1f0472a87f307da 0x144c02086eb0eee 0x13e423686a91112))) (q (q (w 0x2bf47344e8f89ae 0xc9c1cd816b1cd3 0x3a4607682890556 0x5e41f48e87055d) (w 0x22243f38e911d1e 0x39f2743c4d709f2 0x3a1c73ec8eb02f2 0x5ec27b85f49d0f)) (q (w 0x187c1b388ed0fe6 0x3a1c06887e1181e 0x3a3e2198e1a9d0f 0x75c748c09d1a6d) (w 0x2522749c203041a 0x5d4447494987c2 0x3a1c4bd4e95850a 0xa2473d497b9cde))))))) (q (q (q (q (q (q (w 0x13e40bd83e9055a 0x5ec74a4e8789ae 0x25ee4bd87f09d2b 0x1fdc2b283311cad) (w 0x11b428982890556 0x386a72bc4d709f2 0x3a0c72f4e978e76 0x75c1438e5f8452)) (q (w 0x5e400b82ad03a6 0x13e444485130082 0x5d472b4e9989ae 0x3a6473d8289055a) (w 0x135c28980411b4a 0xe243a34e579112 0x1fdc74dc8870686 0x1f2c3658e950552))) (q (q (w 0x39f40698ca30dc2 0x39bc72b828501de 0x2224289804112f6 0x2ac715497b89ae) (w 0x1cf639e8e1a9c57 0x6c0798e578e1e 0x1047158deb0026 0x222405584d70a26)) (q (w 0x1042b78d629c57 0x39be44484d70a26 0x15ac36484891b99 0x393c0e9855f059a) (w 0x38ac73780130036 0x135c2898889099a 0xc243634dcd92f6 0x8cc3644e2b8d2e)))) (q (q (q (w 0x2b1c1a581d51b96 0x1e0c38887610866 0x15ac2af8ce31ae6 0x1d72737ce2b0ada) (w 0x39bc244840d1bee 0x39ec14482ab1c56 0x144c020817902ea 0x157c27c856f1112)) (q (w 0x135c2b68e870ad6 0xa2474c8e7a8ebb 0x1046d2875d055a 0x1d7644484d70a26) (w 0xb341a5820303a1 0x6847464df78706 0x3a6c6fb895d0d92 0x1d6c3658e950552))) (q (q (w 0x34c65186e10f96 0x1d7414280ef1cfa 0x144c0208dcd0ade 0x1b2e4bd888909ae) (w 0x1d6e41f88bd1345 0x1d6c7258e0b10f9 0x190c534475b87b6 0x21cc6f7887c8ebb)) (q (w 0x131c231497b9076 0x1b7a6e6c4bd1347 0x75a6fbc04102f2 0xa1c73c801719d2) (w 0x33a60208df7055a 0x38dc2b2875b0fed 0x5e40bd8bcf085a 0x189a3adc46d02e6))))) (q (q (q (q (w 0x2f3c3d78d970d5e 0x1b743e087391d1e 0x10427c846d0dd6 0xabc44484d70a26) (w 0x75a6fbc2ad0cde 0x37dc00b81d31cbe 0x13e43ad82ad050e 0x222426b85130082)) (q (w 0x1dcc20683ec8eb7 0x16043cc879d0ea6 0x1e0c3ca4df788da 0x1db2737c40d1cbf) (w 0x39bc73dc3ed0bb2 0x11b46fb86ad0ce6 0x159473387f69cfb 0x399e19384d71cfa))) (q (q (w 0x103473787831c81 0x3a1e3ca86729c83 0xfb43b687750d32 0x15ec2b3832f1c82) (w 0xab4155817b1cce 0x11b43ad80030512 0x133426b851309f2 0x394c3e346998d96)) (q (w 0x15dc2b287868eb7 0x96e12d8e7e9ccf 0x96c1148d3703a5 0x36d212dc6e10e8e) (w 0x11547024db58662 0x39fe74881d49c0b 0x1f1c68f86af1c09 0x34c06884f70f76)))) (q (q (q (w 0x1a62746cca30f42 0x135c28980411b4a 0x2ac36f4e919112 0x3a6e28980411d33) (w 0x1f9274ec88909ae 0x3a4434c86cb0d9a 0x116c3a081a88d9b 0x159473b8e9f881a)) (q (w 0x8a43f48e710aee 0x4c00d8e4f03a6 0x1a643658e9d019e 0x135c289804101da) (w 0x1a663668e911112 0x11b471b87951bf5 0xa1447584f902f6 0x71421e46cd89ae))) (q (q (w 0x6843a34dfb92ba 0x2f3a74ec1d11d23 0x1ea2750c4f908da 0x23aa751c54f061a) (w 0x3a82752c0d302f2 0x1b9c26b8c450d9a 0x2d0c74e46cd9d4a 0xa1415483350652)) (q (w 0x11a41898dfa9d4f 0x13dc2a785810f52 0xaa22a7c0d10f42 0x399c142854f1d46) (w 0x135c1428d5b0ce6 0x2bdc729454f881a 0xf846ea87bb1cce 0x1f04206854f02f6)))))) (q (q (q (q (q (w 0x1b3475286e10dd6 0x38122a7c0ef01e2 0x2226adc6eb0f42 0x356c68f4235846a) (w 0xe043a34dfb81a2 0x97c33983bf0626 0x5d46a0815d0f2a 0x1c8c1428ea70672)) (q (w 0x1a4c7488e7e9ca7 0x1154245867300f2 0x1b9c68f8cb10f2a 0x1b8437c86eb0f02) (w 0x32c63708e6688ab 0x1a4c4ae822b0e8d 0x1e5422a86730386 0x1b8426b828502ea))) (q (q (w 0x1152748c0d10dce 0xaa4198834304b6 0xa14729815f1d22 0x1b8439186e709ae) (w 0x153c6fd8e8d01a2 0x3c40778ea50d9a 0x21f42d58a7088ab 0x48c6a086f48a9f)) (q (w 0x13346f586e7024e 0x135c28986cb08aa 0x1a6444480ef01e2 0x11542668deb0af6) (w 0x1a6444484d70a26 0x33c73846f58d96 0x144c22a84cd0dea 0x135c34c86cb1112)))) (q (q (q (w 0x1a4c688874c9bf7 0x116c3aa86730f22 0x37ec73385650f12 0x393c206843d08d2) (w 0x74c16581a1003a 0x133437a801b0026 0x2224365851308aa 0x1fa2688c4d70d32)) (q (w 0x34440b7c16f1cee 0x1bd472780cf01da 0x22242898455099a 0x344626b86990d96) (w 0xc5425a825f069d 0x1efc2a887610f26 0x189c581846b0f82 0x1c7471d446b840a))) (q (q (w 0x159470886af0e22 0x814206843d08d6 0x2b4c57b866702de 0xb341658d111b76) (w 0x393c06781d30342 0x1bd4009801d0036 0x3b42898455099a 0x1b2c26b86991112)) (q (w 0x390473682aa82df 0x135c7378e370512 0x338c65184f908ab 0x103426b855f0ad6) (w 0x2224289804108d7 0x34f22a8c56d09ae 0x1dcc19483b90bb2 0xfb415585c30eda))))) (q (q (q (q (w 0xc14484810912 0x144c0208ce91c86 0x15ac2af888909ae 0x3bc36645d989ee) (w 0x144c44485d90082 0x176627b855109ae 0x1a665e78e471b3d 0x1d841a5830d1d0d)) (q (w 0xab43bb877502ea 0xc14483ed0556 0x74c1438e608d9b 0x5e47528e83055a) (w 0x1b345e78e470d32 0x1042b784f70bb2 0x154444484d70a26 0xb341df45d98ad6))) (q (q (w 0x34dc75381d5054e 0x1b8470681590dbe 0x10405580d30dce 0x1a6644484d70a26) (w 0xeec1548ddb0dbd 0x2d0c70682870652 0x2ac06986e70dc2 0x1a6426b85130082)) (q (w 0x176427c85511112 0x56c2e143bb89ae 0x257403c81c50136 0x3a8c18981f10552) (w 0x3a6414286730f52 0x1b9c240848b0f2a 0x2ac37087230df2 0x3772245c5130082)))) (q (q (q (w 0x19cc3d48ea30626 0x122c3ca8e99050a 0x328c37383bb19c6 0x176427c80ab01a6) (w 0x1042b7855f0ad6 0x5bc44484d70a26 0xc4e0b7856d0d96 0x15b43658e6b1655)) (q (w 0xc4e189816f0ade 0xeee59588f7117d 0x3952190c3210ff9 0xfa414486eb0f82) (w 0xab42b5856d0917 0x1eea2a8c17b09f2 0x1f042b584f70eb6 0x222402085511946))) (q (q (w 0x21a2a8c4d70a26 0xe8c65d45d98012 0xc4c2a8816e8d33 0x170a2a8c16f0ada) (w 0x2c418a834f077a 0x1cdc3b081a9059a 0x12043dc87c10e2a 0x1045688ad71606)) (q (w 0x19bc33382050452 0x37b46dd8ad303a6 0x15bc6f580130036 0xc4c0b7855f0ad6) (w 0x144c4448551099a 0x2c60b7856d09ae 0x11520b7c2871685 0x2b8441d42298822)))))))) (q (q (q (q (q (q (q (w 0x26145394313917a 0xd3e31488ed064e 0x11561ee84111c6d 0x388a266c4a91489) (w 0x2b843f34551807a 0xe40e946cb8b0a 0x1b2e36587f68d9b 0xfc36646f58162)) (q (w 0x1fe22a8c5510a2e 0x5bc1df46cd8dea 0x1e742c083371812 0x11b43c187571b96) (w 0x5720b7c4f91d02 0x372c1df83c104be 0x33ca37ac175054e 0x1a0c3f887e102ca))) (q (q (w 0x1be62c2850909e2 0x164c0b7873781a2 0x1b34058858d0b22 0x2bdc22d416f89ae) (w 0x1dce1a787f28eb7 0x1fe43fb85850625 0xf6c3b987f68627 0x18a4607477389f2)) (q (w 0x21cc42388090f27 0x1f8472e87f28f3b 0x1424278879d0fd2 0x16343b987f701a2) (w 0x1dce2c284d70626 0x13e41568af70915 0x164c3ad448b82f6 0x122c65186cd0b22)))) (q (q (q (w 0x5bc3b9817b0aa2 0x5be05884d70d06 0x2a1a015c02b18f9 0x17421d448b873a) (w 0x324414486ea8d9b 0x13e43d782ad07d2 0x121c6c5475b82f6 0x1d6c1f482890ee7)) (q (w 0x5ec26b84f9055a 0x145c07786d88eb7 0x11b42c08df70f32 0x1e7607780b68f33) (w 0x1b9c74a87971d0d 0xcbc08f879d000e 0xaac2a68caf1d4a 0x1e5e47584d7050a))) (q (q (w 0x1b8411480ef0a2d 0x162c2c68d6512a6 0x153423687970f32 0xa146578ea509f2) (w 0x356c2cb422989ae 0x1bd42aa87978f4e 0x344753878b0ce6 0x1c7c37086e71946)) (q (w 0x32bc11480cb0db2 0x155675284d7050a 0x1e5c22c8457191d 0x115e0658ca301a2) (w 0x223c1c386970629 0x1bd61428175054e 0xd2c0f780891d25 0x2263c58673061a))))) (q (q (q (q (w 0xf7423386f50552 0x16442c9810708b6 0x135c142815f08ae 0x1d6438f8ca301a2) (w 0x1bf400387190db2 0x1e5a186c0cb0dba 0xf760658ca301a2 0x115e16886c119cd)) (q (w 0x115c28884350111 0x57c08386f50552 0x1604702846907ba 0x3442aa830d0a9a) (w 0x1d6438f8ca30f42 0x1bf400387190db2 0x2c411480cb0dba 0x135c1428caf1d4a))) (q (q (w 0x190c368408982de 0xc362c58ce2820f 0x2c41148ca30112 0x5bc26b8285195e) (w 0x2bdc2a685808113 0x328c3d080d102f6 0x5ec4758ca3061a 0x5bc1428caf0112)) (q (w 0x2eea044c0b109ae 0xabc0bc8e810db2 0x2dea0b7c2ab0512 0x1e0c388805d1686) (w 0x94c372422992a6 0xfc31281d50f72 0x8a424385170072 0x19ac14386b102de)))) (q (q (q (w 0x3a0415782ab02f2 0x38dc6c5416f8672 0x8a626b8289179e 0x7360e681c50475) (w 0x734186c43b1cf5 0x1e2c3b4874d071a 0x120c247848d0b26 0x1ab473e86731cbe)) (q (w 0xab415581750662 0x5bc2b6857b0452 0x135c27c854d0aee 0x75412a84b482df) (w 0x1743c881a30876 0x254c3aa87110822 0x1dd43df8cc4839b 0x145c01c843b07da))) (q (q (w 0xa840e684870906 0x15440ba866b050e 0x120c01c830c8453 0x39f40e686730a2e) (w 0x8a415583310d5a 0x15ec0b7855102ea 0x13e42a685770ada 0xd0c731416f89ae)) (q (w 0x5c15682af050e 0x13e40b7800102f2 0x1dcc733416f89ae 0x34c26b85510dc2) (w 0x5bc15281cd8196 0x176c32186088453 0x1fa41c786d284ab 0x121c07985168543)))))) (q (q (q (q (q (w 0x1c22d870f061b 0x32c06984d71946 0x104402e8438800f 0x15dc1298e2e871b) (w 0xefc6e5859687bb 0x1e0c3aa87a307ba 0xf762bb854d0ada 0x1c9c3b2815d1699)) (q (w 0x1ef2233c74b03ea 0x19cc2aac6250f12 0x94c23386931c66 0xe401f81d504be) (w 0xf7424385930a2e 0xf762bb856d09ae 0x1e8c2cb86911989 0x15b43c187550f7e))) (q (q (w 0x1ac22c0c5770a9a 0xa822aac6730aaa 0x164c3fc85550d1e 0xa9c00383dd0b02) (w 0x15342bb81cd02ea 0x2c42c2816f0452 0x1e26b80890af6 0x5ec2a881cd0eb5)) (q (w 0x22405884d7000e 0x5be375878a800f 0x39f4339851701de 0x1534155856d0d5a) (w 0x32bc752857b09f2 0x39fa0e6c4d7050a 0x32b40d0895d0456 0x1bdc142817500f2)))) (q (q (q (w 0x1ab415442298db2 0x1e2c33986930452 0x123c21a8e5302be 0x15dc73384870906) (w 0x328c2bd856d09ee 0x1b6438f86e10dce 0xa1465781cd0196 0x2240588ea509ae)) (q (w 0x8ac4ae41cd800e 0x1b9c3a581a112d6 0xaa406583310686 0x32bc0e6817b11d6) (w 0x22400382851d4a 0x10cc71a400789ae 0xfb437580b30a2e 0x73667987f08113))) (q (q (w 0x22400f80171c71 0x116c399873f0eda 0x11b42a687830ea6 0x1cf2114c4d709f2) (w 0x1b7c387801f002e 0x121c28b80b301e6 0x8a626b84f90452 0x1b32150c7330ea1)) (q (w 0x1e0c1f684870906 0x42a882a10eea 0x15342368229000a 0x1c05884d709f2) (w 0x25ec45e87f88453 0x1a7c4b042a18fee 0x1af435a8a731aba 0x29ca1eec82b1162))))) (q (q (q (q (w 0x160647686290566 0x5cc5288e8f13dd 0x18a467d8bc514e6 0x1f9c1ed858107b6) (w 0xed41ed83dd0fe6 0x54c6f443dd8236 0xf744a9458184be 0x11b43c1873f1c02)) (q (w 0x7c00b8e1a87bb 0x1c1ee45978e7e 0x164c26b87830b2e 0xa843fb846d0162) (w 0x135c27c80b10a9a 0xfb43ba87328543 0xe401f843b1a1e 0x424384830a2e))) (q (q (w 0x343c01f851687bb 0x254c399841100ba 0xf7600083dd0f06 0x20c22cbce1d0fd1) (w 0x1f942cb883b188e 0x46c27886eb0152 0x11b41ee845b1c02 0x2a626b84f90a9a)) (q (w 0x1f94339868f11ed 0x7c00b8ca50fd2 0x153423683dd0152 0xa843fb84d709f2) (w 0x13e42a6846d07ba 0x135c05880070452 0x1fdc4618e1e8153 0xf7415080a90b26)))) (q (q (q (w 0x135c27c854d08da 0xc4a054c0070162 0x2c405482298b1a 0x2f1433a85f88153) (w 0xc4e3f982a18c52 0x1f6a2cbc0c91651 0x5a419383c504be 0x1fcc67988ed02a2)) (q (w 0x1fc428484f10d06 0x2bb43f446cd8b0a 0x1fdc06286cd0fca 0x2a605480070162) (w 0x1b364178ae11045 0x2a605882290151 0x153a114c6c10ce5 0x1ae435a8221178a))) (q (q (w 0x2f14439454f8d36 0x21f22a7c69b0a9e 0x2a5a37ac54f0542 0x383c5a146f781de) (w 0x7c00b81d704b2 0x1e0c22d87c90dd6 0xe0c37b859307ba 0x1bda37ec3db0dea)) (q (w 0x2122114c28d0452 0x1c3e47b86b50c52 0x74c20982cb0a2d 0x1bac00f83e3002e) (w 0x135c3ca82290ce6 0x5c0e9471f8b26 0x1cf668486eb003e 0x1dec38f868f0e1d))))))) (q (q (q (q (q (q (w 0xf743c1875508b6 0x1bf437a859309ae 0x11b41ed854d0fca 0x1bd63fb84d709f2) (w 0x95237ec0130879 0xf46874751833e 0x145a3adc1a50eb3 0x1b7407881a50eb2)) (q (w 0x2e9c53a47598e5a 0x153e2a787f88ecb 0x391416a81a50dd5 0x1d0a3b4c3830dee) (w 0x342c3e18e4f04b2 0x6940d085970c82 0xb4416a88990516 0x48c1e047738706))) (q (q (w 0x5741e04127824e 0x1a5c0fa8aa30e4a 0xb2c3e287890ce6 0x74c129825904be) (w 0x3454009801b1c9e 0xe0c37b8773024e 0x1c9637a84d70b26 0x2a4392854f0fed)) (q (w 0x250a2a7c0b1000e 0x1a6c1dd47258c86 0x1c354854f0ff2 0x11a437e43bb8382) (w 0x2ca464f8e848dfb 0x145c05580f10fca 0x164c00386f50a9e 0x1aa405480b10776)))) (q (q (q (w 0x342a3cbc4d70382 0xe342cb8e010dfa 0x19cc16388988dfb 0x1e343e4868f0c82) (w 0x2b943bd877f0e1e 0x6c727841303a6 0x1d1a387c0010026 0xa2c3978ae50402)) (q (w 0x32bc2a8875b1bce 0x1c3c3ac8d1f0ef6 0xeec2c985910dfa 0x153c3cb851109ae) (w 0x1c35480a90dea 0x84237ec1c10162 0x104c21e81c9038a 0x1d843a6877f0692))) (q (q (w 0x1e54238846f08d2 0x380422b81a1070e 0x2b468486f70452 0x153c37e80050192) (w 0x164c2c880070dea 0x135c35480a90776 0x70405887970a22 0x13dc0e080070fca)) (q (w 0x1aa400380a90dea 0x20ba064c1c10162 0x310a0e4c825154a 0x84635487ff1c7e) (w 0xd266848b2301a9 0x1c2b782110391 0x2c4064858d0b0a 0xb1c33942118382))))) (q (q (q (q (w 0x30045a187ab0786 0x1e546a083490777 0x15ac67187830e12 0x1c26b856f0b7e) (w 0x163410885870b16 0x2c435480a90192 0xeec39e44578382 0x1e0c1ee87951a82)) (q (w 0x13e42df856b19c6 0x2a400384d708ae 0x161c2c6858b0d52 0x32410881c10162) (w 0xfc01c8d0e8193 0x104c28b42118a2e 0x115e17487e68777 0x1d4c39884870421))) (q (q (w 0x406a87010e0a 0x2fb46814211800a 0x2b42438d731cde 0x1bd674c8d0b0a2e) (w 0x1cfc3aa86e90619 0x4c00d8e1b0e72 0xc3610886f50006 0xb1c7278d670d89)) (q (w 0x1f2411486731a16 0xd243c18789034a 0x15ec2bb8e670e12 0x1c26b8e590d22) (w 0x8a60e080b10a9a 0x1fc2163c693157d 0xd7c56d46f582d6 0x1f943f487e70fc2)))) (q (q (q (w 0x3140e080070af6 0x1c163be871e8dfb 0x1fc43f081710399 0x1614341850909e2) (w 0x15b43f481c10162 0x3243fb870f8af6 0x1cc607f82e48e3f 0x399c3c183dd0e09)) (q (w 0x164400384d71cb2 0x1a440e080b10b26 0x121c68147058aee 0x135c6b1875b8a2e) (w 0x2c42a6856d000e 0x1c2a3cbc5770382 0x121c28b80f30f5a 0x393c12982591a36))) (q (q (w 0x15dc10887970006 0x1c05884d70a9a 0x15ec2b6871f0382 0x135c68a875a8423) (w 0x15ec108856d000e 0x15dc0e080b10a9a 0x1ab46c287468e17 0x1c9c5a14797865a)) (q (w 0x15541e0869302ba 0xb2e16582cd0f2e 0x97c68d84870a2e 0x393c591825304b2) (w 0x135c2bd85770e16 0x15b438f81c10162 0x15dc18642118422 0x1c2c8856d0af6)))))) (q (q (q (q (q (w 0x704058821109ae 0x2c410885930452 0x5741e142118382 0xfb40e88061045e) (w 0x1cd43948775030a 0x1e5c3c5879504a6 0x1ab4339833d0ef2 0x121c28b86df0166)) (q (w 0x119a114c3dd1a06 0xfb2186c25304be 0x1c9c3ba815d00c2 0x7440ea81850e66) (w 0x6141178c7a830b 0x1a4c18683bf078a 0x375c0ae41858aaa 0x1d9c3b7872707da))) (q (q (w 0xefc1e283910ec6 0x6140f881ef04b2 0x120c28b86df0166 0x8a41ee8d03090e) (w 0x2c42a684f9000e 0x8442bb857b0ada 0x6160e0871f09ae 0x15dc27c83dd1c59)) (q (w 0x1c38f82110a9a 0x8a626b81c10162 0x19ca1c8c06102b9 0x1dc404484679cbe) (w 0x39643c387350e82 0x8a40c285930d22 0x153427c800707ba 0x135c10885770162)))) (q (q (q (w 0xe043a540898382 0x35041e1833d030b 0x184163815d1686 0x1b9c68687210f2a) (w 0xf742bd8ea10eb2 0x121c28b80ef000e 0x153427c87051a06 0x2c410885770ada)) (q (w 0x22426b81c10e3e 0x96412f82ca8453 0x5c0eb81d304a6 0x121c28b8229003e) (w 0x153427c87051a06 0x135c2bb857b0ada 0x2c4108871f0112 0x15bc2a740898382))) (q (q (w 0x84638f81c10112 0x21ea114c40b0eb9 0x1cf2165c8810ea2 0xb2c1a484f907ba) (w 0x8442b58ce30e12 0x153c2c5858d0b0e 0x32438f80890152 0x70400380b109ae)) (q (w 0x75401c85168113 0x3262a68d028153 0x29aa108c0ab0eb5 0x744165c233045e) (w 0x386a1eec691158a 0x35400080130036 0x15563558a988a9f 0xe3c37a835f07a5))))) (q (q (q (q (w 0xc843f287e908ae 0x324243851701da 0x15ec26b85770162 0xc860e080070ada) (w 0x2c546b38dbf0e95 0x17941ee81a903a2 0x2cc2aa86730d62 0x1a440028d730a2e)) (q (w 0xa3a1c7c7830f92 0x17ac33986b10616 0xe3c37585510bca 0x164c3488e590e82) (w 0x13e41f483e10642 0x135c2a685770dfa 0x2240e080070162 0x121c0d180a8851f))) (q (q (w 0x1c1c3a986e51686 0x2a606a8d0b0e02 0x68e3fc8e310fcd 0x20bc64086431125) (w 0x7440cf81a31046 0x3a5a190cb430347 0x94c12f874700ca 0xcf419086f30346)) (q (w 0x17bc33386b1065a 0x732032c3e107d2 0x1ab418683c502a2 0x5dc2f286730d26) (w 0x3b4059855500ca 0x1406484870a2e 0x1a0c26b850909e2 0x15dc0588585000e)))) (q (q (w 0x224147856d0382 0x326719830c80cb 0xcb43568ae90e8d 0x17942f582530192) (w 0xe42a88db903aa 0x121c28b86df007e 0x135c1f480651a06 0x15b40448577000e)) (w 0x704058828f0a9a 0xefc1178e9e80cb 0x153410840c983a2 0x347))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,50779349004302458756177961),(16,7674638256168252850309),(17,6789217063577542893701),(18,846777897163235461),(19,972891882211819653),(21,98967322140813),(50,20937876534425806245526274220520448028),(68,4464580495180378578985),(75,68010157747887788702957702),(84,637589240661766444222724122055189644519715933474674327556),(88,50779349004306307181355049),(95,628949710622483078592865738907),(97,968371786755506323),(100,9500764294615695681603570705433944551884495028230),(131,17114808510),(140,981885336094474395),(147,35738288889877),(157,1004406081533935756),(161,1004389038701052044),(183,450414389770633220),(194,14905261980171605827628),(209,311989907624859812632245477395),(228,9335052399378812108852),(230,9150584977339186413664),(240,1139536064345972893),(244,828762948495523990),(250,220455974060076),(252,8412562077158187901096),(267,1067459227310989472),(276,17114636359),(280,30239925592079),(282,1216014784571498502),(292,75566202636138020875944082),(298,17114636454),(301,17281424422311224789912552945005674500),(305,2361444477154332344336),(314,106115355779217),(320,136905171419233),(327,309521583664703038490023477289),(334,1121500773102297238),(336,16980418756),(355,563003834994483255),(357,69827377356839),(363,125909249663172),(392,1270064577169817627),(393,16980148324),(396,9298023808193998979227),(401,124258908332187),(420,5598202568432198348782636135317525),(423,1139536612959887380),(424,1031430430090764457),(425,106115557081245),(430,869295895300382880),(441,140203706269883),(442,1135012671898681500),(444,140204444598498),(454,3837314620635906121735),(456,87046201115900767813992457),(458,12953575596),(459,140200686117036),(460,7121271975400449630368),(463,119305065365576),(467,140200551833772),(470,8449437547608159715461),(473,628940642424331266672850813070),(477,98530664401399158430416902),(494,4686036001853406519332),(527,8191327264457543311495),(530,8191322758109539254407),(547,109960826789897),(554,27204041057644087159070738),(555,106115288703030),(557,224306412503116),(558,1148556458747240655),(563,36875927252429983414059058),(565,20937856200020605323685555326614413318),(581,1148557008100139191),(584,69824827482127),(586,123709555335328),(594,131401304367238),(595,14430101649),(614,7711207437308577259537),(617,3726683702386955198500),(620,3136320334185749331972),(621,968389381894357087),(624,14757823148216879308818),(641,7969952822025031950483),(653,3726625148993387438100),(655,869295895434494109),(658,999917878961954963),(679,5963711797809340427102277859450898),(680,3837314625581896466439),(681,846777347407683732),(682,4612176966317611982898),(704,14905541204446873362449),(715,382848851226304518),(716,4649007398023202455628),(748,918828891648401543),(753,4612176966317611827237),(769,12953329692),(836,136903694672053),(844,17114833089),(851,123709488177287),(869,140196054818870),(870,9335052399378812026932),(876,213856219611140),(877,83019436843078),(878,216055242866692),(879,243207025469734916),(880,218254266122244),(881,869298093920936096),(882,213858904293420),(883,222652312633348),(884,3318039),(885,224851335888900),(886,7748447747163028619411),(888,3252489),(890,12953329760),(891,47832917008403),(892,4464544463634580545564),(893,3350797),(897,3252501),(899,3318037),(900,3350805),(902,3252503),(903,37783396443445195128176681),(904,3320765255823988736044),(905,3350807),(906,3186971),(907,3219739),(909,3318043),(910,3350811),(914,17114833118),(915,3318049),(916,3350817),(918,3219749),(919,3252517),(920,855785096552431751),(922,3350821),(923,36573548246094483829465109),(925,3252519),(928,3350823),(929,216057927548972),(930,14646976032994075500562),(931,217707194990636),(932,14757656497436332810258),(933,222105241501740),(934,224854020571180),(935,167679415926828),(936,17114636327),(937,213861052039244),(938,216060075294796),(939,220458121805900),(941,311989907624873326180309762070),(942,17114636486),(944,3350845),(946,140204511576236),(948,21103421477425145446304637160251375620),(949,855785096552480918),(953,172880724083979897949336500221076746444818),(954,3318085),(958,3252551),(959,3318087),(961,222657145061452),(962,14647120165776485146642),(963,217709342736460),(964,26643038307),(965,27381235811),(966,26374602851),(967,3542180230654153293840),(969,139103590424733),(970,27112800355),(973,124258102993031),(974,26297162090371741957390355),(975,3318109),(978,1139531116745236680),(980,15053110685878018850874),(983,3984965149811403989012),(984,9408979012007151444116),(989,3984965149812410720297),(995,3837377668281373466665),(998,959377234770149510),(999,1013427027636813958),(1000,1026930674324283433),(1001,18135842856281024290144260),(1002,124258102993065),(1003,76473007636265341965115548),(1004,130857253478605),(1023,7084364945114576453660),(1036,9371909852130196578344),(1039,756674014953111592),(1067,77076031591943567811354774),(1089,828761848849604741),(1090,855785096552554646),(1091,69827377741886),(1092,51682885672982),(1093,69825297276990),(1094,108313439240333),(1096,113260906021007),(1097,15973376166),(1098,972894627433177157),(1099,17114693808),(1100,572017629976780822),(1101,123710025089228),(1102,15101321420),(1103,51682885394454),(1104,959353042293014660),(1105,138003206545556),(1106,1139540462594072724),(1107,34088551882774),(1108,17114833132),(1109,6936791011218812985484),(1110,1013428127551529110),(1111,7969952822025367494789),(1113,1134995625105686592),(1114,119305065463880),(1115,17114833084),(1116,1116981226327769152),(1117,51682885673030),(1118,17114833125),(1120,192970331111500),(1121,106111328813108),(1122,140204712902837),(1123,140200551858348),(1124,1148519072331514006),(1125,3837377677628094578708),(1126,1148536114828992690),(1127,101709120978984),(1128,118211795820694),(1129,101712879157288),(1130,572017632124526614),(1131,869299194305118377),(1132,101716972797992),(1133,972894631594926281),(1134,140204713017532),(1135,999917878962102407),(1136,572024229194113079),(1137,32989040255012),(1138,106115355779241),(1139,972894631259349140),(1140,123709555286176),(1141,30240126828564),(1142,16980418748),(1143,7932928714643804070023),(1144,959370087072440467),(1145,117110136283270),(1146,828762948696719423),(1147,139104999710901),(1148,123709488275604),(1149,468429891147554852),(1150,1139548156825706581),(1151,139100838830254),(1152,105007722922016),(1153,972890232944377992),(1154,105015844151461),(1155,16980222140),(1156,9334881264245931221140),(1157,7010591510958125162646),(1158,16912228437),(1159,16711590057),(1160,16980082797),(1161,47834460618772),(1162,69825498669118),(1163,63777626210742464689619076),(1164,1139534415481462938),(1165,46733808001044),(1166,905324691983769735),(1167,139102180974761),(1168,4685909891719199383574),(1169,869295894495019144),(1170,292763116192899092),(1171,32989040254996),(1172,136901613240372),(1173,571992890495336480),(1174,571992890495352870),(1175,1031448573777617060),(1176,1017933926403367090),(1177,972894631259349128),(1178,562979093835186205),(1179,16711852233),(1180,572010484829143110),(1181,201766424133708),(1182,499949041896489006),(1183,743151116342337574),(1184,572008834085085206),(1185,140204713033950),(1186,292763116058705949),(1187,436900845800923153),(1188,76469022657601429519638569),(1189,3320765255821304053764),(1190,14647138180724011745284),(1191,139100905971886),(1192,1067421839351357493),(1193,30226466255621554296102916),(1194,554002134774620196),(1195,572010484829167686),(1196,1126021967331868829),(1197,1139536614974398628),(1198,34088551882790),(1199,139100905914525),(1201,828762948898046100),(1202,99516339626118),(1203,1126024165750956215),(1204,76471679380615642940956766),(1205,3837377660034230853670),(1206,100617327853740),(1207,571992890495377446),(1208,139102046765213),(1209,896286151345365074),(1210,140204511707351),(1211,14228103265),(1212,69822679752751),(1214,139102046822557),(1215,16711606453),(1216,1071976571437711533),(1217,15973613741),(1219,16711868629),(1220,423386197419933718),(1221,833265998501306502),(1222,1013428127618637984),(1223,140204578291884),(1224,120411020517526),(1225,106115691421853),(1226,106115221553309),(1227,3726571094801937383432),(1228,118210453495989),(1229,1135037963283333292),(1230,8191210155471317213334),(1231,1017933926738911410),(1232,201764276387884),(1233,123709689569486),(1234,7859137233649826865285),(1235,846777897297813668),(1236,102266125492391),(1237,105011884277870),(1238,8449437548707872874653),(1239,125909248548901),(1240,67623992074260),(1241,554002134774620228),(1242,106115557138606),(1243,103915996954781),(1244,140202431103133),(1245,139103590695076),(1246,828761849185280148),(1247,1139536614974136484),(1248,69825297104947),(1249,140203706245310),(1250,9224227824150620070042),(1251,140204713033918),(1252,47834460635158),(1253,1121513419029667974),(1254,4686022485559046840364),(1255,30240126844950),(1256,118761551708181),(1257,136903493492920),(1258,391851654179504150),(1259,1031448573777313925),(1260,846764701413179539),(1261,572010484829044787),(1262,855785096552300595),(1263,1031443076219117701),(1264,130857723101233),(1265,117110270566547),(1266,76472970675218802156044448),(1267,986391683225854100),(1268,562996686222671901),(1269,1013431976379195542),(1270,292766963879641105),(1272,623979815286658158755778363540),(1273,140204511707361),(1274,118761550553109),(1275,486445941139071012),(1276,6789226077374068719749),(1277,15973589168),(1278,1008925627771379911),(1279,136904298913976),(1280,106115490054289),(1281,1139516820946346144),(1282,7674638264415596716168),(1283,136904298897592),(1284,15369552038),(1285,106115691372716),(1286,6936754982421794029713),(1287,1013430327178879177),(1288,972895730301067411),(1289,968374535333134468),(1290,963885232645791878),(1291,1013428677173125280),(1292,896317493198864519),(1293,1013428676904648840),(1294,130857253134511),(1295,106115557138609),(1296,106115490054304),(1297,7121271975400583848096),(1298,869298094524858513),(1299,8781505959783715618961),(1300,1130506872912519316),(1301,101167352135855),(1302,9224227824150620029085),(1303,64383048193579887799058468),(1304,15167512647),(1305,846779545021554836),(1306,819750800968704151),(1307,139105000005820),(1308,15167725703),(1309,1468223511134265350),(1310,140203706310846),(1311,1148524020201070752),(1312,17114808542),(1313,130856984846512),(1314,3837283095438514528273),(1315,828762948696719495),(1316,8191210148874247389329),(1317,7674638256168252801159),(1318,1076461478293684399),(1319,828762948898250902),(1321,9408852906269715611783),(1322,1017928977191755954),(1323,8191183131675536392342),(1324,6936718953624775065733),(1325,9371972920119112179817),(1326,17114341553),(1327,1013428676904157319),(1328,4361173682034490242070852326752391),(1329,1013416031379914924),(1330,125909249663177),(1331,139101174472878),(1332,15973785798),(1333,69827377872958),(1334,9297978754048064987190),(1335,140202632265900),(1336,17114579116),(1337,1139540463466348708),(1338,140202632134828),(1339,68917073599636132253114516),(1340,123709958062287),(1341,140202833805519),(1342,117112082432069),(1343,131400163344446),(1344,1130512369262256190),(1345,846777897163571333),(1346,382843355748802580),(1347,140204712902846),(1348,9335079425378516115624),(1349,752158315597078564),(1350,1130522268155822230),(1351,1148517422460141725),(1352,139102919516317),(1353,118209647976595),(1354,25994192765705135744663556),(1357,81919321194564),(1358,140204712845502),(1359,16980082875),(1360,37479061866046405432672284),(1361,37478951172067865758367772),(1363,1026932878649893029),(1364,1067478469435760805),(1365,972894631594729605),(1366,122609976590540),(1367,7121271975400583823510),(1368,247725470047715335),(1369,62871559003799854209179781),(1370,1148524020469465248),(1371,869299193969549462),(1372,564565040962561218607280554141),(1373,118211795820692),(1374,968391031363379357),(1376,14429642884),(1377,118209782145156),(1378,69827176046639),(1379,69825296998447),(1380,129756332163183),(1381,74960485212607560323203220),(1382,1148524020469465245),(1383,4575283472122610548780),(1385,3984965149810598518789),(1386,122060220833993),(1387,1639378441399271473),(1388,25390246441303524251942918),(1390,999917329072070806),(1391,8781474434586324025489),(1393,19042574141505591390339090),(1395,247725470584791078),(1397,869298644079050780),(1399,1135029716073300092),(1400,17114464432),(1401,14610258205025279508553),(1402,1139516820879220900),(1403,57181383270436),(1404,968378385771675814),(1405,139104127295679),(1406,16980082867),(1407,1139514071965794452),(1408,200664764760108),(1409,37480722140567033904218156),(1410,69825297129531),(1411,637593730942948652626902947275126277058723349912287936530),(1412,17114579134),(1413,140203102232777),(1414,118211795779732),(1415,4612154448318535409705),(1416,572024229194244175),(1417,572024229395554336),(1418,563007134804353069),(1419,572025876515348512),(1420,4612172464368527114300),(1421,3837359659931050491912),(1422,108312969494662),(1423,4612154448318535540772),(1424,76471494881629913486237764),(1425,468396903785209861),(1426,140204511576254),(1427,968391031027835037),(1430,217710752022574),(1431,572024229395554366),(1432,69826370846779),(1433,140204712927439),(1434,932341890627543180),(1435,131404458352762),(1436,5719941592802475300182913255178258),(1437,1148539963723727005),(1438,4021840617514677665836),(1439,224307821789230),(1440,9334908288592877338781),(1441,1819489987478298665),(1442,571992890025566240),(1443,15168102575),(1444,140199880261660),(1445,869298094457921712),(1447,4648863265240792809516),(1448,1148539965200212118),(1449,292764215503224849),(1450,562985691509088288),(1451,1148548762098712766),(1452,7969961829224622252167),(1453,1148557008100057269),(1454,314465183056012789434441646124),(1455,1139540459775164573),(1456,140202632290476),(1457,959372835784401053),(1458,4095528504721639063558),(1459,106115624304785),(1460,17114439856),(1461,17114439873),(1462,131400163344478),(1463,16980164796),(1464,14631444681),(1465,118761551470739),(1466,572025878461554743),(1467,13288988841),(1468,139104999669933),(1470,140204444467297),(1471,16846274758),(1472,140203706269894),(1473,1824027674583752780),(1474,14942434723934132338750),(1475,1783495277937418316),(1476,436900846203641888),(1477,139101979713693),(1478,9408965499558397796542),(1479,12953534641),(1480,1135007168165748790),(1481,981902929958609095),(1482,4624854909797813294788254985568404),(1483,968391031363379333),(1484,972895731106570441),(1485,1017922379652071558),(1486,999917878961684612),(1487,69827377872990),(1488,17114464401),(1489,17114833101),(1490,936844940499099788),(1491,17114808495),(1492,7859141737249454276765),(1493,68916557090809215412502669),(1494,3837359659931050475552),(1495,562985690770808864),(1496,1067478469435760772),(1497,140203571937456),(1498,292766964148076561),(1499,7010591510958326538409),(1500,563017030878896181),(1502,4021840609816753848364),(1503,68009936571616385723310228),(1504,8302034751047723458720),(1505,1013428677307343008),(1506,16980590821),(1507,125908041703600),(1508,1067410293070250052),(1509,16980082861),(1510,1076477972109123718),(1512,68915560935102388437680260),(1513,62870636653085369849487496),(1514,1139548160047677613),(1515,125909249466541),(1516,15839568036),(1517,15839568068),(1518,100615448576132),(1519,12282159236),(1520,136905171443809),(1521,1031443076219551945),(1522,557137400394735482188583993492),(1523,1013431976446206112),(1524,1013431976379097248),(1525,137454323122354),(1527,118761551708293),(1528,64383048373767858728108166),(1529,140202632265903),(1530,9408839381174497575062),(1531,123709958054089),(1532,972894630990553221),(1533,123709957603473),(1534,130857052004553),(1535,140202900840649),(1537,549493036112338997),(1538,4686035998557220560949),(1539,140202833731774),(1540,382841706011574301),(1541,382841706145816605),(1542,8449626707038980866180),(1543,139104060186781),(1544,139104999710877),(1545,1139536614101786781),(1546,1013428677844213893),(1547,140203706294462),(1548,17114456254),(1549,1148524020469407901),(1550,17114833071),(1551,571992890830938160),(1552,571992890830938144),(1553,292768063391268881),(1554,1013431975909269661),(1555,999917878962176135),(1556,999917878962151559),(1557,122060220809351),(1558,16711950551),(1559,123709555318944),(1560,123709958062237),(1561,17114800354),(1562,8707894651363075236021),(1563,76473782525637571384910005),(1564,1139541011276013700),(1565,4686035998007800373303),(1566,118211795853513),(1567,562980193548083220),(1568,972891332455989384),(1570,454893802491289620),(1572,81919455436868),(1573,1148541614534877392),(1574,118761551200403),(1575,292766964349378577),(1576,139103590383803),(1577,15369535652),(1578,8191327264458146988164),(1579,16980476115),(1580,1139540462594072772),(1581,1139529467276435661),(1582,130856313757862),(1583,571992890495352854),(1584,7563957791726800871560),(1585,16711688373),(1586,31434395847454166983286789),(1587,140201625723056),(1588,129756265054383),(1589,972891882614497416),(1590,436884902144081949),(1591,140201692881072),(1592,999919528296767638),(1593,8449559153044570308740),(1594,828762948092854408),(1595,125907236135076),(1596,828762948696875158),(1599,125909249400996),(1600,1148518522240155798),(1601,436884902143926289),(1602,71637267500358471861739718),(1603,1148517422661345425),(1604,68312204915510638189789318),(1605,139104059990173),(1606,101166815191176),(1608,224307687710798),(1609,17114382502),(1610,38386715538020300621275180),(1611,16711950549),(1612,887308094182588581),(1613,8707894651363075195048),(1614,139103590318248),(1616,125907370434729),(1617,1842018980395655174),(1619,1148557009173799084),(1620,139104999694510),(1621,3136257273893818130438),(1622,16617114660564635238629881849370001412),(1623,391858251249369095),(1624,4612068867277875888132),(1625,572010484829167638),(1626,549493036448129074),(1627,950360688592978068),(1628,1139536614974202029),(1629,17114833086),(1630,6789217067426303516838),(1631,1067469673342738564),(1632,572025879535558743),(1633,4686022487208918261815),(1635,1148556458746839212),(1636,1031441426750709908),(1637,7121298999746992775313),(1638,16711950537),(1639,16979435581),(1640,138003005079700),(1641,572011034853392434),(1642,123709353959584),(1643,4685909891720273322016),(1644,9224227824150620070045),(1645,114905475432480),(1646,954875284611965093),(1647,139103322087600),(1648,139101979811997),(1649,224306882322510),(1650,131406270922927),(1653,454892702778163205),(1654,16711606441),(1655,139102919237789),(1656,139101979844796),(1657,9150598492536249680032),(1658,33539064520742),(1659,117107921150021),(1660,527407190828243891917175726150),(1661,16980025517),(1662,123709958037705),(1663,1013427027637182621),(1664,9371702663459204046949),(1665,4649011904371877331020),(1666,7859258841836291661972),(1667,7859258841836291530886),(1668,47832447107091),(1669,1918587496001439842308),(1673,1148555358832672943),(1674,26296165952668867930267652),(1675,123709957972128),(1676,123709488275652),(1678,69826371084375),(1680,38386900045993434027507756),(1681,4464566973385440542788),(1682,124808865546388),(1683,53332622811168),(1684,240187571441019956135555612716),(1685,119311306784854),(1686,1697280620208058318852),(1687,191870819483724),(1688,136903760986196),(1689,130857253134505),(1690,130855843766437),(1692,247606143699950350403966746630),(1693,572017631654699070),(1695,139104194502857),(1696,14905261978522136944672),(1697,3837359664329499680836),(1698,1148541615004565708),(1699,454892702778335252),(1700,6825835794757451161620),(1701,7416419876731041923218),(1702,16980476083),(1703,1067448230181314708),(1704,1071965575448985769),(1705,3542180232303420735516),(1706,38388006841631757058891829),(1707,299614134230816775455837233205),(1708,572004986935435337),(1711,454896551270432813),(1712,846777347407683748),(1714,1783478785128718412),(1715,201218077605937),(1716,222854899623056136557652131844),(1717,959382182505652357),(1718,572025878663061566),(1719,963883583378350217),(1720,15973761159),(1721,3320765255824928464902),(1722,222855504085979446974875844612),(1723,27204041026120537960800260),(1724,8302034738402198470798),(1725,499942443484299308),(1726,60151070112832410555760727),(1727,589327770019236242009468158039),(1728,954875284611965077),(1729,8707894651362471149736),(1731,423386199232012307),(1732,628940642682630724100044357767),(1734,572008833883758630),(1735,9187491977934352736390),(1736,118761685950597),(1737,1328595429071634469),(1738,855785096552554662),(1739,468429893160902701),(1740,562985691710398512),(1741,1842007985816510510),(1742,37782252628212986168188974),(1744,855784546461073431),(1745,161082346160172),(1746,3136189716049103593478),(1747,69827377856572),(1748,162179173105668),(1749,454896551270432809),(1750,3837377684774920200197),(1751,454910297112125460),(1752,810742502202318997),(1753,103907406004244),(1754,68723436593188),(1755,19647184611749197334495236),(1756,3837377666631099293704),(1758,69826370871355),(1760,143617668984422448746939432964),(1761,68726724976693),(1762,108307734503444),(1763,869295345208991904),(1764,2140029502325107515398),(1765,1819524072808636460),(1766,15101280465),(1767,982955826473883111824445194263),(1768,15053115172981817532478),(1769,270245118056210477),(1770,31435797935129352399659049),(1772,14647106637931078631428),(1775,2398355985748178935849),(1776,8191322758105713942663),(1777,105014568083509),(1778,14647097629632178044934),(1779,98531291572679967443910697),(1782,3837377657284981858309),(1783,140204712927415),(1784,222855504233562418311967457286),(1785,292768063861006357),(1786,391859901523107847),(1788,122103906101030099490308114),(1790,572025878461669447),(1791,572025877991931983),(1792,4575224925327454732316),(1793,74961296977444191730172040),(1794,1567320846488952860),(1795,140202833346705),(1796,17114603703),(1797,17114833079),(1799,8194999690370931795623302459170860),(1801,5132063716900431783532682330480788),(1802,563017030409134125),(1803,9334917261701163778102),(1804,14905252968024146075666),(1808,105011884302446),(1810,9335079428127295185064),(1811,74961702850856957379092637),(1812,68726725025851),(1813,69825297096763),(1817,68726724984891),(1822,572024230267854903),(1823,1139536611953852444),(1828,1013428676904665284),(1829,139103590449316),(1830,122106193546838133239447581),(1831,468400752277233669),(1832,3726535066004918345748),(1835,84326413084104638804852742),(1836,15053115190025522962517),(1837,614086269606659754159519703244),(1839,450414394603061324),(1842,454899300049461268),(1843,217711691604046),(1844,76471679389625042762727574),(1845,99514259046428),(1847,30226798351064124178899015),(1849,140204712927286),(1850,17114833077),(1852,319785261900906500),(1856,292763115857453076),(1859,1819521326378532914),(1860,1837538475210555468),(1861,4021858607171692167176),(1868,243207025671061508),(1869,28412966863737468869582852),(1870,980479945325401194999694303268),(1872,247613700556333164107648778244),(1873,1837537925522219069),(1874,382836208453361669)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2753257,get4 s2753257 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2753257 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x846381873b0a9d 0x342c07980131cad 0x2b8c1e040f38aa2 0x2c6412f85e302ba) (w 0xe40f9832d03aa 0x5dc68580a9007e 0x121c28b80f30036 0x68c10887231cce)) (q (w 0x1c26b806509f2 0x15342b680890aee 0x1960e080b1051e 0x1ac2079c0051ae5) (w 0x145c05985551b3a 0x3ce34883dd01e6 0x179433980b31be1 0x1a4426b83e101e6))) (q (q (w 0x153404485770b26 0x3ce00281c10162 0x1abc6908e0f0191 0x1f242fa83dd0c46) (w 0x15342c98d730f06 0x7541c883c28193 0xcb43888b430466 0x178c6e58b190d8a)) (q (w 0x145c6b980c902ee 0x3cc27c80ab015a 0x1a442b684d7000a 0x2242bb85930f06) (w 0x19472c87290a9a 0x3260e0828f0162 0x19cc358832d0e89 0x1b842a885e50bd6)))) (q (q (q (w 0x32410884f907d2 0x1942c986910f0e 0x1c05884d70a9a 0x70414780890aee) (w 0x325468140658af6 0x35cc1f08b0f0193 0x3bc37b8517090e 0x1942bb84d7000a)) (q (w 0x2c42a6856d0112 0x32458340f38382 0x1942bb81c10162 0x96c74e41a38112) (w 0x178431182c70423 0x1b84108425b8dc2 0x17ac2a8825a8423 0xcb419e821084b7))) (q (q (w 0x15442f786670d62 0x6841c0823a8423 0x1d1c5a1848f091a 0x8ee37086e71cce) (w 0x8ec07887690eb5 0x8440bb85e5058e 0x135c1f483e104b6 0x1c3c04480650aee)) (q (w 0x704058854d0ada 0x2ce43a1421181e6 0xf040ae87210e2e 0x68c2438517059a) (w 0x37b4591825304be 0x17c42a8866f1a16 0x15342b6870f000e 0x3cc2bd81c10162))))) (q (q (q (q (w 0x19426b821109f2 0x1abc04486230d56 0x178c14580a88347 0x1c31181a30036) (w 0x2c42a6870f0aee 0x13e4079857b0382 0x22403284d70422 0xcb419e80a880cb)) (q (w 0x13e40328b1915a6 0x15342bd80f30422 0x70400380b109ae 0x19638780890aee) (w 0x2a600280ef0775 0x5dc6f3822b0e95 0x154428b828b05aa 0x1b840788caf034a))) (q (q (w 0x35943c1877d0152 0x20b2054c58b0b0e 0x230c3ff40f38392 0x1c2c6856f01e6) (w 0x70405880650b0a 0x68e2cb84f881e7 0x1fc20e4c0650fed 0x11d472d421181e6)) (q (w 0x17442e786bd0d3a 0x7241b0821111ee 0x1614341850909e2 0x70407980b10dea) (w 0x1fa40e080070fca 0x1fe45ad87e681e7 0x1c3fb86cd0b0a 0x2c42c680650b0a)))) (q (q (q (w 0xf8405442118382 0x70405884d707d2 0x8ee2b582110112 0x96e6f68ad715a5) (w 0xdf42fa820f0699 0x35421e86f7038a 0x13e41a4825b0152 0x1d843df8d410476)) (q (w 0x15ac67187830e12 0x8442b785bd0b7e 0x2c426b858b0b0e 0x3cc0328089000e) (w 0x39cc3fc40a98382 0x72405487f10423 0x9bc3238ade8477 0x2a6c709425b8372))) (q (q (w 0x177470087e107ce 0x5a45fd428f8fe2 0x1604190c7db061b 0x1fc414785790f06) (w 0x2242c2868309ae 0x153405483b500ca 0x8ec0e080b10b26 0x1c3f281c901e6)) (q (w 0x23143fc423b8382 0x2c42c281c90fca 0x1da20e4c1c1000e 0x2241f483e71aea) (w 0x1bdc05885930b22 0x70407981c90706 0x6c57b428f8476 0x1dcc0938e011a2a)))))) (q (q (q (q (q (w 0xe0c37b828f09f2 0x8ec0e485910b26 0x2c426b80f30152 0x19404481c1000e) (w 0xb7a032c7e3000f 0x9ec6e34089875e 0x2c61428cae8153 0xd7453140f39946)) (q (w 0xd8c1cb41c984f6 0x8ee13d83d707b2 0xa3e0b1816b1011 0xf4c1ec8271072d) (w 0xd360c58c768693 0xf3a1c7c0390875 0x23941eb439191ca 0xd241b28355072e))) (q (q (w 0xf4c1c988e48693 0x23941cc43bb87b2 0xe661dd835514ce 0x253c1ddc3b117e5) (w 0xa5c09b832487bb 0x3ca23ac85703fa 0x17ac0c140f389ae 0x153e1758064891f)) (q (w 0xaa469c8201077d 0xca419a874a8b03 0x1a4e20885168bc3 0x1f92355c3b117e9) (w 0x344a366c7e101a2 0x3c434946f38762 0x15bc2b68b488d27 0x1c160b281cc8dfb)))) (q (q (q (w 0x1be637c857b0fed 0x1bf437c85851189 0x1bf60c78c528df3 0x1b32384c3a7176d) (w 0x1be43f2470b82ca 0x1c3e046809e8df3 0x1fc211dc2ef0475 0x9cc0fe47178ada)) (q (w 0x1cce0f3871f84d2 0x1b8437b83110f39 0x3cc15684f9003e 0x1c7426b80b1050a) (w 0x162c67186cb0623 0x15342b7856b1aca 0x1b2e38b87f10df2 0x1f439ec10f03f9))) (q (q (w 0x1d164af8135025e 0x5942dd85850399 0x1a0c28484f10fc2 0x8443fb47598d96) (w 0x1fa40b8823a8423 0x385a11dc7e10fce 0x33cc2dd88b302d6 0x15ec10886ca8eb7)) (q (w 0x1c143f042118eb2 0x824100809a8d97 0x19cc2f281828e0b 0x1bac36c87a90e56) (w 0xcbc08f83410f3a 0x23ac15584f9003e 0xa143ac80d10af6 0x135c37c82110162))))) (q (q (q (q (w 0x7f208fc54d000e 0x1fe2108c3ab074a 0x43c1c8411f823e 0x1be60c78e4a8723) (w 0x1f923acc0ed1111 0x1d9e2b6856f1692 0xf44132827108e9 0x1d6442b4475873a)) (q (w 0xe7434d847506ca 0x1fdc1a487e70fee 0x1c3f4856d119e 0x1faa1a4c11f00ca) (w 0x244c1ed842f0896 0x12a42408ce31946 0x1a0c28485430b86 0x144c20585bb09e2))) (q (q (w 0x1d4227475989ae 0xf84235476987b6 0x11ac3b487ea88d7 0x1f6c6d2846b9226) (w 0x150c032875902b2 0x16ec27886830a12 0x135c28980410816 0x1d9c1a4856d1112)) (q (w 0x1a6c6084349823e 0x1f842b687f70ecf 0x1dbe3f487698ade 0x1f942b6856f1cd5) (w 0x1bcc4af812e8ee3 0x240c23185b10222 0x11fc20687eb00ea 0x150c06280f319c6)))) (q (q (q (w 0x16ec27886830a12 0x15b43fb869b0816 0x5440ac87db08d6 0x15bc3f0856d0eb2) (w 0x3c4289840b0ee2 0x150c1a4876f1112 0x135c28484f100ca 0xd262dd811f0d06)) (q (w 0x19ca235c6311151 0x33ac37585e51d46 0x1d6627c82ad0556 0x1560d6809100a9) (w 0x1dbe28980411b49 0x1dc66498de31975 0x1fc23b9c2190d79 0x260c1d3423b8476))) (q (q (w 0x1e5e4b287e08ef3 0x1424278857b0d95 0xd243f885ab0d06 0x1b2c46287f68d97) (w 0xd243f885ab0fca 0x1e6612889008d97 0x68a3cec5ab1189 0x159c26b840d08aa)) (q (w 0x159e00f8ea08347 0x3a823d1c3490fe1 0x7c22a86b10bd6 0xabc27c866b0512) (w 0x1e9e2b284d70556 0x159a3d4c6390d75 0x159e27c82ad0eb2 0x8ea3acc3351abd))))))) (q (q (q (q (q (q (w 0x8ee03283490af6 0x8ec28485ab0eb5 0x8ee3d1868309e2 0xd4c08788e507a9) (w 0x15ec0d185668eb7 0x1aac3ad87e10d9a 0xe8c28985ab0296 0x222407680ef0dea)) (q (w 0x8ec14280b10fd2 0xa7c1a4811f09ae 0x8ee03287a30d96 0x10419c8da50f4d) (w 0x1f9c6f787f68acf 0x135c28985670f46 0x1b2c11d811f1112 0x142427881cc823f))) (q (q (w 0x5942d583490d06 0x1e8c1428c090fc2 0x47e365823b023e 0x197211dc09b02b9) (w 0x32aa1a4c64304e6 0x47c3fc4567866e 0x1b2e2b78810823f 0x1d6e63c867d0fa9)) (q (w 0x7f23d1c29118f1 0x1eae113895f1466 0x1bdc3d6c22f034d 0x58c4b447c59a12) (w 0x1fdc3f088d915d6 0x15b42b787e50fd2 0x1ff608f80070b1a 0x1943f886f50391)))) (q (q (q (w 0xb7a0e4c7e90ffa 0x7243f247fd8cfa 0x1f9400388d88393 0xe240d341c98392) (w 0x3a1a3ffc2d105a6 0x38ac719830f0aaa 0x28a447b430f8d22 0x5ac1cc455586c2)) (q (w 0x215e7378672905b 0x17d2447c9a90c11 0x8cc0d348b18c3e 0x69c3a08b3e917f) (w 0xb5411980431187 0x164c26b85171132 0x2266003811f0706 0xf8c27c80130871))) (q (q (w 0x24061f18d68918b 0x363424482331185 0x10400383830d92 0x47c44484d70a26) (w 0x47c2c687f09187 0x1944fc800e9207 0x153c3f380ff01f2 0x153c3d149618fce)) (q (w 0x25843d1806492cb 0xf124b0c7e70a9e 0x359c60f49698402 0x25ee3f985f50d5e) (w 0xcf43588205183d 0x26dc16049858d22 0x19cc6908283044e 0x17740c78795058e))))) (q (q (q (q (w 0x33c00d87e112f6 0x29ac03284d7003a 0xe0c37b8e590dd6 0x1e0c3e4889901e2) (w 0x164c2c886910aee 0x47c0e48961130a 0xfa437e87f2819f 0x33c27c83db058f)) (q (w 0x19426b8e590dd6 0x3c408f83830dee 0x33e4b081c91132 0xf9c37cc6f90fe5) (w 0xf6c00e86eb08b6 0x1b402a83b292f7 0x118c00780930836 0x10d4088810d0fd6))) (q (q (w 0x11942348011025e 0x380468a816506da 0x1afc4bd85970fc2 0x16342c28065076a) (w 0xb1448185930b22 0x144407683830dee 0x33c3fb811f01e2 0x1564b081c91132)) (q (w 0x116c37583e90df1 0x15427c83db08da 0x226407880cf0fee 0x135c4b083830dee) (w 0x164c2c880650392 0x3fc1714055823e 0x1e5c148854f0362 0x3a2049c57b0fce)))) (q (q (q (w 0x1d6c0d980b90046 0x1fca011c40b0fce 0x8c28b40cf9942 0x31e2011c4d709e2) (w 0xa442a7802301da 0x24c700811b0fce 0x164c2c8846d0b1a 0x47c26b80c509f2)) (q (w 0x3c416386ea8047 0x8c1c188990dee 0x13e41ed846d08b6 0x72426b8055018a) (w 0x47c2c9859100ca 0x15611b86408047 0x135c348856510ad 0x3a64b287e68127))) (q (q (w 0x192163c78b19a5 0x8c44480ed01d2 0x1f940e480231186 0x380c58e8c748047) (w 0x145c007840b00e6 0xdc28480ed01f2 0x72610582a881d3 0xece3628d67077d)) (q (w 0x47c011858d0e6d 0x1fa22a7c4d709f2 0x174237cc7f7105a 0x82c0c14737897a) (w 0x215e19c82af0d62 0x2266108899d03f9 0xe461a983910295 0x12d421d49618736)))))) (q (q (q (q (q (w 0x145c094803902a6 0x240422a810b0412 0xabc14482870306 0x1c26b83371812) (w 0x1e4427b858d0046 0x1cd43ab87190eaa 0x164c2c8846d08b6 0x42e1f083e3023e)) (q (w 0x3484094cac5077d 0x24a104ce651b96 0x24e1f084550512 0xe4225ac27b1329) (w 0x1fa40b2839b14ae 0x215c28b80ed0fc2 0x16141f183e10126 0x15ec34885770b22))) (q (q (w 0x13dc72c873509ae 0x1fac07487a68723 0x8c34184f10672 0x3a626b80ed0a2e) (w 0x15ec3f484b50fc1 0x8c1c884f701d2 0x123a074c007023e 0x1ac4157820b003e)) (q (w 0x25843f443918672 0x16140748a570fc2 0x1cd427b83910af6 0x8c2a786911cb2) (w 0x2002074c007023e 0x3a40b5848f82ca 0x1cd427b83910af6 0x153c08f86911cb2)))) (q (q (q (w 0x16343f880070046 0x59428f40e9823e 0x1c1c888ce896b 0x1a4472c87350046) (w 0x13dc074854f023e 0x8241f640e98a9e 0xabc3358287003e 0x8c08583371812)) (q (w 0x1d4c3b6878309ee 0x47c2c8859308da 0x1fc446786f88217 0x1c2368e010216) (w 0x47c2c985910b1a 0x3a63f380e90a9e 0x1634236810b1c01 0x42e08f85930b22))) (q (q (w 0x32c2074c0e900c9 0x82627c80cb01a6 0x1d8c18783910715 0x399c3aa87830e5e) (w 0x1a442bb84f70aca 0x2e7c2448209046e 0x222426b85130082 0x8c08f8007110e)) (q (w 0x1dbc27c430f81d2 0x3a401184d71112 0xfb602085668723 0xc9c0e689071139) (w 0x1fdc3f08cab02ca 0x16ec341850909e2 0x144c01183ed0082 0x736074888909ae))))) (q (q (q (q (w 0x20b42dd88b30151 0xc3c0e687e905de 0xc4c3fb40a98722 0x144c20580ce839b) (w 0x32aa067c3e109ae 0x12242e186c90772 0x1fc42af8d730902 0x135c289804108da)) (q (w 0x299c46b43139112 0x211c177839b1216 0x26521f6c0ed10ee 0x200c420827b05de) (w 0x32140a88cda8a3f 0x1f846078a030c52 0x15bc28f87e90fee 0x135c289840b07da))) (q (q (w 0x33c18783131112 0x1a0c2848543023e 0x3a41c880a909e2 0xc4c3f482ef0046) (w 0x2a40118391019e 0x2a63f3811f01d2 0x15dc10485650125 0x192049c4d71ab2)) (q (w 0x355c6af40658152 0x1d0c64886730f16 0x1d0411786c1070e 0x1ffc16982d10e72) (w 0x164c14284d70a22 0x116c23484348153 0x231407786eb1202 0x2c400380a90a2e)))) (q (q (q (w 0x1644011806509ae 0x104a054c11f0b26 0x14443ff873f0efe 0x8ec1e140cf8b26) (w 0x69c1c189790462 0x1c8c377873900ce 0x1b6436e846908e2 0x8240698e010dc2)) (q (w 0xa14604896f09f2 0x42c6aa8caa81d3 0x3bc2c9859101d2 0x2c405480cf0a2e) (w 0x8c003811f050a 0x252a074c06509ae 0x13e4156846d003e 0x34741c486408217))) (q (q (w 0x8c63e58e011ba2 0xc3e4ae88bf0d91 0x1d1c04e82031ba5 0xc3c1c48387046a) (w 0x11a4238843d00c6 0x1bbc39c815f0462 0x1b6436e86ff0e46 0x13e406980f30dc2)) (q (w 0x35644618285000e 0x22ec0d1811f0126 0x222407784d70162 0xb1a031c0650046) (w 0xf8c1f089010dd6 0xa1408f8d5900c6 0x222407784d70162 0x3742031c0650046)))))))) (q (q (q (q (q (q (q (w 0x1bac37087470712 0x24e715801f040e 0x13dc2368cab055a 0x13c471386cc813b) (w 0x3bc3f4810b02bf 0x2a4067851701d2 0x14242c285910b26 0xa7c08f80070d06)) (q (w 0x19426b80b1050a 0x822054c5bb0046 0x2272067cb9f0912 0x3814700815f08ca) (w 0x1e043d08a3b019e 0x142427c80d101e6 0x135c058829f0d06 0x3bc04e88bb0b76))) (q (q (w 0x230c44480630fd2 0xa142dd80a91176 0x8c08f84d70162 0x2a6481809d80ca) (w 0x15ac2af83110f0d 0x35640d1806319c6 0x22ec08f84d70162 0x194011888901de)) (q (w 0xaac236809280c7 0x24e14284f9055a 0x33e10682030135 0x56c06787050551) (w 0xe241c385c30e8e 0x338c6e884810922 0x1c8c45d82850ad6 0x1b6437780670fe2)))) (q (q (q (w 0x34406980f30dc2 0x222407780630126 0x27405488bb1186 0x47c26b80b1000e) (w 0xf52003c0650046 0x1c3fa4023971e 0x27c2032cced00c7 0x7aa049c2bd129e)) (q (w 0x62c4df409d9ade 0x33e32386088153 0x3a613481ad03d5 0x118a085c5a90e6d) (w 0x18dc0fe411f8b62 0x68e1ee82c282bf 0x17ea0d6c6470501 0x18f4304420d997e))) (q (q (w 0x135c6d742318d8a 0xb1e4878062846b 0x17f42fd8031197d 0xc4e11381fc8623) (w 0x1fda1c8c3e909f1 0xb1c3f243dd8e2e 0xfb60c88402858f 0x104e31583f30c01)) (q (w 0x11b61e88afb0d6d 0x26a406785d70bd9 0x317a1adc35b12be 0x1c7c04e4471850a) (w 0x1d6c14b8893093a 0x2dd204ec1b318f2 0x135c07882090b26 0xe14094420987c2))))) (q (q (q (q (w 0x124631e860c8253 0x1602288c4111295 0xe0c23880f101de 0x3a28fc2850672) (w 0x82428f45439432 0x147e26384028413 0xb9a2a7c49d1add 0x82423845678756)) (q (w 0xb1c0e087e70fd2 0x1fac45a88e88413 0x16ec00382090b03 0x1b0648084f88413) (w 0x822377c53f11d1 0x4b2032c7f900ca 0x1d94062812f043e 0xf84350811109f2))) (q (q (w 0x345c22e87f308c6 0x8a428b42098b56 0x29d43168348843f 0x3b410f42298d56) (w 0x15ec3f082090452 0x2f9a104c5ab09ae 0x1c10487eb116a 0x19603285ab0b76)) (q (w 0x1942bd81650fc1 0x44409640658fee 0x1fdc03287168413 0x87e2bd87e080cb) (w 0x1f82114c2851969 0x1f9c14289e9132a 0xb1c13d82fb19da 0x1963fb806300ca)))) (q (q (q (w 0x13e2248c40b0921 0x1aae1568ea1003e 0x157c08487150e55 0x2dc19a83290306) (w 0xaac156800301de 0x135c2b782850d56 0xab419a81828df3 0x70418746ff8556)) (q (w 0x3c436e87390706 0xb1c06580d31966 0x1c166d18182861f 0x7f238ac42b0c1d) (w 0x1cae35e87198c62 0x26ea0c2c37d0309 0x23fa39acbc50cea 0x18dc46e474184ca))) (q (q (w 0x1d9606781fc8eb7 0x844173867d052e 0x1f5c34e8dcc8edb 0xbbc416476f978a) (w 0x1e061038aa08eff 0xbbc1cc869b08e9 0x1e86258843a88eb 0x2ddc3d3c95f16dd)) (q (w 0x33b423887e68faf 0x4b41b785d88fff 0x1a7408886b9012e 0x5940858bfb08c6) (w 0x116c23287f10fc2 0x1ffc07680f11946 0x164c2c280d1018a 0x19467687e70b22)))))) (q (q (q (q (q (w 0x25e03182c70b1a 0x118c1ad869d0d71 0x353c314862f0fe6 0x42c0628c8b0c3e) (w 0x1943f087f102ca 0x7321adc2c701a2 0x1aa41ad83db07c2 0x1bbc3f541cd80ca)) (q (w 0x1fc43f08165039a 0x73616380d100c6 0x18c676830f0fcd 0x1b0204bc1cd012e) (w 0x164423880f101de 0x25c16384d70b26 0x7360318ced0fce 0x19cc1f183e102dd))) (q (q (w 0x22ea0b7c69509f2 0x135c0b786c1081a 0x222407780f1012e 0x33b43f382c7050a) (w 0x1a120b7c1cd00c6 0x18c00381cd916a 0x33b43f3430f82de 0x1a122ecc06306b7)) (q (w 0x16346e846c18a82 0x244c1f389390dd6 0xa1426b86ab0722 0x32cc07780f10706) (w 0xb1c187816f0bb2 0x257c35c416f812e 0xc3e2d58724858f 0x1fe21c8c7f90fe2)))) (q (q (q (w 0x2e9c16345d982de 0x1aae3f082c78d36 0x1941c8856f0bb2 0x15bc3f0406582de) (w 0x704469868682df 0x2db414043918d06 0x1bbe6c981a68bb3 0x144a3ffc23f11fd)) (q (w 0x3bc27c855f08aa 0x163444484d70b1a 0xab40bc8ea088ab 0x135c07780f11a92) (w 0x1a0c34388d3050a 0x1a1445a858d1112 0x102c5b7482d8d06 0x1af430f87ba90af))) (q (q (w 0xd9c42b851290ef 0x1a1445a858d09ae 0x20b414f86cd0d06 0x13c42dd86c0905b) (w 0x182242bc42d0a12 0x7f423186e30ca6 0x19d434e869f08f6 0x303c35c8d4f026a)) (q (w 0xd9c42b87f102e2 0x20b414f80c50d9a 0x227667281fc90af 0x22ce24d84930ba1) (w 0x6640048b9b1b1e 0xf6c2fc85fd0c6e 0x176c34286f509f2 0x36bc22a87f30fe2))))) (q (q (q (q (w 0xe4426b882d10ae 0x1f1a1c8c2c5053e 0xe443f44455864e 0x20b617886868723) (w 0x12c452248578fce 0x1fa41c88856917f 0xa7c3b386cc8723 0x1fcc1938a368ecf)) (q (w 0xa1434d8d490556 0x1a1c34182f10fce 0x1fa41c887f90ece 0x1d9e63187e48723) (w 0x2e6a1c8c7e90722 0x333c3d74857979a 0x1d6c53a48c3855e 0x1d6e54383b1129e))) (q (q (w 0x1fca462c6450c19 0x191433148d7993a 0x240e5168b8e91d3 0x3264201836519e1) (w 0x18a42fc85fb0066 0xe44031490b8bb6 0xe461c887f480c7 0x252e1fc81970bf9)) (q (w 0x65c4b0ccf10805 0x25ee322846292cb 0x9dc51b865d0d3a 0x17e41f98c9906ca) (w 0x1fcc2ed86290bf6 0x19724c2c7e30c26 0xe5436486310c7a 0xd9c0b183d506f6)))) (q (q (q (w 0x26762c6856f0fc2 0xe544f7ca6707a9 0x132c521891f0c8e 0x9ec4ce87f10dea) (w 0x27c61b28394933b 0xa7c3f5899d1309 0x1fe24c2c0630722 0x26164c2899d8d32)) (q (w 0xfcc23184b90cc9 0x19d42fc869d171e 0x27e63148a3718a2 0x271a514cd0110f9) (w 0x194430449c78ca2 0x28ee30987f2945b 0x29463f587e313f2 0x20ae41586131025))) (q (q (w 0x29461c88a5100c5 0x18a45c786470cb9 0xd541b0882b14ce 0x26141c8806314a2) (w 0x15bc3cb85549057 0x7f434f88f68aab 0x132c521891f0c8e 0x1fac48e85550fe2)) (q (w 0x26143f288d904f6 0x1f922aac82b0382 0xd844b2482b86c2 0x18a448585fb0bf2) (w 0x17e2485c81d0bb6 0x26ec314819112c2 0x242c27887f30bb6 0x13c421686170c22))))))) (q (q (q (q (q (q (w 0x197431487f2923b 0x258613d8a670c8e 0x185c308890b123a 0x18c2788555085a) (w 0x34449340638722 0xd941cb89c68723 0xe54011439794ce 0x1d063a083d48aab)) (q (w 0x17a647585e91225 0x191c521490b800e 0x19743238a66923b 0x26161f08b2092cb) (w 0xf444e3cc51171d 0x1fa2521c1951416 0x1064462406380c6 0xd263188348918b))) (q (q (w 0x28b60fe89a91459 0x1a1a474c4b911d1 0x2a7c0fe4a5185fa 0x1ae253ac64714af) (w 0x29d41408a978cea 0x1fd45e58ccd0fe2 0x2a6632381fc94eb 0x18c433a869f0502)) (q (w 0x1a7c5a3872a9537 0x7f2395c6b90cea 0x29d43f54a9f8752 0xb642218c9294eb) (w 0x190c65d8ca71306 0x6e44b9860c9543 0x15bc3f0895f0c8e 0x294445a8aa10ff2)))) (q (q (q (w 0xed426b86870d0a 0x85432e497380c6 0x9bc5024aa18c62 0x29d44b987f4940b) (w 0x1db407f842a92e7 0x5940dc810b0c1a 0x25cc3f54a7592be 0x2a963228bfc92e7)) (q (w 0x7f255fc23d0cb9 0x1a6c1d78c1d19b2 0xb14494868695a3 0xdbc3258ca695a7) (w 0x91c55f4ad792be 0x17ec1098664848f 0x84c2fd4abf9b06 0x67c24842139b06))) (q (q (w 0x231e1d488c695b7 0x197256fc6151ba9 0x22c435e4ae19792 0x22c60bd83e10c2a) (w 0x1a7c571cb4703f9 0x22c43f94ae58cea 0x14243238a749163 0x2b7a53ac36f12be)) (q (w 0x25cc45887f3064e 0x244648885ec9163 0x3372458c8b10fc9 0x19d42fc85fb19e2) (w 0x22c24b9c629146e 0x1a7423148b1993a 0x22c645887e295bf 0x176633a868f0bb1))))) (q (q (q (q (w 0x1daa574c5a90b95 0x12b42e1476b8422 0x2bae37385e0895b 0x360a0afc69f02bd) (w 0x6a2576c6b50cea 0xa1c38841a99b52 0x1ae40af86bc95f7 0x6e42b3415f92be)) (q (w 0x18dc3b989be960f 0x26fe0ba82a88ee7 0x306060855b09dd 0x156e14b8967064a) (w 0x1c52587c05d03a9 0x93604a8091049a 0x2692507c533141d 0x14b46c849a58522))) (q (q (w 0x1ab63568ea29647 0x381a3d1c2eb0f45 0x8145814b2982d2 0xe6617783989607) (w 0x732595c61303a1 0x9141264b398d06 0x2cee1d18b3a849b 0x2cc23e2c0050f89)) (q (w 0x11240744b31870e 0x7f42808477080a 0x2410e819b0526 0x19fc28285f717e2) (w 0xb0c15e86790d76 0x782074c36d01c6 0x1a6c47e41e19826 0x22c43fc81cd0893)))) (q (q (q (w 0x1fc42d5875a839b 0x1fe411a84490fe6 0x22c20e6c8b1039a 0x226c2e5444992fe) (w 0x1d6e3148c368bef 0x1a7447ec3f308c5 0x18a43ad8aa517b6 0x25f259fc5db0d0e)) (q (w 0xfa43758ce308fe 0x135c2b784f90fc2 0x13e459f87f289f3 0x1fc465980f101de) (w 0x73422487e7199a 0x97c0ea41cd9162 0x7360e687ea89f3 0x18a44b982b317b1))) (q (q (w 0x2d26249860692fb 0x1fca5a6c5090d81 0x13c4343823512fa 0x73645881cd085a) (w 0x1fe43f8856f0d55 0x25f62dd8b388d57 0x1a7c38c46ab8d56 0x257c38cc6b90d7a)) (q (w 0x2db61ad81cc96b7 0x70403285e90df1 0x2ce40318cb301e2 0x1f940e686ab16da) (w 0x25ca2f4c1cd121e 0x1f943f982851b66 0xd6c11a842d09e2 0x73448781cd0bd2)))))) (q (q (q (q (q (w 0x19e417341cd8fea 0x8445248898846b 0x23a411e81be8bd3 0x55c3f046ab918a) (w 0x2435584628df3 0x1aac023844c9493 0x292420489fd118a 0x2e2c67784630972)) (q (w 0x1fc459f816f09e2 0x102634288b10892 0x1fd420484f11699 0x11261ac81f88813) (w 0xde62ed864f06f1 0x11244de8a2b03f9 0x73406282ed0522 0x29dc57f44499162))) (q (q (w 0x11243f346ab86da 0x1fac4c287f28893 0x2812462c0c5199a 0x15c22384d102d2) (w 0x253c2cb840d0872 0xf8430a80f1118a 0x33343f587e10fe6 0x2222462c0c50d56)) (q (w 0x231434985970b26 0x33343f584d70fc2 0x1fe43f180c50d56 0x22c420481cd0892) (w 0x17ec33a8bc48893 0x18a44b986870566 0x1024278897d085a 0x198a224c4491162)))) (q (q (q (w 0x11222cbcca9047e 0x1fd420488b10f3a 0x73416386cc8813 0x70430e44498ff2) (w 0x328c3db8409012e 0x18c65980f10fca 0x102467681cd0fce 0x1b0204bc7f10892)) (q (w 0x13c42848097085a 0x17144ac8462812f 0x59408586750cf6 0x6bc32380cf0cc6) (w 0x322c31782690d0a 0x25c20486cd16b6 0x1fd4204890f039a 0x736696896e812f))) (q (q (w 0x1f8a204c7d1102d 0x36844e444499476 0x1834331840b047e 0x207211fc1b90c8e) (w 0x10263e884090c22 0x187604b8449000d 0x3694355c3b91361 0x12242e186c30d92)) (q (w 0x145449c80410902 0x35ca240c4d70b1a 0x1454020856b0abe 0x163449c848109ae) (w 0x2b6c364448189ae 0x1b062c689391b1a 0x100a3dbcaa508c5 0xaba21fc43f08e6))))) (q (q (q (q (w 0x34419b8913135e 0x22c62cf85ce903b 0x33a462c3830d81 0x23b44a78247848e) (w 0xb824b9c6290bb6 0x176c64d497d8cfa 0x187447689730c52 0x135c46284808c3b)) (q (w 0x25ce210800e8903 0xd2665d8349074d 0x261638f89811459 0x29041d486070b62) (w 0x26be34d8cbb0c86 0x1c7c0fe8631112d 0x1fe465d8c1d0752 0x102c4e448978c3a))) (q (q (w 0x6cc3b687d501da 0x27f608b855c9363 0x28b62358ad715a1 0x1c30884810fe1) (w 0xb9c1bd86c89493 0x182c306867d0c7a 0x24e428a840b01da 0x135c4148a778b1a)) (q (w 0x29dc4394ad18366 0x135c0d98ad11492 0xf9c64885f29493 0x1b14153845b0cce) (w 0x307c68e86c91a76 0x328c69689790466 0x242c05886f701a6 0x120441c838312de)))) (q (q (q (w 0xa9e003861109ae 0xf9e41188c51051 0xa9c43988c51075 0x70452484d707ce) (w 0x25c03188970c3a 0x380c3668dc4854f 0x8fc20580730f4e 0x3fc33e89c9001e)) (q (w 0x1db44d880ed01f2 0x13c428484cb123e 0x25c30e81b30d06 0x25c00386110fd6) (w 0x5943d5423f854e 0x31406986cd1a5a 0x25bc48580b10dee 0x70426b87e70706))) (q (q (w 0x247c04b80630c3a 0xa9c3f5861d0996 0x225c11f80070c22 0x8fe3f987e5012e) (w 0xaa43c586ad1805 0x26c441f828501e6 0x1452079c4d71226 0x163446289391cf2)) (q (w 0x2c411381cc854f 0xa9c404883916be 0x20744d880cb01a6 0x18c26b80f31226) (w 0x5cc05485dd0382 0x18a42fc83db17b2 0x2c630e85db135e 0x2c441789b107cd))))))))) (q (q (q (q (q (q (q (q (w 0x2a403184d7135e 0x2c611f861d0bb6 0x2c43b786291915 0x8fc30e8063076a) (w 0x3ce1a487f88163 0x7363f087971211 0x18740d984d714ed 0x1f9a11fc8970fe2)) (q (w 0x225c3f884d7118a 0x295a031c23f00c6 0x9a448e423f929e 0x1faa1f3c23f0693) (w 0x1fcc308823f0692 0x2c430e800719f6 0xf9a031c09700c6 0x354204bc4cb123e))) (q (q (w 0x7ec3238c8d1ade 0x18c0c787348693 0x230a031c61d0162 0x6043e940b182f6) (w 0x31321f3ce65055e 0x122c3fc448181b6 0x198a245c5850b1a 0xbc28345f38c8e)) (q (w 0x1ab620089d70c3b 0x9ae1ea826b11fd 0x1caa3c5c28305cd 0x94c5a247a7864e) (w 0x1eae047814c84a7 0xf623e9c5db125d 0x235a1ecc3d30ffe 0x1f8c3f282af02f6)))) (q (q (q (w 0x1ae23d3c7e70f4e 0x4fc67e47ff9536 0x6cc644413f99aa 0x1f545f789729013) (w 0x207633e867f0532 0x178408780810625 0x384373812f026a 0xbec34340818022)) (q (w 0x18344498d7c85f7 0x222c361837b0c7a 0x20a62c68a770cd2 0x31d241fc6751951) (w 0x3c16d82110312 0x2a820c4c0ff01f2 0xb6e3b682e7166e 0xf9a44bcbb10d75))) (q (q (w 0x1d2a461c3850772 0x1d2a195c32b0676 0x23ea46bc32f0682 0x23ee0c08ceb07ca) (w 0x1012484c289016d 0xe5c23a490b88e6 0x18bc62b88da872f 0x2fec0a987da88eb)) (q (w 0x29d42c287e111b7 0x335419382ab113e 0x1fb43f381510e56 0xf9c3f9491d80c6) (w 0x5cc28b87350822 0xaac15783850ce2 0x4fc17343e78782 0x14e440e83c106f6))))) (q (q (q (q (w 0x1cac19383e70fd6 0x18c3f687e70366 0x3cc3d387e5123a 0x4fe3f487e70f4e) (w 0xaac141866b05b5 0x1f9c0d9872b064e 0xb6e07687e50f4e 0xdc41d3829705cd)) (q (w 0x1fe445b8a2d08d6 0x6cc09f80ed05b6 0x20a209fc7a70fce 0xa1c15542db8366) (w 0x1f9c16d80f287cf 0x3ce3d3813f0fe2 0x18f41bd87fd0c1d 0x146446a888b0816))) (q (q (w 0x1dfc3f8848b0a2a 0xe5c3fc82ef0366 0x23946a5809c827f 0xb9417183930532) (w 0x3cc177813f01da 0x1e9c3f381b30a12 0x3ce56d88d4813b 0xaba09fc0db13b1)) (q (w 0x2e3a1cbc33512d2 0x316c231446b86aa 0x122e45885d5092a 0x8cc23184650e21) (w 0x1b1421385910b26 0x1a3c34e8a8111c2 0x3c35c819f0706 0x25bc07880ef0102)))) (q (q (q (w 0x5943fc813f08e2 0xcd41948327116e 0x18c3f683370fc2 0x1a6c66187f88103) (w 0x222c46245178d1e 0x1ae23d3c3830b1a 0xc9c3f487f10a2e 0x2743f489270102)) (q (w 0x33ac69640818fca 0x18dc01f82330fe6 0x257416886f70d8a 0x7043a0837b072a) (w 0x1ae435e83010d1e 0x249c37a832707b2 0x145e3f28285058a 0x1fe23a0ca1708c5))) (q (q (w 0x2742dd86990a2e 0x2a444745178102 0x13fc3618bb10c7a 0x19dc347869f17de) (w 0x151c35c86bd152e 0x18c3f68509085a 0x118a40ec7f10b1a 0x182420c89a90c72)) (q (w 0x1a74361863d0c0e 0x1af454b868f0d3e 0x163440e87eb0d72 0x5441ec46398fe2) (w 0x1f4c3f584b10b86 0x311450087f30fb6 0x163431c87e30602 0x20403187ed058a)))))) (q (q (q (q (q (w 0x249c19388eb02e6 0x2743f285170fe2 0x1b0228bc081133a 0x1462360c58d1116) (w 0x10e07882d30086 0x223e2dd86f50915 0x18c458cc970fd9 0x247619386b8918b)) (q (w 0xa142c685d90556 0x1f9404e88c50fe2 0x1a64040409d8a2e 0x8c2040c09d0ff2) (w 0x183204ec6750d1e 0x196432a81e71ade 0x2852118c5d10e6e 0x198c07f85010882))) (q (q (w 0x191c3b6867b1a4a 0x2d6c1b78b4704d2 0x11060d9872b0fae 0x118a28bc25f03ad) (w 0x6e45ad43fb87f6 0x19f407f8714918b 0x594515876b0216 0x1c5632381b903ee)) (q (w 0xf6c2058d250fa9 0x14423eac43d0876 0x144621e843b07be 0x2cb248fccf70871) (w 0x146446a894d0912 0xf660b883d892d3 0x353c4468a0b04d5 0x1c52135c367026a)))) (q (q (q (w 0x9ac6684715860a 0xd9c0b88c0f0d72 0x145411b888a84d7 0x2b7a446c96911aa) (w 0xf6246ac9070216 0x244e543d986ce 0x198c6928493080a 0x9a4067862f0c52)) (q (w 0x25ce1ed8bc892d3 0x322c3eb81af12d1 0x2d6c32386850a7a 0xd9c3ff8c0e8a7b) (w 0x2d6c22087148faf 0x1c560cf82de8883 0xbf23ffc3f10a09 0x14f634387d70a7a))) (q (q (w 0x1a6c65d8ba71951 0x104448f851292d3 0x1e1c375894d0072 0x167c231846508b6) (w 0x1d1a48fc5850b52 0x14524a6c2a902ea 0x357c3a349af89ba 0x236e0a888da9363)) (q (w 0x1b9c3eac05b0fa9 0x97c12e87e30e96 0x2fec2e887db0952 0x1b9c25787d49397) (w 0x9743f1874b0e22 0x272c0b487db04be 0xf041e2838506fe 0x18c3f6891f11b6))))) (q (q (q (q (w 0x137474d888c84bb 0x19a458844af8b22 0x164c2068d5919f2 0x18c3f6825d0fab) (w 0x1fcc3b787e284bb 0x12bc12e86110c2e 0x1f8406680c7066e 0x31428482c50882)) (q (w 0x1fd403187ed0102 0x9761da842d0fca 0xaa44bc81c3034d 0x1ce406b83371be6) (w 0xa1436c86dd0e02 0x23520e1c96f0706 0x1f84193891d02ca 0x70c00d80cd0552))) (q (q (w 0xa1423880f101de 0x18c040825d0fce 0x12a4288425d8fca 0x247c5fd85d1088e) (w 0x1f5421680630fda 0x31c30b87f3095e 0x1f843f18c9d019a 0x314162826b0efe)) (q (w 0x18c3f687e50102 0x26a4118426b82d6 0xe541eb80330602 0x45c1b286591762) (w 0x1ae435a8bc50a0a 0x118c34e84e50aba 0x5ac08585d1098e 0x2e3c32386608463)))) (q (q (q (w 0x1ad435e869f14ce 0x167c2e284630c5e 0x223c085826b0462 0x10b412e87e902d6) (w 0x1fb404080c50a12 0x28e2118c7f500c6 0x1f3c2808a5f0cf6 0x31411887eb0a72)) (q (w 0x1fb43f887f90102 0x1c0406b423180c6 0x6c154425d8db2 0x1f4c3f9426b84ba) (w 0x361a220c17302f6 0x5843a244af89be 0x3b43ed8b070a23 0x13541ed8515117e))) (q (q (w 0x1fb428085070cfe 0x225449c455d80c6 0x223436f8041071a 0x15743f080cd018e) (w 0x163403187ed018a 0x2bca1c6c617058a 0x157669385c30ac6 0x142421685470719)) (q (w 0x20a21c6c7f50b76 0x19c415445c5918a 0x1caa153c337054e 0x31c15346d994ce) (w 0x11042e287e1019a 0x1fb416d87e30fd6 0x6e436c87e900c6 0xb6c3f1838d1052))))))) (q (q (q (q (q (q (w 0x1aea153c7e50102 0x19dc15483271872 0x1404008801b0a0e 0xe363f680c504ba) (w 0x25841c483871361 0x16ec40e86c1064e 0x1eec3f946d9850a 0x22941ed861f0c52)) (q (w 0x1b643f186170a0e 0x3340e186e10fd2 0x14242168547071a 0x16ec03187ed018a) (w 0x1fd42c68043095e 0x111439941c3850a 0x191c0b986630c1a 0xd5453382a91352))) (q (q (w 0x9ec31c832706ca 0xf4413688fe871b 0xc0422082a9064e 0xe0c3f4838d0fc6) (w 0x70c3f586c106f6 0x16ec15387e7050a 0x18c3f680810462 0x14520e1c7e50ff2)) (q (w 0x8c612e8e9909be 0x1b240cf84911271 0xe0c2c6892d1116 0xe3602e81d2854f) (w 0x20a4446819f0dbe 0x33406382c50b1a 0x18540bd85c50fc2 0x33b43f18c9d0fe6)))) (q (q (q (w 0x20464b87f10fca 0x1a14341839f0ff2 0x11060e180630fda 0x36aa153c285054d) (w 0x6844ae44458242 0x11142ae46398712 0x163444680f10dc2 0x1fcc06380cd050a)) (q (w 0x1fa446982fb193a 0x1f9c29e87e1054e 0x1a14343839f0882 0x325c3f886830fca) (w 0x31403187ed0386 0xc3c040c7f90102 0xa9e63687e08387 0x32ec163891d06f6))) (q (q (w 0x70c3f886990fd2 0x2820e1c0810d36 0x125c23140a18116 0x3c455842c788e6) (w 0x11064fb8daa861f 0x5ec3e389f5055d 0x1a7c3188554888b 0x1b9a29ec6b90d7a)) (q (w 0x13fa2aac0c7019a 0x155446b455d880a 0x1b061428daa8aab 0x2b62066c0cd19d5) (w 0x2c236cc2af0512 0x12fc33046df818a 0x19b451747338fbe 0xbd41e8474589aa))))) (q (q (q (q (w 0x61c15d476f84f6 0x11b41ca867905ea 0xd8413d82f50ede 0x18c410a866088db) (w 0x1f3e31a84628edf 0x14f23eacbb109fd 0xfea3efc16306ce 0xa865e282a10d3a)) (q (w 0x1fa240ec9690ff1 0xf6c3dd488d98c6 0x19dc30f85050f77 0x223e19386b90d7a) (w 0xd3a245c3cb0915 0x19821a7c505018a 0x225625e87370942 0x17fe2ff8db10a09))) (q (q (w 0x1b52462c59d1481 0x12f42d386490b2e 0xeee2dc83ba8b2f 0x118c085c16b0215) (w 0x23fe47b869d11ab 0x19dc1b08a7d1641 0x18bc47f491d91ee 0x1fe247fc3610d7a)) (q (w 0x2aa40d1479d8f3a 0x118c272859d0a0a 0x1a6c2cb87b10a72 0x68e18188a91746) (w 0x18bc5f28aa7057d 0x140445285070cfe 0x167630a8dac8b2f 0x306238cca670e31)))) (q (q (q (w 0x31a40fe47b18746 0x19d434f80a90e3e 0x2fbc2ae40a98c52 0x2a605482a08abb) (w 0x194c0dd84270c1d 0xa8605c80e68377 0x109e29c84c10b95 0x30d2452c2e91c49)) (q (w 0x1a1c4768c9d0cea 0x157248fc629178a 0x1af435c862f0cee 0x12f4574448b8916) (w 0xfec3e78c588abb 0x258667d823e8f9f 0x2a7a4d8c3870e95 0x1b9a1ddcc190776))) (q (q (w 0xa2400e8b430aa2 0x1f1c1578671050e 0x272e309817b1b56 0x2024ecce0b1029) (w 0x223a4fac969053e 0x28a46228dab018a 0x2512447c2851042 0x27de0ab83371396)) (q (w 0x1f524cec99d109d 0x247435e867701ca 0x1fa4309836111ee 0x1a0c28480810a8e) (w 0xcaa3eac9690fc6 0x33ec11f8d41044e 0x349c25585630f06 0x393250ac1570b86)))))) (q (q (q (q (q (w 0x24e2514c5630f06 0x17d42f7842f0cda 0xcac1e28b030402 0x33ec11f82270e22) (w 0x15cc2e184ab0f06 0x1fec58281570ac6 0x142435488211032 0x28a43f0442f8c22)) (q (w 0x78469385c30956 0x163458286f90b1a 0x1f940f0842f0ff2 0x10be4b489f50faa) (w 0x349c2e18cd71451 0x1634582880302ae 0x205c413885d03c2 0x1f544fa8969085e))) (q (q (w 0x1d0c02f8db8885f 0x8cc32087c30dba 0x222c3648d8d1ab2 0x25041c184af01e2) (w 0x18428b45ef960a 0x1fcc21787f08a2f 0x349c56c8876885f 0x187c22046dd80c6)) (q (w 0x5ec35c88a9064e 0x1152220c6130d36 0x154405586dd15b2 0x2c406287450a2a) (w 0x5ec30980631a4e 0x110622087f888ab 0x11044ce86991049 0x39d44ce46dd8fc6)))) (q (q (q (w 0x1afc04046dd8dba 0x6ec2314081853e 0x374072862f001e 0x8fc35e8a970d3a) (w 0xd8467d88f7123a 0x2043f486130fca 0x38c3f040818fc6 0x1b723eac7e50377)) (q (w 0x223a040c7f30102 0x276441046dd92d2 0x20ba220c6dd0882 0xdec65d46dd92d2) (w 0x78445b8327054e 0x20422087f90dba 0x8cc2448b64854f 0x1b244e082cf1272))) (q (q (w 0x24841c180f11116 0xef44e544418b1a 0x1b767278230877b 0x1b746a388c31381) (w 0xef44b581d70076 0x184c0bd89f708aa 0x11042c680630fc6 0x171441143bd885a)) (q (w 0x335c51487e103c2 0x163458285c31a4e 0x10b422083bd0fc6 0x1f840f087e48883) (w 0xa9c1de844102ae 0x1fc43f98081085e 0xa9e1fb8d6a8103 0x18a41b0836515d9))))) (q (q (q (q (w 0xef604087e911da 0x170c1e284a913c1 0x110625f87da885f 0xdc40af826f0fb5) (w 0x564220876f0cc2 0x1634361863d085e 0xa7c1a783fb0ff2 0x19dc31488bd076a)) (q (w 0x2f1434e869f0d1e 0x14120afc8ed064e 0x1cca15cca730572 0x19341e2825104be) (w 0x38fc0ab82b907f6 0x1aa440f882f12c2 0x19dc45e86290bba 0x23b41938bc50d3a))) (q (q (w 0xd3e0af87e48573 0x1b0c31e86f9085d 0xae41a781e10b1a 0x23b4347832702be) (w 0x2041de8629178a 0x9bc0fe40818fe2 0x1f840aa87da82bf 0xae6257825c82ab)) (q (w 0xd3e55c8bab0269 0x1f1a1b8cd2f0b05 0xef60bd8dab0db2 0xf12040c5bb0101) (w 0x1b0a19dc33b04b2 0x19a4445805580aa 0x14540208d72885f 0x48c49340418a26)))) (q (q (q (w 0x9ac4934125824a 0x3be0778dd884d7 0x183a220c37d0e85 0x12ec63544558cea) (w 0x9ae142826a8a2b 0x27d42c1ce750fc9 0x27d423687e48b8b 0x1fe2236c7e90102)) (q (w 0x11b623685c50f4e 0x253a2e2c3f50899 0xa44175836b0e12 0x6cc1d382de8c1f) (w 0xbac3078d61030e 0x11b43f382910102 0x1f9c16d8080874f 0x1f941d387f908da))) (q (q (w 0x1844405408193ea 0x258413485f285b7 0x25f40ed82e6874f 0x23fc3f4446d8cfa) (w 0x19364d185d08c1f 0x11d2040c0810fe1 0x15742fb44758a72 0x11d629c84cb08ea)) (q (w 0x112a2aec4e51371 0xb9a229c4530092 0x5ac66a45f781fe 0x2a60548bc48db3) (w 0x10aa36ec3931389 0x1c26303860900a6 0x183e0e1860f0101 0x1f842f7858511b5)))))))) (q (q (q (q (q (q (q (w 0xf043f187f30fd6 0xc9c3fc85ef8706 0xb140d183031512 0x70c04081e10d06) (w 0x34920d1c60f076a 0x2d1c35a85d712e6 0x258467d87f315ca 0x4f412747338386)) (q (w 0x1ccc3f3413d85ce 0x1e7404041a38346 0xc0c54483270bde 0x2040f08683058a) (w 0x17be30783b50386 0x1cac30682b51431 0x258432381bd0522 0x3942f787e7001e))) (q (q (w 0x68e0e181a301ba 0x68e0d184750101 0xc0c57f8b47129d 0x14042cb8bbf0cf6) (w 0x17da23accfb0a72 0x7ec4b04597837a 0x35bc15981e68bdf 0x191c25e860d0692)) (q (w 0x1ae44b083a70e3e 0xd2667d85ef1352 0xd2433a80cf047d 0x142467d85ef1352) (w 0x68c11fc1c30102 0x6cc1758d948693 0x68c04b8348874f 0x10220d1c0810386)))) (q (q (q (w 0x23ca0d1c1a3047e 0x198c11e860d0842 0x25840b5864708ea 0x25c3418cd50996) (w 0x20604081a30386 0x91a04bc0ab04b9 0x2044a785db0c52 0x20604088ed0386)) (q (w 0x28e4449824103cd 0xa4c00789a903fa 0x2043fa41a3852a 0x8fe3a7826083cf) (w 0x1442120c58d1429 0x904494424784b6 0x70c343829f0fc2 0x70c0f087e30fd6))) (q (q (w 0x78640e81e70fe2 0x79c0f0888d0385 0x1b1a0f0c1e7192e 0x7f2120c697070e) (w 0x1a8c5a386071302 0x297436886750d42 0x134a12dc39d0c86 0x3941d6426182f6)) (q (w 0x11d60ac89ec8693 0x299c1e68a4d0cc1 0x18bc35e8d4d0796 0x134e3228a68879b) (w 0xb82307c10313d5 0x138c2a4472b8206 0x1d3e0d08dc08e67 0x1e1c733856904b9))))) (q (q (q (q (w 0x167c2e6476f8dc2 0x181c02981be8f3b 0x287c53147fb8c12 0x1e921aec35d1442) (w 0x31c23d2c8630996 0x18c4368919026e 0x1a142e785cb0f4a 0x205e04087ec8f4b)) (q (w 0x31c43f7481980c6 0x173c3d28819026e 0x4dc48c87ee826f 0x1fba09bc7a51032) (w 0x14b43f647a5902e 0xc123d2c1370f4a 0xb840d582451af2 0xb9a1d5c3ab05ce))) (q (q (w 0xd945e5481980a6 0x23413a89ee903b 0x129444982e6903f 0x14ac026881f1122) (w 0x45c1cd8103029a 0x166c48c84e908c2 0x281c3f6404d82d6 0x12962cf87a4822f)) (q (w 0x70a026c04d0fdd 0x136026869d11ee 0x27923d2c0630fdd 0x207e0e1839905d2) (w 0x282c1e94823978a 0x2bd41748361032a 0xf2444a83fa905f 0x299c3598a230bfe)))) (q (q (q (w 0x19d41cc804d06ca 0x23b433b882f0cf2 0x5ac40f88230fda 0x2bd41b08a428733) (w 0xba471285ff85d2 0x1af44688bb08d67 0x2abc1b287ed1a32 0x1fbc14c800b01fa)) (q (w 0x39c280481f8732 0x1fbc271852d1646 0xe6440f87ed07b2 0x284400743d98d66) (w 0x122c61e8b591726 0x134271852d1646 0x168439b448b8fde 0xf6424587ec8d67))) (q (q (w 0xf2c35e43d98732 0x122e17889fe8797 0x1f3c2d0852518a9 0x1fbc271852d1646) (w 0xe641ec87ed009a 0x127433043998efe 0x1f3e3d2839887b3 0x107c2928027001d)) (q (w 0x168429984b7082e 0x1f3c24587f4804f 0x1fcc05887e4882f 0xe64366841f8fc6) (w 0x1dfc45284170812 0x105c204841e8733 0x118a20bc77f114a 0x31409a847b0d66)))))) (q (q (q (q (q (w 0xd9c6078171082e 0xe663e7804d0732 0x1f3c50581031cd1 0xd9c607863702e2) (w 0x4bc0148086882f 0xeac53340298262 0x40c0a58e690232 0x105c2d2816b0736)) (q (w 0x17fc3e7848b009a 0x16845e041198732 0x13041e643998a66 0x1f3c08c8533142e) (w 0xeac01384628757 0x9e02687cf0232 0x2fa2026c59b026d 0x1ad208cc5a502d6))) (q (q (w 0x108c3034137951a 0x124428943ab8c9e 0x9645d743cd973e 0xcf41968d20882f) (w 0x122e2d18a86883f 0x12463ae805304a9 0x26fa25bc3fb09fd 0xae411844c18686)) (q (w 0xae62b0845a8463 0x1802292c0e311f1 0xaac0b9866b12a2 0x217a2ffc339055e) (w 0x238a359c0630102 0x1534289477f8672 0x11bc6a947cf89ba 0x16564608594903f)))) (q (q (q (w 0x28da411c5a31285 0x34c54a482f8d36 0x3792436c2850196 0x168c4f548778196) (w 0x223e0818c80911b 0x244244ac8b30855 0x22966d783270cda 0x136a454c1030bd1)) (q (w 0x261430344db81da 0x190c33a86a10d46 0xe841bb48b39482 0x2821bbc31703ee) (w 0x108c26940a180d6 0x1876019861c8743 0x27e0538499013d 0xf12053c96d155d))) (q (q (w 0x248a24cc20f040a 0x139c28148b785de 0x2306198874e8a07 0x4d22e6c5390b99) (w 0x2e3a096c12d0632 0xcfc62741f983f2 0x1cd41f68bda8633 0x230e2cd8c7087db)) (q (w 0x79246dc5af07f5 0x392247fc2f504f6 0x14dc3424911883a 0x248619f8c20923b) (w 0x2892491cac11739 0x59c1eb416d82da 0x250651e82809253 0xc8a4a8c35307a9))))) (q (q (q (q (w 0x16dc59d496d8182 0xd8c323899a92e7 0x9b41a9436386a6 0x26540b1897d9442) (w 0x18240298894930b 0x267666685db14d2 0x181c30480531315 0x240e33e890280a7)) (q (w 0x144a05fc0c1017d 0x271a060cb9f1462 0x2f6a4c5c26d14ce 0x26fe1fd89b98c56) (w 0x24ba4e2c1030a55 0x124421549c78322 0x18fc58049cb8eba 0x17c41058acf0c4e))) (q (q (w 0x19dc35c49d98bda 0x26ce4d986c693c3 0x250a4f2c27f1995 0x1b1a4f6c6490b66) (w 0x122421a405580aa 0x27be2c784ab0d86 0x10d421e803d0829 0x22a60b088a8882b)) (q (w 0x1712293c4290a4d 0x22822e2c06d0836 0x40429349f781c2 0x30e08a80c28a4f) (w 0xf0a08ac2070be9 0xf0a503cdcb158e 0x22c0514a158406 0x10062008b0c8147)))) (q (q (q (w 0x140250bc3831905 0x11e42014a1f9a56 0x1314050402d805a 0xb9c44881469447) (w 0x2682448c297021e 0x221c02a8e2b046e 0x268634885911a3a 0x2e321f5c01707d5)) (q (w 0x1e6a512c42b0936 0x13b44984a298842 0xaf416e86ec9263 0x92c17346ed8522) (w 0x10aa515c1b9143a 0x1274517c46314ca 0x13ac00685db0c16 0xb6415e4a3189da))) (q (q (w 0x100a51bc291062e 0x17f42fd84770f6e 0x176c2ad88850566 0x13ac27386770016) (w 0x182205ec4ed017a 0x2ec05e8a371462 0x3f451740bb8bb6 0x182c30482e7093a)) (q (w 0x1a0418f86a5001a 0x2f62ed82910176 0x17f42fd84770f6d 0x2e444282b70622) (w 0xc7c05e86ed01ba 0x1a04191831b0d4a 0x2ee14885db0176 0x176c0dc8bd703f9))))))) (q (q (w 0xadc63f40bd8176 0x2e451582e303fa 0x176c05e80bb0522 0x17ec11082c08647) (w 0xc8c3b28221832a 0xa442ed80bb017a 0x252c18883ac8177 0x13bc52a40bd832e)) (q (w 0x18b423082c103fa 0x252c2fd842b0622 0x291a191c009032e 0x150c007860b009e) (w 0x2ec14885db017a 0x75b 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,66527433515093),(16,7674638256168252850309),(17,869299194305134752),(18,846777897163235461),(19,139103321989303),(20,61662153550824910076723344),(21,98967322140813),(22,116561655931021),(32,28413077566735306117972040),(33,423386197420032007),(38,1139534415481471191),(41,1071980968544747697),(42,1648387290794016846),(49,16979255381),(50,761165517469425729),(64,139102516093015),(68,1148519072331612326),(73,475426708082689692630238068884),(75,3099179117818564100100),(78,137999850397758),(79,7637744768020833730696),(80,7674750846158937096327),(81,7674638256168252833927),(83,7121271975400315388054),(84,139103590588585),(88,9334520931187173957652),(93,125906363785363),(94,69219342056123125189722245),(95,5152356029419529088894435685802139),(96,8338500347195179065426),(97,968376736168444051),(100,237713202851774116047855476780),(102,454892702778236933),(103,15168037030),(116,1139527816062607517),(119,1787976884513071108),(121,4685896380920719794198),(131,17114808510),(133,15101190337),(138,3984965149812410785837),(139,136904298659924),(140,123709488177345),(143,140202699505868),(146,30240126803997),(147,35738288889877),(148,572024227247915055),(150,623979814880775734392358338700),(155,9335115469570778382486),(157,1004406081533935756),(158,589316889428582774217918169249),(159,959370085461631123),(161,1004389038701052044),(170,85771571437601),(175,102266461061265),(182,869298094524833937),(183,10469777493),(194,1819489987813892140),(196,860288145484341384),(209,68310987335820133870633092),(212,1992455546985175367684),(214,136904365695073),(221,117110136283164),(225,16980017239),(228,490925348289396781),(230,9334881264245931032604),(240,1139527817136242775),(243,139104865656919),(244,828762948495523990),(250,220455974060076),(252,68915893008024212008738984),(260,986376289861664908),(262,69219342056131922356371588),(264,12819292332),(265,8707894651362471190696),(267,1067459227310989472),(271,10470006869),(272,8449626698792509481108),(276,4501446954583073415221),(280,28412966872730374338822148),(282,1130507972356915350),(285,5841571674519511303467430418939912),(287,2140043014223769698320),(288,69825297080375),(291,1139511321575981201),(292,75566202636138020875944082),(294,1017931176953110671),(297,571992889958408224),(298,17114636454),(301,17114341559),(302,3099179116718851145732),(304,3726683702386955296809),(305,2361444477154332344336),(309,25389656068923176257732614),(314,106115355779217),(320,136905171419233),(327,106113677393948),(334,1121500773102297238),(336,810733704968315012),(339,959382182841196677),(348,1837537373954097228),(355,131406270963909),(357,69827377356839),(363,125909249663172),(365,8412417925680925843484),(381,16711688361),(390,15101313169),(391,391843407506776071),(392,8449626715836416032917),(393,12483657775),(396,562985690770677777),(400,15101313040),(401,38053735733816059364589012919568711813),(405,1819489987679600669),(413,292758717542432797),(420,8449568153646822473861),(422,125907236135081),(423,4624916812542544200404156116344980),(424,1031430430090764457),(425,106115557081245),(429,16711491638),(430,1013416031379955872),(433,9298185939980211585181),(440,4575197900431155626012),(441,140203706269883),(442,1135012671898681500),(443,9408974489714014150812),(444,140204444524751),(454,3837251552646923583495),(455,3837283095438648598535),(456,382838957366747165),(458,12953575596),(459,292763115857379348),(460,1013428127551529120),(463,119305065365576),(464,15369691343),(467,104465887043753),(469,140202900906191),(470,1031440875249918133),(473,110621398517215331566993468),(477,17114456236),(478,2109620688057955812204622354128902),(485,1139540461050339489),(486,6124891058350032871506),(492,1062963875161890992),(494,16913268821),(499,32989308690452),(501,11953868503918762827785),(502,76473265985268962800763049),(509,1031444175731146949),(512,1031442526463230085),(516,1026930677478531177),(521,125907840344228),(522,98531291608713162979352644),(523,562985690569449504),(527,314474552415622775944287592494),(530,8191322758109539254407),(531,1013431976244912329),(535,1648387288914878542),(543,954878033323925636),(544,14499433610549794291756),(546,65289853040595266313822249),(547,109960826789897),(548,125355600846953),(553,972891882211803271),(554,138004682817702),(555,106115288703030),(557,224306412503116),(558,1148556458747240655),(563,36875927252429983414059058),(565,139101174472881),(566,8375677594009993519254),(568,571992890495377430),(570,436884902009708561),(576,118761551274131),(581,1148557008301646014),(583,1013415480079679516),(584,17114636423),(586,123709555335328),(588,59927746158624),(594,1139534415480692820),(595,14430101649),(598,436900846203306001),(599,51682885427219),(602,1013416031379972253),(603,8449590689239293116622),(608,562979093835259945),(614,7711207437308577259537),(617,15369625798),(620,3136320334185749331972),(621,968389381893906455),(624,14757823148216879308818),(636,3837215523849904463880),(641,972894630655205523),(648,1139506373773656209),(650,972891332455571592),(651,3837251565841264443409),(653,3726625148993387438100),(655,8301989711202689261700),(658,1013428127954018461),(659,118761685926023),(670,139101174464672),(673,7342632904285098229892),(679,1076477972109123721),(680,3837314625581896466439),(681,846777347407683732),(682,2250741493063529701382),(685,619038331847659695132846284983),(686,140202431127709),(691,824256600089084054),(704,1013397885142433864),(705,17114832948),(714,3542202753600629358668),(715,104465887019143),(716,4649007398023202455628),(718,454917443333464069),(738,69218862422775455957721223),(742,8302034749398523125920),(748,1130540404191273054),(752,1819489987679658030),(753,4612176966317611827237),(756,67102135271650004267352209),(759,16980074677),(761,13960085679),(763,855784546461073543),(767,8449491560009778503700),(769,12953329692),(775,1013431976379195575),(782,118761551339653),(796,571987392802971689),(806,1013431976580464800),(836,136903694672053),(841,391858252457369607),(844,17114833089),(851,123709488177287),(853,4538191810746502094868),(854,1031448573979041925),(857,1139533859148005463),(864,454896551404675113),(869,1144000075715584085),(870,98966516178965),(876,123709353959617),(877,83019436843078),(878,9224241334949502181530),(879,9334723594822894395433),(880,218254266122244),(881,869298093920936096),(882,213858904293420),(883,222652312633348),(884,3318039),(885,224851335888900),(887,18438258778623220931403782),(888,3252489),(889,140204511576239),(890,12953329760),(891,47832917008403),(892,85768417058849),(893,3350797),(894,125907236200617),(895,722987208486467894123423760388),(897,3252501),(898,30225285519868054475153412),(899,3318037),(900,1071980970491101384),(901,1013408883010084885),(902,3252503),(903,6494042131851214160008),(904,3320765255823988736044),(905,3350807),(906,855785096552529959),(907,15033409621),(908,16980123822),(909,3318043),(910,3350811),(911,12483698857),(914,17114833118),(915,3318049),(916,3350817),(917,968378385838825650),(918,3219749),(919,3252517),(920,855785096552431751),(921,9150593986187910340808),(922,16980418724),(923,123709957988512),(925,3252519),(926,95669055627419),(928,8302016736649146867872),(929,216057927548972),(930,7858979565326503141412),(931,217707194990636),(932,14757656497436332810258),(933,222105241501740),(934,224854020571180),(935,17531453724441157293981700),(936,17114636327),(937,213861052039244),(938,216060075294796),(939,220458121805900),(940,454899300049502253),(941,9335178527113125241013),(942,17114636486),(944,3350845),(947,16711688244),(948,140200685346901),(949,101167352086678),(950,100616858026134),(951,37781809897317778159878148),(952,1148557006488395829),(953,139103590695085),(954,3318085),(956,1148548760823390391),(958,3252551),(959,562985691240636452),(960,37479061866046405432614940),(961,222657145061452),(962,14647120165776485146642),(963,217709342736460),(964,26643038307),(965,855784545655636019),(966,26374602851),(967,3542180230654153293840),(969,139103590424733),(970,27112800355),(971,99515802632220),(972,105015239254048),(973,124258102993031),(974,1013430327178821792),(975,3318109),(976,3837359656632313847816),(977,100617462030486),(978,16980295765),(979,572010484829003831),(980,1139548158437064877),(981,8191286718314249896081),(982,1324092927747874822),(983,3984965149811403989012),(984,17114456257),(987,124259445342409),(989,7268503610982702424105),(994,1324106122894049299),(995,3837377668281373466665),(998,959377234770149510),(999,6107619398),(1000,1026930674324283433),(1001,125908377215140),(1002,117107988004892),(1003,1139547607875690593),(1004,130857253478605),(1007,16980123805),(1021,1071980968343355560),(1022,1022421581367271590),(1023,959382183109795988),(1028,8338892201600419700870),(1035,139096341798996),(1036,7342659925882862485639),(1038,16980123821),(1039,4021822603116570853404),(1041,1148557009174143191),(1044,824249999797526615),(1045,139101174472756),(1046,16711688375),(1047,140204712960188),(1055,139103456190638),(1067,72241656614175693541277830),(1078,25995041347460474903633926),(1083,1787975784867209222),(1089,828761848849604741),(1090,855785096552554646),(1091,69827377741886),(1092,51682885672982),(1093,69825297276990),(1094,1148541614467752086),(1095,1148536114761842854),(1096,510088727061914898414886371472),(1097,15973376166),(1098,8301998713454074265734),(1099,76473782489592829501210756),(1100,67102135280663800793243798),(1101,123710025089228),(1102,1076480171400708268),(1103,51682885394454),(1104,959353042293014660),(1105,138003206545556),(1106,626429095676337548451893452820),(1107,34088551882774),(1108,8191322743263783526545),(1109,6936791011218812985484),(1110,1013428127551529110),(1111,7969952822025367494789),(1112,16711950420),(1113,17114579113),(1114,119305065463880),(1115,869295344739205256),(1116,1116981226327769152),(1117,51682885673030),(1118,17114833125),(1119,3837359656632179826705),(1120,2535452245765937192140834678652932),(1121,1013430327178879126),(1122,140204511600859),(1123,17114325164),(1124,1148519072331514006),(1125,3837377677628094578708),(1126,1148536114828992690),(1127,101709120978984),(1128,118211795820694),(1129,101712879157288),(1130,123709689528513),(1131,1819487788119474205),(1132,101716972797992),(1133,8449613206687674122437),(1134,140204713017532),(1135,999917878962102407),(1136,572024229194113079),(1137,32989040255012),(1138,106115355779241),(1139,972894631259349140),(1140,13893181616),(1141,30240126828564),(1142,16980418748),(1143,7932928714643804070023),(1144,959370087072440467),(1145,117110136283270),(1146,828762948696719423),(1147,139104999710901),(1148,123709488275604),(1149,3837377671029682503685),(1150,1031444175261343941),(1151,869294245227577508),(1152,27203967239142594794635270),(1153,75566239417022981860630685),(1154,105015844151461),(1155,16980222140),(1156,3025504733163744821267),(1157,1026935627428962436),(1158,16912228437),(1159,16711590057),(1160,1013428677844213956),(1161,47834460618772),(1162,69825498669118),(1163,63777626210742464689619076),(1164,1139534415481462938),(1165,46733808001044),(1166,16711868617),(1167,139104932896936),(1168,4686035980413466574877),(1169,122060287959172),(1170,292763116192899092),(1171,32989040254996),(1172,869299194036617361),(1173,571992890495336480),(1174,571992890495352870),(1175,1031448573777617060),(1176,1017933924859789459),(1177,972894631259349128),(1178,562979093835186205),(1179,16711852233),(1180,572010484829143110),(1181,201766424133708),(1182,499949041896489006),(1183,743151116342337574),(1184,1148554810150600801),(1185,140204713033950),(1186,292763116058705949),(1187,436900845800923153),(1188,76469022657601429519638569),(1189,1031448572972146821),(1190,119685870012375052243550249),(1191,139100905971886),(1192,7121298993149788815517),(1193,30226466255621554296102916),(1194,554002134774620196),(1195,572010484829167686),(1196,1126021967331868829),(1197,1139536614974398628),(1198,34088551882790),(1199,139100905914525),(1200,16980025518),(1201,828762948898046100),(1202,1139540461050372272),(1203,1126024165750956215),(1204,2089213),(1205,3837377660034230853670),(1206,1017931177758515355),(1207,571992890495377446),(1208,139102046765213),(1209,140202162528413),(1210,140204511707351),(1211,14228103265),(1212,69822679752751),(1213,16040804556),(1214,869295895031840925),(1215,16711606453),(1216,1071976571437711533),(1217,15973613741),(1218,12953518237),(1219,16711868629),(1220,423386197419933718),(1221,139103590424753),(1222,1013428127618637984),(1223,140204578291884),(1224,120411020517526),(1225,106115691421853),(1226,106115221553309),(1227,3726571094801937383432),(1228,118210453495989),(1229,1135037963283333292),(1230,9187550531327853510816),(1231,1017933926738911410),(1232,38388006868658303766339628),(1233,123709689569486),(1234,959367338091946117),(1235,846777897297813668),(1236,102266125492391),(1237,105011884277870),(1238,8449437548707872874653),(1239,51683154124822),(1240,14905541203348301398060),(1241,38387379737914290452594750),(1242,106115557138606),(1243,103915996954781),(1244,15369609412),(1245,139103590695076),(1246,828761849185280148),(1247,1031444175731146957),(1248,69825297104947),(1249,140203706245310),(1250,999917328870719671),(1251,8449626716386238996613),(1252,47834460635158),(1253,1148543813423841480),(1254,4686022485559046840364),(1255,30240126844950),(1256,118761551708181),(1257,136903493492920),(1258,391851654179504150),(1259,1031448573777313925),(1260,21104009726730516808828613063193690170),(1261,572010484829044787),(1262,855785096552300595),(1263,1031443076219117701),(1264,16980271292),(1265,117110270566547),(1266,869299194304897169),(1267,986391683225854100),(1268,562996686222671901),(1269,1013431976379195542),(1270,140204712845519),(1271,38387896246746154290192452),(1272,139101174489277),(1273,140204511707361),(1274,16979255349),(1275,117108525670534),(1276,1139536613296578748),(1277,15973589168),(1278,1126021967331868859),(1279,136904298913976),(1280,106115490054289),(1281,1139516820946346144),(1282,936844940499099784),(1283,122106193677446371126640672),(1284,15369552038),(1285,106115691372716),(1286,6936754982421794029713),(1287,123709756727497),(1288,972895730301067411),(1289,968374535333134468),(1290,292768064733552672),(1291,4685909879623900274705),(1292,896317493198864519),(1293,1013428676904648840),(1294,130857253134511),(1295,959382179283927126),(1296,106115490054304),(1297,7564070381716679786631),(1298,77078245336349749439611014),(1299,8781505959783715618961),(1300,124258304319623),(1301,1031424931928596630),(1302,140204712583325),(1305,846779545021554836),(1306,819750800968704151),(1308,15167725703),(1309,125352446599209),(1311,1148524020201070752),(1312,17114808542),(1314,3837283095438514528273),(1315,828762948696719495),(1317,7674638256168252801159),(1319,828762948898250902),(1320,1121501872546807976),(1321,9408852906269715611783),(1324,6936718953624775065733),(1325,9371972920119112179817),(1326,17114341553),(1327,1013428676904157319),(1328,4361173682034490242070852326752391),(1330,125909249663177),(1331,139101174472878),(1333,69827377872958),(1334,9297978754048064987190),(1335,140202632265900),(1336,17114579116),(1340,123709958062287),(1341,140202833805519),(1343,131400163344446),(1344,1130512369262256190),(1345,846777897163571333),(1346,382843355748802580),(1349,752158315597078564),(1350,1130522268155822230),(1351,1148517422460141725),(1352,139102919516317),(1353,118209647976595),(1355,16980402364),(1356,16040542380),(1358,140204712845502),(1361,37478951172067865758367772),(1362,15168299209),(1365,972894631594729605),(1366,122609976590540),(1369,62871559003799854209179781),(1370,1148524020469465248),(1371,869299193969549462),(1372,564565040962561218607280554141),(1373,118211795820692),(1374,968391031363379357),(1375,8707894651364350263464),(1377,118209782145156),(1378,69827176046639),(1380,129756332163183),(1381,74960485212607560323203220),(1382,1148524020469465245),(1383,4575283472122610548780),(1385,16711606324),(1386,122060220833993),(1390,999917329072070806),(1392,8781442869801547219012),(1393,124257297686700),(1394,139105066737836),(1395,247725470584791078),(1397,19647295310230786880356356),(1399,1135029716073300092),(1400,17114464432),(1403,57181383270436),(1404,968378385771675814),(1405,27203708975707367282163756),(1406,16980082867),(1410,69825297129531),(1411,100617260753046),(1412,17114579134),(1413,140203102232777),(1414,118211795779732),(1415,3837251556495415623687),(1417,572024229395554336),(1418,563007134804353069),(1419,572025876515348512),(1420,4612172464368527114300),(1421,3837359659931050491912),(1422,108312969494662),(1423,4612154448318535540772),(1426,140204511576254),(1427,968391031027835037),(1428,17114603665),(1429,4464566955791106752548),(1431,572024229395554366),(1432,69826370822199),(1433,140204712927439),(1434,932341890627543180),(1438,4021840617514677665836),(1440,9334908288592877338781),(1441,1819489987478298665),(1442,571992890025566240),(1443,15168102575),(1444,130857052020943),(1445,869298094457921712),(1447,4648863265240792809516),(1448,1148539965200212118),(1449,292764215503224849),(1450,562985691509088288),(1451,1148548762098712766),(1452,7969961829224622252167),(1453,16979968157),(1454,314465183056012789434441646124),(1455,1139540459775164573),(1456,140202632290476),(1457,959372835784401053),(1459,106115624304785),(1460,17114439856),(1461,17114439873),(1464,14631444681),(1465,118761551470739),(1466,572025878461554743),(1468,139104999669933),(1470,140204444467297),(1471,16846274758),(1472,140203706269894),(1473,1824027674583752780),(1474,14942434723934132338750),(1475,1783495277937418316),(1476,436900846203641888),(1479,12953534641),(1480,1135007168165748790),(1481,981902929958609095),(1482,4624854909797813294788254985568404),(1483,968391031363379333),(1484,972895731106570441),(1485,1017922379652071558),(1487,69827377872990),(1488,17114464401),(1489,17114833101),(1490,936844940499099788),(1491,17114808495),(1492,7859141737249454276765),(1494,3837359659931050475552),(1497,140203571937456),(1498,292766964148076561),(1500,563017030878896181),(1502,4021840609816753848364),(1505,1013428677307343008),(1506,16980590821),(1507,125908041703600),(1508,1067410293070250052),(1509,16980082861),(1512,68915560935102388437680260),(1513,62870636653085369849487496),(1514,1139548160047677613),(1515,125909249466541),(1516,15839568036),(1517,15839568068),(1518,100615448576132),(1519,12282159236),(1520,136905171443809),(1521,1031443076219551945),(1525,137454323122354),(1527,118761551708293),(1529,140202632265903),(1531,123709958054089),(1532,972894630990553221),(1535,140202900840649),(1537,549493036112338997),(1538,4686035998557220560949),(1539,140202833731774),(1541,382841706145816605),(1542,8449626707038980866180),(1543,139104060186781),(1544,139104999710877),(1546,1013428677844213893),(1547,140203706294462),(1549,1148524020469407901),(1551,571992890830938160),(1552,571992890830938144),(1553,292768063391268881),(1554,1013431975909269661),(1555,999917878962176135),(1556,999917878962151559),(1557,122060220809351),(1558,16711950551),(1559,123709555318944),(1560,123709958062237),(1561,17114800354),(1565,4686035998007800373303),(1566,118211795853513),(1567,562980193548083220),(1568,972891332455989384),(1570,454893802491289620),(1572,81919455436868),(1573,1148541614534877392),(1574,118761551200403),(1576,139103590383803),(1577,15369535652),(1582,130856313757862),(1583,571992890495352854),(1584,7563957791726800871560),(1585,16711688373),(1586,31434395847454166983286789),(1587,140201625723056),(1590,436884902144081949),(1591,140201692881072),(1593,8449559153044570308740),(1596,828762948696875158),(1601,436884902143926289),(1602,71637267500358471861739718),(1603,1148517422661345425),(1605,139104059990173),(1609,17114382502),(1610,38386715538020300621275180),(1611,16711950549),(1616,125907370434729),(1617,1842018980395655174),(1622,16617114660564635238629881849370001412),(1627,950360688592978068),(1628,1139536614974202029),(1629,17114833086),(1630,6789217067426303516838),(1632,572025879535558743),(1635,1148556458746839212),(1636,1031441426750709908),(1638,16711950537),(1639,16979435581),(1640,138003005079700),(1642,123709353959584),(1644,9224227824150620070045),(1646,954875284611965093),(1647,139103322087600),(1648,139101979811997),(1649,224306882322510),(1653,454892702778163205),(1654,16711606441),(1656,139101979844796),(1658,33539064520742),(1660,527407190828243891917175726150),(1662,123709958037705),(1663,1013427027637182621),(1666,7859258841836291661972),(1667,7859258841836291530886),(1675,123709957972128),(1678,69826371084375),(1680,38386900045993434027507756),(1681,4464566973385440542788),(1682,124808865546388),(1683,53332622811168),(1684,240187571441019956135555612716),(1685,119311306784854),(1686,1697280620208058318852),(1688,136903760986196),(1689,130857253134505),(1690,130855843766437),(1695,139104194502857),(1697,3837359664329499680836),(1698,1148541615004565708),(1699,454892702778335252),(1705,3542180232303420735516),(1708,572004986935435337),(1715,201218077605937),(1718,572025878663061566),(1719,963883583378350217),(1720,15973761159),(1721,3320765255824928464902),(1723,27204041026120537960800260),(1725,499942443484299308),(1727,589327770019236242009468158039),(1728,954875284611965077),(1732,628940642682630724100044357767),(1735,9187491977934352736390),(1739,468429893160902701),(1740,562985691710398512),(1741,1842007985816510510),(1747,69827377856572),(1749,454896551270432809),(1751,454910297112125460),(1754,68723436593188),(1755,19647184611749197334495236),(1758,69826370871355),(1761,68726724976693),(1762,108307734503444),(1764,2140029502325107515398),(1765,1819524072808636460),(1766,15101280465),(1767,982955826473883111824445194263),(1768,15053115172981817532478),(1775,2398355985748178935849),(1776,8191322758105713942663),(1786,391859901523107847),(1788,122103906101030099490308114),(1790,572025878461669447),(1791,572025877991931983),(1796,17114603703),(1797,17114833079),(1802,563017030409134125),(1804,14905252968024146075666),(1808,105011884302446),(1812,68726725025851),(1822,572024230267854903),(1829,139103590449316),(1832,3726535066004918345748),(1839,450414394603061324),(1842,454899300049461268),(1843,217711691604046),(1856,292763115857453076),(1860,1837538475210555468),(1861,4021858607171692167176),(1874,382836208453361669)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2753257 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x28ac4a78ae50d71 0xa440de860b00a2 0x2ec00785db1972 0x28a44a5800e893b) (w 0x1c30b885509db 0x176c660885f1036 0x1fbc3fa82eb0176 0x185c276885c8ddb)) (q (w 0x2084433887f000e 0x176c17586ed10e2 0x182a1d6c3ad0176 0x6e450e86530856) (w 0x252c18882c1129e 0x176c24e8009032e 0xeb61d687f70522 0x28740de8323001d))) (q (q (w 0xa442ed86090c0e 0x127632183238176 0xc41888a29001d 0x176c0ca82210bfa) (w 0x172a018c0bb0522 0x117c20185f90caa 0xc7c34084ef0ab2 0xbb41738545075a)) (q (w 0x6f43058a1900a2 0x2ec14885db1452 0x2ec00783230c7a 0x886018849d03fa) (w 0x1a0423185590b95 0x151418d86450caa 0xbb41ff82c1075a 0x2f42fe85fb0622)))) (q (q (q (w 0x127411081971296 0x18f414885db03fa 0x10aa05ec0310646 0x182c028800f1296) (w 0x2f40dc86531456 0xc8c05d82910bb6 0xfec16b8462817b 0xc7c34084e50443)) (q (w 0x1814215805105ce 0x2d1c5eb81fd0522 0xb5e32280bd0bb6 0x6f4191c197001d) (w 0x10ae4eb800e875b 0x182c1d6c1bd075a 0x2f42ed80bb05ae 0x3c0cb842a85af))) (q (q (w 0x176c1d686088857 0xb5a05ec0bd0176 0x2ec2ed80bd09da 0xb5e08188d0817b) (w 0xeb62ed80bb0855 0x25ea215c4290f35 0x17f222fc00f07fe 0x7f44cf845f0646)) (q (w 0x182c30381b90062 0x10ac1d680bb0522 0x2b8a191c5db017a 0x17f41ff8463133e) (w 0xa44018800f032e 0x176c21583ad0176 0xc605e83230846 0x291a01ac0df0069))))) (q (q (q (q (w 0x1e943f640bb820a 0xc8e1fd85f8817b 0x2f6a1d6c02b08f9 0x57222fc47b08f2) (w 0x116c24c87290af6 0x6cc1e6449d8e22 0x8141df44ed89ae 0x29ac24686c68a8b)) (q (w 0x151431287b90ea6 0x15dc2b283390d22 0x24f22a2c3391b4e 0x1b14116848d0a9a) (w 0x2ee423783bf0d8e 0xc622acc3390d22 0xec4ea431984be 0x11bc49d403b807a))) (q (q (w 0x153434886b10766 0x194e5358887091a 0x34a2340c6710d25 0x1bb669385c30ac2) (w 0x1d9616887ad05a5 0xcf41df82050d61 0x18941f284348f37 0x1b821f2c783090a)) (q (w 0x1c441f28485071e 0x146428984dd09be 0x1d1c69087c1173e 0x2e7a1c7c74b0e9a) (w 0x27fa1f2c887046e 0x169430744dd85ee 0x30e14d80c289bf 0x17a2307c5331221)))) (q (q (q (w 0x18a41f645e982c2 0xd3e071834e87db 0xe4c50588e51979 0x2bc21c9c1b3074e) (w 0x18c3fb47a58996 0x1ee66e285fe8f5b 0x63c1a889a911fd 0x2bc21a8c5db17ae)) (q (w 0x1f063fc864300a6 0x206e1ed8c49057d 0x31416083271b4d 0x206c3e087f71226) (w 0x2f641ed81a30c3e 0x1bf40188bd71296 0x176c2658063031e 0x1f9c60287e48347))) (q (q (w 0x1f0626b80630fee 0x152c40dc5930ea9 0x106423184ed0aee 0x18c3e08ca10fee) (w 0x70430d87b50f1a 0x1c21681a30bba 0x2ffc6a248218826 0x104c41087f91166)) (q (w 0x15dc40d48218bb6 0x1fdc3fc87c109da 0x1644276481b80c6 0x1fdc3fc881b0f82) (w 0x76412a44ed80c6 0x132c41084ed15e2 0x70430d87b50f1a 0x68c2ee842d000e)))))) (q (q (q (q (q (w 0x3b43c586728347 0x1a4453589c906f6 0x15dc72f41d989ae 0x144c2c98d1d03b2) (w 0x18c276c7f709ae 0x18f4504840b0bba 0x104a289c5db0c12 0x1b721d6c62b075a)) (q (w 0x44e35283530226 0xa3e2dd828f0ba1 0x123c38587b90fc9 0x1b76265828f0ba2) (w 0x359c07688f514d5 0x35cc0e782831392 0x7c00b861b0ce6 0x1ecc3c487c30002))) (q (q (w 0x1d4c3c3875512a6 0x1a442bb84d7000e 0x73c02c849c802f 0x15146d38b43070a) (w 0x328c15182a50fd2 0x1e0c22d85bb050e 0x37e46b38dbc839f 0x2b40e788250e92)) (q (w 0x1f0c489861b0ce6 0x1e0c00b87b30f12 0x1d4c3ab87870eaa 0x164c2bd828f060a) (w 0x15dc06085850b22 0x144c0cf87ad0d22 0x135c34182c50062 0x1774265842d000e)))) (q (q (q (w 0x10200bc1a30bb6 0x30626b8dff0aca 0x3042c2857b0db9 0xa3a060c577085a) (w 0x1fda0d1c5850af6 0x26e2060c0630182 0x26404341cf87e6 0xf0c193815d0262)) (q (w 0x1ca43e18d670766 0x59408883831c7a 0x1f843f4845b0eaa 0x37fc34885770b76) (w 0x244a043c54b09ae 0x26600180ad12a6 0x1d2470c830b0765 0x1e243e186730132))) (q (q (w 0x1e1c3ab87550f06 0x152c2bd80871062 0x10b434885771bfe 0x152c02081a309ae) (w 0x37fc2bb84cb085a 0x73c3d687b709ae 0x30414f8bd71296 0x5e2ed85dd002e)) (q (w 0x1fea043c5db0f6d 0x26632f8609047a 0x2312043c1cf010d 0x21c3fc80ad8d42) (w 0x87c3fb4017802e 0x1fe46338462810f 0x2ee43118dca8183 0x1a4406a81a38ab2))))) (q (q (q (q (w 0x1fa438180050002 0x399c3c18d730ff2 0x161424388b3184a 0x159426589c91112) (w 0x1fdc00b87f30aee 0xa3e21687e100c6 0x8ea0d1c6910345 0x359c32083c30472)) (q (w 0x643f383831c7a 0x1f9406a87a30026 0x309425987e90346 0x1ca42c287910f86) (w 0x1043aa87830e06 0x1a446ff8e6708b6 0x159426584d70b76 0x1fdc00b87f30aee))) (q (q (w 0x3b421687e100c6 0x22ca00cc28f0156 0xf46fa40d58b56 0x8e40ae809b00ce) (w 0x372c5628a6b0786 0x1fa419e841f00f2 0xfa42f38c251b4e 0x6473389130de2)) (q (w 0x1e0c34881c10996 0x161422d87290df6 0x1d543c884b30082 0x5c3f985770aca) (w 0x1fdc06a87f91bfe 0x1f842dd84d700c6 0x1fdc2bd8007085a 0x5c003844900c6)))) (q (q (q (w 0x263c11e8608802f 0x37344c140198cea 0x231c033c643015a 0x19e2d5806714de) (w 0x83203cc0d111d5 0x26e2ed86fd031e 0x34cc205863d03b1 0x328c48940d19942)) (q (w 0x344419845b1202 0xf342bb8dff0b22 0x1fdc144866f09ae 0xde0da803700c6) (w 0x34cc205863d09d9 0x3462ee80631942 0xf340aec5910f05 0x15dc33987951ab2))) (q (q (w 0x344419883d0d22 0x135c03187f9006e 0x57201bc1b50bba 0x19cc3ca83cd1bfe) (w 0x1eb426b86910aee 0xdc14281b50bba 0x19c3fc801700ce 0x5c278809b0fca)) (q (w 0x185c3f540378012 0xdc3f18017000e 0x20cc0188826806f 0x2054018881281a3) (w 0x116a068c0d10c2e 0x5763e580550b22 0x1c0d1c6110fe5 0xde00b87eb006e))))))) (q (q (q (q (q (q (w 0x1dba0ecc0170fd5 0x762106c0d30196 0x24020d1c0070346 0x15944e484670166) (w 0x15dc26b89130862 0x1f9a059c0070c22 0x5c28481d99012 0x1f8c0d185db006e)) (q (w 0x135c34980070c2e 0x2ca11cc0170fd6 0x2ce26b8dff0d22 0x26a033c0670ff1) (w 0x1bdc3f286eb0022 0x1fa41c1815d0ab2 0x15dc26b8dff09e2 0x1c30b87e30d22))) (q (q (w 0x8340ec80d08137 0x176c284809b0166 0x15dc26b8dff000e 0x2cc10687e48137) (w 0x15dc26b8dff06a2 0xdc0d182390136 0x185c3f18067002e 0xde00b87eb000e)) (q (w 0x1fda033ce8902b9 0x238a01bc063006e 0x26e1a18da70416 0x23f2059c27b0811) (w 0x34630783a1141e 0x21820aec4bd08c5 0xdc42241a380c6 0x7420ecc84b1086)))) (q (q (q (w 0xfe42fe420d95ce 0xc2c18482d08473 0xa3e03f8a228477 0x65c0c7843f0131) (w 0x2f6c5ec85db0c0e 0x65e0a98c228133 0x173a151c5a50b9d 0x29e2152c4951136)) (q (w 0x1cdc231430b8b42 0xece2438dfc86a3 0xf362428483173d 0x1aea1f9c10505cd) (w 0xde44e543f992be 0x107e321894086f3 0x10c635085b10da5 0x23aa01cc0390075))) (q (q (w 0x10ea01dc8e30aaa 0xa44171443f8912 0x15942bb878e8907 0x88c23d863a890b) (w 0x188c6cb8da68447 0x121e2c683e488f7 0x11a61ef84690879 0x141a24ac40d1635)) (q (w 0x9e40af449d87fa 0x35bc51c8b9a82bf 0x13b62c58b888967 0x15224cc4991b4d) (w 0x369a289c7830f92 0x263c4b34545903e 0x181436b454b83fa 0xb411245558a56))))) (q (q (q (q (w 0x179e1c086e48b9f 0x2f1a302c7b11395 0x18f4710460f898e 0xd844c581f88c37) (w 0x1a0c50f41f984f6 0x8360d0820c8c77 0x1fea349c5a70e6d 0x1f9236ec6430bb6)) (q (w 0x334460846f1936a 0x92c25e86628def 0x1a74136802308c6 0x23dc4b085ef0c5e) (w 0x2f5a125c3610d7a 0x191c51345ef8bb6 0xa2c1c383148df7 0x1a0418746fd8d2e))) (q (q (w 0x1c0e2b788648d03 0x11f20d1c0810345 0x118a23ec4c90c5e 0x2fbc0074729937e) (w 0x16346ff80408e93 0x1dbe4be89948eaf 0xd8a3c3c0631219 0x195c10943638792)) (q (w 0xf264d583d48427 0x14dc32bc0bd1219 0x1e2e3f584f10d0a 0x1a0c3c5839f0d09) (w 0x1e3e49b87ec8f17 0x27a43f047918fd6 0x1a0c2c087f08f2b 0x195c45a45818f16)))) (q (q (q (w 0x274c34687ed0a6e 0x1e5232bc7eb0d06 0x1f9c142871702e2 0x1e3c2c0865705e2) (w 0x24dc05e45818fd6 0x1fac28485810fee 0x160448e87ee8b03 0xbdc32b45818fd6)) (q (w 0x256217bc5810fca 0x1eec28345818b3e 0x115436b46578d5e 0x106e20d844a88ab) (w 0x51a225c5b51389 0x1f82251c14b0946 0xd146d3468d868a 0x1fb400b87ee8daf))) (q (q (w 0x1e2e36c8119002f 0x1e3e40380371009 0x3f450888c31725 0x14e447347958a66) (w 0x1e2e3c587ea8f67 0xe2a3dbc36716cd 0x82c157438b8ec6 0x28ca105c3431b4e)) (q (w 0x58c1368b8f06a6 0xba41c984488ec7 0x1c4cc87ee8727 0x1f943f08b630fda) (w 0x1ee401883928f73 0x20121c9c5750fca 0x1fda3dcc56d0aea 0xe4e3c587f10726)))))) (q (q (q (q (q (w 0xe4c1b081f91695 0x21a20fcc7e505d2 0x19f409e42e98d66 0x8c5a386470372) (w 0xe6c38c81fb04da 0x183420e87ee8047 0xa7c32381b90386 0x68e0d1886a827b)) (q (w 0x8c533813d0fd5 0x1d0c1c5402383f2 0x7ee019851e827b 0x2ee2136c93108c5) (w 0x33043fc43618d22 0xe2a1c9cd310717 0x176c61982810c7a 0x30cc2b683928a3f))) (q (q (w 0x1fdc2ed82810c7a 0x33b448f43938d0a 0x1321c9c7e70726 0xffc23146b38a6a) (w 0x1eee29d87f087ff 0x1f94423836110f1 0x2004247812c8f83 0x156a247c8430af6)) (q (w 0xd84408455b8d4a 0x59409643618fca 0x1fb42bd8360900b 0xbc3e0848f100a) (w 0x303430f862d0056 0x20b40188bdb18a6 0x247c3fb85db1866 0x7ec55f402b8f76)))) (q (q (q (w 0x19544ce41fb8bf6 0x156a1b0c5350b92 0x1284305846305b2 0x17444ce889506ea) (w 0x2401885db025a 0xdd60b28374825b 0x127c30482dd029d 0xc7c1ff84d30c8a)) (q (w 0x53e2ed896d0d4a 0xb642308d8f1411 0x53c5f5832509de 0x247c09685c706ea) (w 0xa5c6c0802d0d0e 0x18ac20180090016 0x18b40fe896d06c2 0x14fc5a3803103f6))) (q (q (w 0xac3f885db0a6a 0x1f9c342882d0f76 0xae3f38ced0726 0xb610a821903c9) (w 0x4b63d780c50cad 0x1d320a7c2f10fd1 0x169461841fb867a 0xa5e30a8444842b)) (q (w 0xb6621185b50a55 0x1f1a16ec5750c05 0x20c0a142f18672 0x16040b284631a2e) (w 0xc960e187ee8107 0x30cc321867513e5 0xdd661680bc86c3 0x53c1ba82f10fed))))) (q (q (q (q (w 0x1f943f683e10c2a 0x325c3f1802b0fe6 0x1a1c17987f112fe 0xabc38585d485e3) (w 0xbc445a87eb0996 0x5ec1ba87f70672 0x1f8c3f987ed029e 0x1f9464b802b0d06)) (q (w 0x1a1c17987f112fe 0xbce4db813485e3 0x1112178c2f10fcd 0x175c13043938672) (w 0x25c436643ff8fca 0xa045a386450a36 0xbc43f187f307fe 0x1f9c4bf87e506b6))) (q (q (w 0x14c43fb87ed0056 0xc921ffc7eb0d0a 0x266a192c7e712fe 0x1fda137c1f704de) (w 0x1fda192c3ff064a 0x24dc29b83ff817a 0x34c2192c685064a 0xc9434282f10ada)) (q (w 0x1c0424a875288c3 0x167412e80d700ba 0x19bc0bd82af0c2a 0x15c419c8dab0512) (w 0x150427885610aea 0x53c28485bb085a 0xd6c3f1802b0fe6 0x1f94342868708c2)))) (q (q (q (w 0xbc419287e712fe 0x2734206838e8057 0xac2b6839e829f 0xc9434282f10d06) (w 0x1914211860c8057 0xc962018c0c85e3 0x3a095c45f0255 0x249a035c07100d6)) (q (w 0x161c4d740718672 0xe3e24e846286b7 0x21409a81390265 0x118c38f89fa8267) (w 0x107c2d885b90752 0x1f8209cc64316fa 0x104428c43a98aea 0xb1c22840f181e2))) (q (q (w 0x1fa2163c44f0c1a 0x30ec3fc44039876 0x4e601581390823 0x11460e0868311a6) (w 0x149c5f78481001d 0x34c427185750fc2 0x11463f684510fde 0x1fdc34281c31a55)) (q (w 0xbe43f6868308a2 0x114464b87f088a3 0x22ea228c6870fda 0x33c2058d890b0a) (w 0x8a222fc2c50c16 0x177c47142298d22 0x300a114c3390452 0x8a430c87b50f1a)))))))) (q (q (q (q (q (q (q (w 0x19406a87f90d22 0x1f940e086830fd2 0x114426b802b121e 0xffc3f882fb0fde) (w 0x21b2032c45109e2 0x25bc15680d5807e 0x8a6142838308e2 0x1fbc17d81390fd1)) (q (w 0x114427880bd0fee 0x2a44231406580ca 0x2d6c31781af05e2 0x1fdc3f080651916) (w 0x4e6228856d0ade 0x4e43f88c2d00c9 0xb4406a82ce80cb 0x14d43f840d5850a))) (q (q (w 0x2fc09741398d0a 0x175c619876f06c6 0x314366817104c2 0xb1463187e50a36) (w 0x1f8c2ee84f10d52 0x1a1445a802b00ca 0x9863f881390d06 0xd4c075812b0649)) (q (w 0x215c323800d0012 0x1f840b880bf133a 0x13c435482c50af6 0x10b41bc85db00ca) (w 0xbdc3f98c630056 0x2fe09c87f104c2 0x2fc075c8b10fe1 0x3ac2788374817f)))) (q (q (q (w 0x2fe05f87f70fe2 0x191442b84b31495 0x5443ed899d09a2 0xefc1e0825104be) (w 0x333403287e3058a 0x1fe40158383185a 0x922075c5db1866 0x5240a3859f063e)) (q (w 0xa4c4b68a350096 0x215c0fe800d08be 0x1f840b2899d0c8e 0xbf42f780eb067e) (w 0x30cc3438ccd0fde 0xac16285db185a 0x325c3f680650fd2 0x363fb80bf0fe2))) (q (q (w 0x1f6a075c58108c5 0x4ae25484d1148a 0x4ac2e8858516e9 0xf842bd87e102ca) (w 0x1fc434188b50c2a 0x4ac1b087f88257 0x1943f1802b0d0a 0x1fc464b87ed0fd2)) (q (w 0x343f987f7017e 0x3464b8374801b 0xce46ef400d8fe2 0x24f42ab8314817f) (w 0x266a095c48d1af6 0x4e602987fb03ee 0x70a0a3c3431181 0xde41c541c398c6))))) (q (q (q (q (w 0x2f8431e81c30fee 0x34284842d0fd2 0x4e448183d48387 0x1764443863d06f6) (w 0xac03282c51982 0xd8c006858d0fee 0x24d43f087e902c6 0xa1421681e10fee)) (q (w 0x1fcc3f2817b0056 0x1a1c03287e30386 0xe8c20f41398fda 0x1fa400681390ff2) (w 0x343c387e918c6 0x15d40dd863a8273 0xf220ddc7ef09c6 0x15ec3f0835302c6))) (q (q (w 0x191c3fb87f90d22 0x84c48f8c330c7a 0x318c03285db17c2 0x1fbc3f489870fda) (w 0x24320e1c00d0272 0x1fcc28d86cd0fae 0x318c3f287e30386 0x1fa44c387ed00ca)) (q (w 0x4e600681390fde 0x51e06580d3028d 0x4e63f4813905ed 0xd3a0e1c4e50a01) (w 0x4e400686f900ca 0x190c13782fd136e 0x19401582c50d0e 0x5643ed86f9076a)))) (q (q (q (w 0x1fb42088139001a 0x34354842d0ada 0x84e2ee802b0272 0x133c61d8ba10ff1) (w 0x5643ed82130fd6 0x84e09c800d0056 0x2e52124c56d0019 0x38c1e08327028a)) (q (w 0x19409c837b0bba 0x107c17e867d0752 0x1fe43438c3316fa 0x84c12487ed1876) (w 0xb1409c800d076a 0x107a109c0650056 0x10440068b7d0282 0xac09c800d0426))) (q (q (w 0x147c00641418fde 0x5063f781410fe6 0x1fe2109c383017d 0xac1bd8383083e) (w 0x2ee2124c139001a 0x6ec3f6426192aa 0x340a085090ada 0x1f9405f87e28283)) (q (w 0x19409c82490282 0x1d6c3fb40bf8056 0x1a1c17e85db017e 0xed4032802b058a) (w 0x1a7c44e41418272 0x345f081410d3a 0xb1434382fd1972 0x4e41da80650056)))))) (q (q (q (q (q (w 0x5062ed80bf0fee 0x256c5ed82b319e1 0x1a1c17e81410c6a 0xed4032802b058a) (w 0x176c05f87f70272 0x2fac15886ba8283 0x1fca0ddc69d09ca 0x6b44b041418282)) (q (w 0x1f8c30a85ed0bae 0x1fb41f0800d00ca 0x1fdc3f287eb0282 0x19d435a4141817e) (w 0xa020d6c6470502 0x1fe433a868f14fe 0x6b44a788dd0d6e 0x1f9412481410c3e))) (q (q (w 0x3605f87f7001a 0xb14006829f14a1 0x1940158139076a 0x1a0c6958684801b) (w 0x1fdc032800d03c2 0xae49b800d817e 0x2f2032c0bf0fed 0xac03286850a6e)) (q (w 0x13c163400d801a 0x187465b402b808a 0x1652032caab01ca 0x4e671e80bf891a) (w 0x50642180631089 0x9b20d6c16b0545 0x72435842498536 0xbe43f241c98686)))) (q (q (q (w 0x248409182aa84db 0x179a091c33f050a 0x57c010426f86fa 0x13a42d789fc8043) (w 0xa6e1af87e48503 0x1f92158c7330a51 0x1ffc2a342b39506 0x2e3c56642c78a02)) (q (w 0xbe62dc87aa85a3 0xf4a17dc8df001d 0x1f9217ec3d708d6 0x16f4289431591b2) (w 0x12646e5431f8956 0xff41048462864b 0x8260b0807b161a 0x1f921afc5250fc9))) (q (q (w 0x131c2e5436181c6 0x18a41fd8bda86c7 0xa7614e87e486eb 0xaaa14ac2950fc9) (w 0xf14115839715f6 0x38c179422b8782 0xbce1b487e481c7 0x1f920c9c1930fc9)) (q (w 0xaec3f24187830e 0xafe15f87e48577 0x1f921b4c8830fc9 0xaf43f24379910a) (w 0xbb617687e4857b 0x1f92160c2c10fc9 0x22ac3f242c38586 0x39e14f80e686fb))))) (q (q (q (q (w 0x1f9206fc0df0fc9 0x3743f240d981b2 0xad615a87e481bb 0x1f92072c0e50fc9) (w 0xbd43f242b7856e 0x6360c687e485eb 0x1f92175c2eb0fc9 0xa4c3f242918522)) (q (w 0xd5e1ab87e48527 0x1f921acc3590fc9 0x6543f2418f831e 0xc1614f8304832b) (w 0xbfa180c29f0601 0xa7c0cc42ff853e 0x67614f819c8333 0x1f921b6c36d0fc9))) (q (q (w 0x269c3f2436b86d6 0xf264b187e48717 0x1f921e9c9b70fc9 0x26f43f24025804a) (w 0xffe4a787e487fb 0x1f92208ca4f0fc9 0x2adc3f2441f9526 0x117e59387e488a3)) (q (w 0x1f92230cacb0fc9 0x2dcc3f2446b9572 0x126645787e4891f 0x1f9224ecba90fc9) (w 0x28fc3f2449f91e6 0x12ce55e87e48943 0x1f92269c9ad0fc9 0xa7c63944ef91ee)))) (q (q (q (w 0x147e5cb87e48a27 0x1f92292cc870fc9 0x154c3f245279a0e 0x14de4d287e48a63) (w 0x1b3222bc4570fc9 0x1e5c3f2453f853e 0x154e3d187e48a83 0x1f922abca8f0fc9)) (q (w 0x3a43f240938126 0x156e4a587e481d3 0x1f920e6c1cd0fc9 0xd3c3f243a7874e) (w 0x161e4b087e4869f 0x1f921aec35d0fc9 0xa7c150459d8d12 0x137626e87e48543))) (q (q (w 0x1f922d8cbd10fc9 0x23c43f245038a06 0xc601887e48b93 0x1f9214fc29f0759) (w 0x2f5c3f24035806a 0xd261a487e4875b 0x1f9204cc0990fc9 0xa9c3f244838906)) (q (w 0x92e12587e4854f 0x1f922e5c5ef0fc9 0x1943f241bb8376 0x38e07187e480cb) (w 0xfa61f4891b19d5 0x221a11cc5db0471 0x2fe34886c5017e 0x10ea1aec16b06b9))))))) (q (q (q (q (q (q (w 0x18022ecc3cd0766 0x177e315866508e6 0x179e1e98a0d0aad 0x17be14983570581) (w 0x180e29684e3096d 0x22820fdc32d03f5 0x1694213461997f2 0x18765f782a0884f)) (q (w 0x2e445688c308c5 0x1d22213c4270a66 0x109c35384e30a66 0x109e27185330a02) (w 0x345a31dc25f1255 0x3cc28c464582ca 0xb401240f39312 0x3fc1088189001e))) (q (q (w 0xbac2a983a701f2 0x1e6c69040258366 0x29aa016c691110e 0x16b43674189992a) (w 0x8146d345198d42 0x8160ba834303a2 0x20322d6c0270fcd 0x5d474546578f1e)) (q (w 0x183e13d860e8cdf 0x2a8a344c3e1163d 0xe0c1e084710476 0x189623786248477) (w 0x2882353cb830dd9 0x257217ec2fd13e2 0x21aa35ac233046e 0x84417246b7905e)))) (q (q (q (w 0x370c0bd86248d9b 0x39a312c1f11b6a 0x141c33d84e70d5a 0x118a073c3f509fe) (w 0x3c532806d1882 0x120433d84e50a26 0x39c1fa84ff13be 0x3c25c85c481cf)) (q (w 0xfd427384630a26 0x118c25c841a8a27 0x39c281800e8837 0x130c22944b987ea) (w 0x19ec24c441b8836 0x106c25c44538ab6 0x39e073845307ea 0x39e07384e517c5))) (q (q (w 0x181a20dc0810fdd 0xfd42ed8bdb0caa 0x3322221c0e70886 0xfd42ff8453818a) (w 0x106e20d87f68933 0xb9a25cc4e508c5 0x1162268047008a 0x2062023ca6508c5)) (q (w 0x654300405180a2 0x14e43f844c38c5a 0xab41b0450381ce 0xb2426a8cc9018a) (w 0x1f4c079875702e6 0x15c42b087e1110e 0x10b42c687f70aea 0x14bc3f786290a06))))) (q (q (q (q (w 0x14bc3f742c981ce 0x114c47545c581ce 0xfd41648bda88a7 0x95411e8af08593) (w 0xb2422187f90dba 0x1dfc0c7423d858a 0x16e45ab460782e6 0xd3446346558c92)) (q (w 0x195632a83f5047a 0x104c32a843108c5 0xfd411e834d118e 0x1fa460d87e0869b) (w 0xc9c3fb86070aea 0x63c14281730552 0x20411e8503069a 0xb2616487f90b8a))) (q (q (w 0x63c22984e50a25 0x24bc53289c702e6 0x8f63f3823d0592 0x15743f487b108c5) (w 0x1fdc2ba87e10bfe 0x22f4062850307ea 0x11b405c8bdc8593 0xb245328413053e)) (q (w 0x8f41d7844307ea 0xa7c01787d2853f 0x1160288044853f 0x102c164c9db0559) (w 0x774366434d8fde 0x2e41a6844d03c6 0x39c29780c50886 0x140c14f87f902e6)))) (q (q (q (w 0xfd42fc862d0332 0x3c11e892f005e 0x211205cc92f005e 0xb244378499116e) (w 0x6c4036844d0816 0x18a431681990172 0x17e40b9802f0ff2 0x140c22183f5125e)) (q (w 0xa7c27d80c5047a 0x66205cc0e70a5e 0xdec0768d3508da 0x1b0c363889f0c7a) (w 0xab433585c50b1a 0x2e4062823d0886 0xa7c3fc802f02e6 0xdec022402f8a06))) (q (q (w 0x1f8406d86c7001e 0x110c348867d0aea 0x392c3fb80b9047a 0x1fbc2c683f5005e) (w 0x1fe428180e70a5e 0x3841d440b9853e 0x392c28187f70172 0x112017c3f5005e)) (q (w 0x12e205cc00f0422 0x34946648a65154a 0x2e2017c3f5005e 0x3494664855b09ce) (w 0xa441fa84c30886 0x127a05cc23d005e 0x130c2218211008a 0xbc05c829107ea)))))) (q (q (q (q (q (w 0x10b41cf402f847a 0xbe073802f09e2 0x1732022c0850275 0xc941e040858996) (w 0x39e348814e8173 0x151a01ec03d0dd5 0x4ee33b8501054e 0xbcc0f1c1930581)) (q (w 0xa7e0ca82c0847b 0xab6292807b1669 0x1b12164c1fb1769 0xca41f343258d6a) (w 0x1ec06f8134869b 0x2b43ec846287eb 0x80447144318c86 0x113601880988887))) (q (q (w 0x229a229ca150781 0x31b2236c95d007e 0x25e419544999b96 0x34c1f444e58786) (w 0x199c5e486ba87d3 0x83c08a44fb8d1e 0x2b3c33389ee822b 0x1052107c5f50be2)) (q (w 0x17b43bd8667063e 0xc7e2b58acf0eaa 0x103c31388770f79 0x12ac33384350bda) (w 0xc7e2b5831f13de 0x2c3a281c36d0d79 0xbdc3fa45138c2e 0x10b43f780bd0102)))) (q (q (q (w 0x1341cc874085ef 0x16ec17b86f50a66 0x14fc452839085ef 0x1fd21ccc3e10fc2) (w 0x2cc66f455b985a 0x14b402684b708c6 0xbdc3f540b389c6 0x1fcc30783ec896f)) (q (w 0x185c3f1861105ee 0x2a40d143ed896e 0x18443f183ed0166 0x12dc08582f70c2e) (w 0x2ce00687f48153 0x78405e40a98152 0x45a0d1c2f70fde 0x7041da87f511a6))) (q (q (w 0x45e3f780630346 0x235431783cb0ba9 0x14d44ff86b31b9a 0x1fb208bc1170fea) (w 0xc9c49381a38a7e 0x7863178ce10d7a 0xe621e5c4a508c5 0x1a745e287f31822)) (q (w 0x42c17b87eb08c6 0x42c0f083cb0152 0x14b40d640a9822e 0x2a404087ef0217) (w 0x125c5a440a9822e 0x2a40b5824a822f 0x7861f087f2835b 0x110205ec0810179))))) (q (q (q (q (w 0x1d9445387390702 0x1614280050156 0x822125c3890649 0xa4463c420981c2) (w 0xc964778a1285ef 0xedc6ac83eb03ad 0x1d142fa802d00ce 0xcb400386af15ee)) (q (w 0x5cc3f181fb0eee 0xa4419382c10a62 0x135415387ea805b 0xecc2bf893919f2) (w 0x27340078459079a 0x372c69085970f3e 0x194c310837b06fe 0x278c1b0802d1b4e))) (q (q (w 0x1c3f682910236 0x1a4401887f31c2a 0x1e74231402d8fd2 0x1faa033c5390f66) (w 0x13440b4806701ce 0x1f8c24f83190fb6 0x34841d3859708fe 0xdfc6e587f10f06)) (q (w 0x15d42b4857d06f6 0x1f8419f8da70ca6 0x1c3f68291005a 0x1a4401887f31c2a) (w 0x14c41a7402d8fd2 0x5443f08361010a 0x16141e18327067e 0xf9456281290fe2)))) (q (q (q (w 0x1fb40168385090e 0xc434887e9000e 0xb40128448805b 0x2f43fc87f70062) (w 0xbc3f540258a12 0x154c29b8324805b 0xc4224806785d6 0xa4403340858522)) (q (w 0x16c405d849e80cf 0x1ae205dc0310522 0xfcc214837b1502 0xa4424f82b5037a) (w 0x8441ff8b78817b 0x10a41bd8a81160e 0xa440de810507e6 0x83c1ed8b0c81cf))) (q (q (w 0x7fc2b1857302e6 0xffc0fe87e10582 0x1fc40618b0713c6 0x23443f585010a5a) (w 0x2ec05e800f01fa 0x1fcc27186a90522 0x39c03380850062 0xb0458e8b0c8177)) (q (w 0x2c0818b0707fe 0xa4407380bb093e 0x2ee19584988017 0x2f608281b70acd) (w 0x943f7800b0ff1 0x30e34487c68017 0x15943f88037017d 0x39e1bd856d0aee))))))))) (q (q (q (q (q (q (q (q (w 0x19c230893f0fc5 0x1fbc1b08ac50466 0xcf401287e11af6 0x1564193833f065a) (w 0x221c5358653091a 0x1a4435f87e90d06 0x9404287ee80cf 0x1fcc30887ea810b)) (q (w 0x19c2ac808481fb 0x1fa41bd80e70fda 0x1fe2033c6bf0736 0xf2033c067075e) (w 0xf621e84350026 0x1562042c0f905cd 0x26c4d840e78706 0x2e4441a41bd8712))) (q (q (w 0x1ee4381880e841f 0x219c0318870854f 0x20d401b883680c7 0x9d449443259072) (w 0x6b4013883684eb 0x7ec5628b448657 0x15843c1845b0172 0x2e634881590ae2)) (q (w 0xb0a0f6c1ed0fc5 0x19f415e433d8536 0x9ee13d87e2869f 0x200a0c7c18f0fc5) (w 0x15bc40142db85b6 0x2f4c2ab439990a2 0x33e21dbca050a4a 0x29021e5c593079a)))) (q (q (q (w 0xfae2d983ab0cea 0x27ea1f6c4f50bc5 0x9821f9c6d10f32 0x1a6c4ba426182f6) (w 0xdfc12c874c8853 0x94c6cd83c1078a 0x11062468d7a84b3 0x11b404bc01b012d)) (q (w 0x4ec5924461914e 0x1f6c3f6807b0286 0x1fc42248159000e 0x1fd43f7800f0a82) (w 0xebc2cb80f9074e 0x40c018800d0522 0x1fc209dc11b1c12 0x382409d81438df2))) (q (q (w 0xe9e70481428277 0x1f41be81e3001d 0x1fc42a081590fb6 0xf4c2ab81510236) (w 0x38241d78597160e 0x4ee09d8291074e 0x1fbc09d83b50049 0x9601287ee86fb)) (q (w 0x86c530844703a5 0x1f8c2048173120a 0x245c00785330716 0x134c2a189c50a52) (w 0x8441d283d306d2 0x120c1bc8411033e 0xdf408185a5083e 0x1fc21bec1510522))))) (q (q (q (q (w 0x9e453043a782b2 0xda403e8291001e 0x40c20f83790422 0xdf41d387db02a2) (w 0x2cc09d83b5004a 0x102646587ea86fb 0x65429987f30892 0xe2c062892302e6)) (q (w 0xffc17b80930566 0x1fb410880670fee 0x169426f841106f2 0xed414880250206) (w 0x2cc1be81430276 0x6562d2830c8127 0x24c17687f5004a 0x1f6c0a183b50276))) (q (q (w 0x226217bc7e102a6 0x150400783d303c6 0x16940a6804b048a 0xa44173841f0236) (w 0x150409a41e38206 0x22a402582f300fa 0xa44173811b029a 0x2f4007437d8206)) (q (w 0x1fc4bb80e30412 0xdf42d785b508c6 0x78c1d387f10fb6 0x107c0a8829100ce) (w 0x24c17687f5004a 0x38e17b83b50276 0x7f40288a8d0f51 0xa3c08781450a92)))) (q (q (q (w 0x1fc0078131017a 0xa442da846307ea 0x2a441b6841f0206 0x89613c8224828b) (w 0xdb428882b70c62 0x514454807d03ee 0x940a883a70fb6 0x38c3fb800b05ee)) (q (w 0xbb43fa83b50276 0x18c4281400b8126 0x1fdc00581e30422 0xed43fa802501c6) (w 0x24c176813b02a2 0x1f4050400b85ee 0x1f620683ca804b 0x24e589856116b9))) (q (q (w 0x30a2071c6a50501 0xe9c3ed413b8b6a 0x78e070838e828b 0x224213cc5650f59) (w 0x15b42424281874a 0x4a63488128851f 0x11a217bc1610bcd 0x11644d0437d8c22)) (q (w 0x4b60968444871f 0x1f8a138c2710fc5 0x61c3f1427384e6 0x99613287e2830f) (w 0x1f8a177c2ef0fc5 0x9f43f142f585ea 0x9a613487e284fb 0x1f8a133c2670fc5)))))) (q (q (q (q (q (w 0x1d43f141df83be 0x1be03787e280eb 0x1f8a034c0690fc5 0x6343f1406d80da) (w 0xbae17587e2831b 0x1f8a0d5c1ab0fc5 0x6d43f141af835e 0x6ce0d987e2836b)) (q (w 0x1f8a0c5c18b0fc5 0x1cc3f141918322 0x76e0ed87e280e7 0x1f8a0eec1dd0fc5) (w 0x9b43f141b18362 0x7960f287e284db 0x6fa0f5c1eb0fc5 0x7040cd41bf8382))) (q (q (w 0x6660e081988337 0xc0a0cec1c10339 0x70403b43038382 0xc160e0830480ef) (w 0x27620e0c1c10601 0x2c1436486670ad6 0xc061c183e111c2 0xe961a1866f1b4d)) (q (w 0x17f42fc821d0331 0xf2e0d9860a874f 0x6fa206cb8300a9 0x1746db42438486) (w 0x30e1f080c28893 0xe6c0d982ef05c9 0xf3c0d5835288d3 0xbbc081839b05ca)))) (q (q (q (w 0xef4338855085cb 0x2b1411f43bd8552 0x29043218b7e847f 0x19e406f823c890b) (w 0x125e17a83d0847b 0x7f20f6c27303d9 0x25aa252c27304d2 0x112630a89970892)) (q (w 0x1fda19ec3610679 0x6c0c144b7902e 0xcc41438db50556 0x2d7a269c72d0e86) (w 0x140e31a895b0316 0x18321c9c6130725 0x275a0dac421036a 0x63a210c5db0322))) (q (q (w 0x3a288c1730452 0xe0c329452981c2 0x14d60d981ea8a63 0x23aa29bc61312d5) (w 0xf9a00fc01f003a 0x11bc5de43e78662 0xf6624983d88a7f 0x25ac0e9805904c5)) (q (w 0xcbc01d80c70e9e 0x5ec6a3820d0682 0x16614280cd0d82 0x10a2063cba308c5) (w 0x190c0da40cd8c86 0x18a44b288ec83a7 0x166309805884c7 0xc9c1b383911021))))) (q (q (q (q (w 0x98e4c582628723 0x20ac17a8afd0575 0x33e0d780ce8a83 0x17e44dd8cdf19b9) (w 0x2f1418d8675094a 0x2b8218dc62911da 0x191c06782690bae 0x6b401388348a87)) (q (w 0xcc0cc40279086 0x18a422641998ee6 0x15464c18018889b 0x345a2a9c64315e2) (w 0x1a84231456782e2 0x168c60386d30aff 0x16ce0b889508b63 0x9ec57889fb02b9))) (q (q (w 0x12122e2c643015a 0x18cc33044858b46 0x70415a45cd898e 0x13fc2e383d707aa) (w 0x131c33084770a0a 0x19dc3518463171e 0x2b45848107180e 0x1fb21ebc5c50c86)) (q (w 0x14b41514477843e 0x13fe2ed80ce8547 0x171e0c5862d17b1 0x3c17380e10105) (w 0x24433a867d0cf6 0x6e4127824d012a 0xe6c4f185b30c8e 0x9ec27f85b28107)))) (q (q (q (w 0x18dc0c585fa8123 0x9360c3838a812b 0xbac0d881050905 0xbac1b5824c820b) (w 0x20d40038836849b 0x32c27b803c86d7 0x120e00587e6807b 0x118c0fe831d1231)) (q (w 0x27b44838bcb0c96 0x1fdc27fc48b1046 0x23c23145d7864e 0x118c25e8c6e8bcf) (w 0x16022efc18f0bbe 0x118a274c6a109d2 0x13a632284e90d26 0x1fda2c0c5a302ca))) (q (q (w 0x132c4c645ad8b5a 0x17e600387ee8be3 0xce43d686b70fed 0x1e1c3f745fb864e) (w 0x181e01b87ee8bff 0x195a0f6c18703d9 0x1c12305c6830af6 0x249c47583e70686)) (q (w 0x2fcc4fd811e8c1b 0x319c37883770c96 0xf721bbc29b1056 0x10a43fb43dd917a) (w 0x83c41c460f8c86 0xfb458c420f8d52 0x215443983e10c22 0xa143bf80710ada))))))) (q (q (q (q (q (q (w 0x148417343ed8672 0x324c304889316ae 0xfb410781b300ce 0x83e32183dd0c1e) (w 0xf760d98893111d 0x211c2b680cd1099 0x10a441e420f841e 0x2bbc0768b5087db)) (q (w 0x1afc1f68429139e 0x83c62e81b3033e 0x1c22107c7170c86 0x9f433184bf107e) (w 0x18442a189470fba 0x22f42c2886b07c2 0x21a44298cbb1286 0x15b432187ad0fee))) (q (q (w 0x47a1f6c20f0fe2 0x382c41b87710832 0x1eb43fb89431a7e 0x83c1f687170c86) (w 0xeac4d1411f8fd2 0x168c52086750aa6 0x47c303820f815a 0x14641f58462823f)) (q (w 0x1da43f843eb8c86 0x47e08f85c5023e 0xc440fe8293057d 0x176c2e5818f019e) (w 0xfb614982ba8623 0x1b60368073001d 0x10a606786750de5 0x7ae13481af03d5)))) (q (q (q (w 0xa4417581b30111 0x47c2c187f68113 0x7f4124800e84d3 0x73c11c80cf17fe) (w 0x74c2ed85cb031e 0x1fc42b68268839f 0x190c4fd83ea8473 0x2ccc063424984f6)) (q (w 0x73c0ef8310818f 0x73e05682550bbe 0xfcc0a881310c15 0xc7418b868303b2) (w 0x196c25281070446 0x118c26389fb0aa6 0x31c3fb81cf08ba 0x47c32180ad041e))) (q (q (w 0x31e11c85c50472 0x35c230826f0e01 0x47e002801b8036 0x4c639d87c50dc1) (w 0x1fb20e7c64307b9 0x12944c040c7818e 0x16ac1b98a711702 0x93a0ecc0ad0c86)) (q (w 0x6bc1d8808d04ce 0x19fc2aa408d8ca2 0x233408186791192 0x37c52c82c083bf) (w 0x93e179829e8473 0xea134c293133d 0x373a01dc285041a 0x32ec3fb420d859a))))) (q (q (q (q (w 0x185c65d885a84df 0x32ec43d429f818e 0x1fda166c0c70c26 0x1eb41bd87ef153a) (w 0x2154585887285e7 0xc76585883a862f 0xbce3f8856d05e5 0x11a18ec31d1065)) (q (w 0x1d742ed89c30832 0x184c419883b0c86 0x11e063836b0c2e 0x96c4248b0b1081) (w 0xa3405582d286d7 0xa3624587f68157 0x15443d242d386f6 0xec62658643020e))) (q (q (w 0x131c33282770fd1 0x168c58443dd8c66 0x29ba1f9c37b0fde 0x1b4c350846307ba) (w 0x301c01b87ef0b46 0xbcc01b83f287bb 0x83c1d8885285e7 0x20f21d8c0c70c2e)) (q (w 0x124412143f3875e 0x334486424384aa 0x33600387ef0fe2 0xfca20cc2850981) (w 0xa341df832709fe 0xf0a146c0cd05e6 0xa343f743f38016 0x13a4536428d800e)))) (q (q (q (w 0xf0c1df81510016 0xa346cc85a30d52 0xc9222ec2f3019a 0xa346cc845d07e6) (w 0xa3606685bb05e6 0x33417985d7077d 0x168c68b85b0864b 0x12141ec846288bb)) (q (w 0x24140cd85cd043a 0x1a8c18182b30576 0x2b41218a410cf2 0x366422e85a30c86) (w 0xb141da8683064a 0xefc19383c302a2 0xbcc06380cd051a 0xe8c3f4821d8bf2))) (q (q (w 0x876066821d07ba 0xa3614f8b0b0599 0x184c146856d062d 0xa7e063821d0c2e) (w 0xaee58588bd10b5 0x185c15d8e0b10f5 0xa7a15dc0c70c26 0x184c30b831d075e)) (q (w 0xefa14fc0c7043a 0x87430982f30bf6 0x90c02342cd818e 0xa7c16683f31076) (w 0x31c10e861305e6 0x185c1b5831c808f 0x15fa14fc0c70c26 0x2dac3ae81070936)))))) (q (q (q (q (q (w 0xb36418883b1612 0xb3412d856d108d 0x90c41d425b8f5a 0x184c12d83af059b) (w 0x11c14f87ef018e 0x28ec0634047843a 0x96c417890c84b7 0x1fc417983bf064e)) (q (w 0x1a643fb425b843a 0x238c4758849028e 0x25740cf81c704aa 0x31c10e861305e6) (w 0xfaa0a3c25b008e 0x1fcc32180990c56 0x17fc0e3c0c70c26 0x11c16287f1028e))) (q (q (w 0x132c3bc4047843a 0x190c10782cd10a6 0xec406386130c2e 0x51e023821d006e) (w 0x83c12dc24310d5 0xdc1d88147058a 0x31c10e8613008e 0x51e70587f6808f)) (q (w 0x27b428c8b6908c5 0x876321804704a2 0x184c30b82bb0639 0x51c41b429f818e) (w 0x96c1374147853e 0xdec4ae81c684b7 0x51c162825b051a 0x3340e586130f5a)))) (q (q (q (w 0x1fc42b680c7008e 0x1fbc10e87f6808f 0x1fba063c047006e 0x11e02380370b02) (w 0x1fb4023821f018d 0x31e0bd83bc808f 0xd6c3c1858b0959 0xe040c28747041a)) (q (w 0x11d46418571065a 0x3360ac841704be 0x51e32183a3182d 0x27a0acc1010849) (w 0x115204fc06f00f6 0x229c4e7837b033e 0x193c211852b01da 0x1fda0c2c04709c6))) (q (q (w 0x47c03841c78e4a 0x47e3f4877f0aea 0x92427881c70fce 0xdcc0fe81ff008e) (w 0x72e3f884290c86 0x14bc61385270a45 0x33c4c7420d89c6 0x8763218b2516ae)) (q (w 0x2c941d5813308c5 0x3c160823d0cfa 0x1f8420f855d07a6 0x138c615849f0aea) (w 0x7f40c387f7008e 0x72c214864306e6 0x10020e5c7f10e4a 0x73c0e5421f81c2))))) (q (q (q (q (w 0x1d4405541cb841e 0x15d4360801b0fe6 0x13c419c877f00e2 0x2c3200dc419008e) (w 0x311433080c508e6 0x90c23187f30c66 0x190c58481850a32 0x6c3f48b6104ee)) (q (w 0x71c0e580470fce 0xc141d781de8037 0x61634181cb0036 0x6c0c2839d1611) (w 0xf6c5d6401b8fe2 0x170c2b0845f0b32 0x15c402386bf0a12 0x5841568208830b))) (q (q (w 0x3c0808de0839f 0x1f6c0b083b7039e 0x107c27184a90962 0x118c0248c6083bf) (w 0x3c08081590a56 0x5440a28525039e 0x107c2ae81df030a 0x138c3f485750fc2)) (q (w 0x185c0e3801b008e 0x25cc1d440498396 0x8343f581c70092 0x6e3f880470036) (w 0x229a024c7251079 0x2234076804905a6 0x1c2024c0470036 0x14b427187e913a2)))) (q (q (q (w 0xdec1eb80470036 0x1a0c02487e7114e 0x11c00d888d01da 0x12424f85008093) (w 0x6c29684e314a6 0x6c02384df008e 0x6cc649401b8b6e 0x140430c82a08093)) (q (w 0x2344227802b00e6 0xfc429784e3083a 0x1ce36588668057 0x8fa0c2c01b0ff1) (w 0xf0c12b86ff0cd6 0xca42f083e307c2 0xe5c11584151b96 0x15ac2af845b007a))) (q (q (w 0x33d423681a6838f 0x81c1a58c9503e6 0x71a0e5c8eb124e 0x2e0c2c785090b7a) (w 0x15ac5c3877d0e5e 0xf42b681ca838f 0x16f42b5855f08b6 0x9ec0b182e50fce)) (q (w 0x1cec3af81c70fd2 0x46c2c78b871706 0x2d720e3c1850ad6 0x1520e5c783140e) (w 0xf1410082a90cd6 0x1e0c3e481cb066a 0x15ac2af85c30956 0x23ac3c089268397)))))))) (q (q (q (q (q (q (q (w 0xdec1f089b2839f 0x23b44f2861f0fe6 0x1f6c3fb8367181e 0x12ac14781cb0fd2) (w 0x6140e385c30962 0x2962f380a4838f 0x2920e3c1c70fd9 0x1faa052c16118c2)) (q (w 0x71e3f6816f038e 0x2940efc4bf08c5 0x249a0f9c27d18c2 0x1b2406a86b50dde) (w 0x8a44b78383007e 0xfe582828518be 0x10ec007840b1421 0x7cc02b806900de))) (q (q (w 0x17042df803f0fce 0x2a440a2850902a2 0x15242dd856d0fee 0x71c0c285bb0d06) (w 0x23ac103834a807f 0x15e3b0803d124e 0x8061c486b50d91 0x9c41328103014d)) (q (w 0x233c3f3839b079e 0x118a053c7e902a2 0x11fc097811119c2 0x15c0e78ce3018a) (w 0xd9c05382410402 0x17042df856d0fee 0xfc3f4811b02a2 0xfe3f581c7030a)))) (q (q (q (w 0x15b41208201039d 0xfc3f640578b7e 0x1b0c35586c8807f 0x21c50187e8814f) (w 0x54437c88cf0fce 0x1f82097c1c7007e 0x71c01f812f024a 0x140c231403f8fda)) (q (w 0x2d1c2b689910fee 0x3f408183a10bb6 0x16ec34185490fce 0x33c5af4125807e) (w 0x5ba097c629012a 0x4bc4404125824a 0x6c52d856d0bb6 0x16fc053412f807e))) (q (q (w 0x37244bc82330786 0x8a449382070652 0xe0c4b7846d01aa 0x1fa40928509025e) (w 0x3f413187f6825f 0x4be01f812f0ada 0xb6c40785110e69 0x20020e3cc0b0ada)) (q (w 0x1cd438c817300f2 0x3f42ed80cf0fee 0x14240c283a9038e 0x1fb401f8125025e) (w 0x16fc12c8ce2807f 0x3dc05b40798b1e 0x8cc33585131202 0x15421784150e22))))) (q (q (q (q (w 0x1dec0848e81014e 0x1c4c01e87c91686 0x338c3c187550e3a 0x1704582856b0abe) (w 0x242205bc0790396 0x1c6c37080f70212 0xf8c279805d0dd2 0x10d421d874b0e8e)) (q (w 0x3a0405384890c7e 0xee443b894c814f 0x3744207866b070a 0x13dc01e843513de) (w 0x2c142e080b7014e 0x157c2b580790396 0xc7c08a87c6807b 0x157c2b683e10a36))) (q (q (w 0x1fcc3c987e8814f 0x15b4053803d0fee 0xe6c3db403d8236 0x2de3fb87e90fb6) (w 0x142401f803d0309 0x10fa01ec16f0fd6 0x7140e5893d0b82 0x25bc03c82290d92)) (q (w 0x14240c286390706 0x15ac2af803d007e 0x11b426c846681ef 0x15c34b83871626) (w 0x15b47528285039e 0x15e31c856b0abe 0x25241c888ed10f9 0xe32084c881109e)))) (q (q (q (w 0x338c0ba86eb034a 0x4962b5855f192a 0x56c02e88770e45 0x4942558bad087a) (w 0x32c06a84f7117e 0x15e75280a700ae 0x14242b680f70212 0x46c01e803f0036)) (q (w 0x377c2368aea814f 0x1faa07bc6390706 0x1cd440540a7814e 0x1e4114830102e6) (w 0x15c2b7855f0a12 0x1cc15387b90ade 0xfc01e801b0a12 0xf60538399014e))) (q (q (w 0x15e2608dab1779 0x2cf43ba83ef13dd 0x36d46d587bf02f2 0xa1c6e183310c4a) (w 0x15842b8869103e2 0x29e0b081f280e7 0x2be2084c22d1af5 0x4960d983cb0cfa)) (q (w 0x18b40c585cf0c01 0x16d446d412f84e6 0x594322835082f3 0x1a4007418b8b4a) (w 0x1a4c3228462834b 0xc2c23141c582ca 0x1402026c363009a 0x169402641c78c3a)))))) (q (q (q (q (q (w 0x131c05684628397 0x1c3a056cc4b14f6 0x24343f641f184ce 0x4fc4c9814a83e7) (w 0x3ee0b180fb021a 0x180a086c421001d 0xa2100c59b0b42 0xd0c3a340298e7a)) (q (w 0x2fe4007420d8662 0x14bc27189e316b2 0x8a629681ca841f 0x8ae14188f51381) (w 0x8b60ab83371841 0x1fc2119c13b001d 0x39443f0423d8216 0x1ff41e5423f8346))) (q (q (w 0xa0212cc2ef0366 0x9fc5c7810f0946 0x96e2d981630736 0x20a2133c5f30b65) (w 0x19d4512426f8366 0x146304889300a2 0x2e7a0e2c55d0389 0x6cc3b64271927a)) (q (w 0x19ec6828d2484ef 0x190c0d98c930c12 0xa363b18ab48503 0x24820f8c1f103f9) (w 0x24843f3415382a6 0x12ec231428f8ff2 0x69603781a4853f 0xa8629d8c2f0549)))) (q (q (q (w 0xa9660386490ef1 0x1fca153cc4d001d 0x11a215dc7eb005e 0xe5413a42cd8206) (w 0x9d6500835506ca 0xac608182b11389 0xf6059803d0fd9 0x2112169c5b502b1)) (q (w 0x9c43242db8656 0xb6e16d886e804f 0x29aa172c7cf1aa5 0x4f4177c8870882) (w 0x16b40d687f685e7 0x1d942878438835b 0x400f80150ce6 0x23ac142860d0f12))) (q (q (w 0xc06493820d0e76 0x1bea0b3c1670a79 0x9d453383c7035e 0x62a0b3c27b02ce) (w 0x4cc11a418b9522 0x2a441b783f908c6 0x1ca211ac1f70206 0x38e06781fd01c6)) (q (w 0x9d64e5849b0eb9 0x62212dc39b04b5 0x2c4c02a86410b12 0x10ba0c4c6910ae2) (w 0xc2e3c284e108b2 0x3a18bc3cd00a9 0x171c07140fb81f6 0x369a071c3a10bb6))))) (q (q (q (q (w 0x3ea18ec3430c46 0x87c1d381791856 0xbca07dc4e30bb6 0xb2c0ea421f9b6a) (w 0x99a18fc691158a 0x122133c6630c36 0x5c4151404980a2 0x2e0c5c4878280a3)) (q (w 0x552192c5730ac6 0x1d2c08d832502ce 0x73e3fb87e9039e 0x1f82195c2270e31) (w 0x73c19783438fbe 0x1f9c49387f70656 0x1fa4166801b0ff2 0xf7c20641cf8166))) (q (q (w 0x1a443d0843d0766 0x27bc20a432f8962 0x1b8405a86730bca 0x12c4197805b0eca) (w 0x1fcc0c488fb02b6 0x1cec3be87270f96 0x8343a5874d01c6 0xf9c3488c3f0496)) (q (w 0x23ac4938285039e 0x1f9c059801b0ff2 0x2d63f787e9059a 0x6b40288c3f0fc1) (w 0xb343f380b50fe2 0xbba05ac7ef0fd2 0x92c0b883d506f6 0x2a41f38691010e)))) (q (q (q (w 0x1fb401f87f1035a 0xc9c13d842d016a 0x6c3fc87e7124e 0x2cc3f787e9059a) (w 0x407a87648153 0x1cbc39d81830006 0x1a44125820d0e1a 0x5cc39a89270fee)) (q (w 0x1fbc00d87f911d6 0xe3f382850166 0x10b405480fd0c22 0x1fbc3f482cd0166) (w 0x249c10388ea8153 0x5cc39a87f6816b 0x1f9c05a80a881eb 0x2a63f787e9059a))) (q (q (w 0xf0c0a889070051 0x89c4bc827304fa 0x5cc3f08dc903ca 0x11b41938329033e) (w 0x23ac17f89250fee 0x39c1c1892712de 0xed434182c5050a 0xa6059801b0ff2)) (q (w 0x3a05ac1570649 0xfe407086750856 0x3860fb89e3046a 0x2d43358ac50e95) (w 0x1f8437c8925128a 0x40c13b863101c2 0x6c3fc842d007a 0x3860d982f10166))))))) (q (q (q (q (w 0x19b45428ccf0bd9 0xc6c3f98daf07c2 0x60e21684df0fda 0xd340c180e10fe1) (w 0xaac1418af881c3 0x60e059833900ce 0x6cc0c180e10fed 0x259a014c0290fce)) (q (w 0x2b940fe800f09d6 0x1fdc39a80950322 0xc0d9842b0306 0x3f42ed80cf0c22) (w 0x2cc21680a90052 0x3d43f940038fde 0xcd473282af0416 0x6c3fc80a90006))) (q (q (w 0xc92001c0b30fde 0x59c3ef87e102aa 0x1cfa04ac74b0053 0xb3c23681a70052) (w 0x1fc41958095070e 0x1f9c14287f7035a 0x2cc166801b0ff2 0x35c6e480aa8053)) (q (w 0x56c197801300b6 0x1c1c39387cb0312 0x4aa04ac74b0e9a 0x2cc412083310ae2) (w 0x38c3f98095070e 0x92c14280030aea 0x6c3fc80290d22 0x1fa416687e70166)))) (q (q (w 0x1fa411e84f10fde 0x2440f040958fde 0x11b402d837b087a 0x1b9c0de895c80b7) (w 0x13443ed805b1a5a 0x32c06982670952 0x1fb401f81a30fe2 0xa4348824b012a)) (q (w 0x1f9c13d8003085a 0x1fa4166801b0ff2 0xc2a014c0b30fde 0x7d43c48673015e) (w 0x171c0fe83070e8e 0x5b89e2 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,387349703685373972),(2,19647073949300804330627091),(3,66527433515093),(5,100609676443681),(6,249),(11,1013427578131259513),(12,1148555909662122156),(13,17114521721),(15,37936842579973),(16,7674683292164526555269),(17,1139516820878729288),(18,62871558990289055327068295),(19,1013426472713093184),(20,31435244478758997312503848),(21,65894390228328419189760040),(22,15369674824),(23,15369674953),(24,15369429044),(26,59243416400315122732539956),(27,123703179010133),(28,47832446869511),(29,31434100690541789248200710),(30,7933054824774252634165),(31,64987585124560023427915816),(32,28413077566735306117972040),(33,423386197420032007),(34,8228171198163775103124),(35,17114497145),(36,631421359017918298573497483304),(38,1139534415682797783),(40,1013428127954116765),(41,1071980968544747697),(42,1648387290794016846),(43,2535571094356827459098052686889001),(44,36573732573906038142869533),(45,33434403679219125911974996438824347827506304581653),(49,1144053407936053374),(50,972894629849505844),(51,105015642398841),(52,79723788034088),(53,110510717673609),(54,110510717607976),(55,79723788017704),(56,562985691240636436),(57,2576175536109233845583188723146793),(58,110510650499112),(59,900795251014271017),(60,38386973869003474156822569),(62,527407191676933740242582233161),(64,139102516093015),(65,557137703068984307806350213277),(66,855784546461073555),(67,16912711765),(68,140200013889576),(70,140199477780520),(72,8449622201790757052456),(73,21104030036372685446239567487525290016),(75,3099219652964123844614),(76,8781713154506115956788),(77,572025875844210733),(78,137999850397758),(79,62568405139633267327148072),(80,7674750846158937096327),(81,7674638256168252833927),(82,8043717261627418091656),(83,981871040161447976),(86,140202833805527),(88,9334520931187173957652),(89,120),(90,14942434710188626288669),(91,824245051793604624),(92,4686035998007196393489),(93,122106193690957169941643293),(94,968374537145409671),(95,38388006891177951707627582),(96,981896882443124862),(97,309516445619280198076710854692),(99,2109620688964945342841769637093417),(100,237713202851774116047855476780),(102,309516445471715248288376889361),(103,15168036904),(104,125909182636233),(106,3173222820734921252885),(108,86321663205428),(110,117107988783156),(111,86321663090740),(113,125908511531048),(114,117107988668468),(115,572025876515315765),(116,1139527816062410804),(117,9224385462233481183389),(119,1787976884513071108),(120,423386198628032519),(121,572008835561480214),(123,38385793097221177853755396),(125,69218936232262049397645353),(126,125357748330601),(130,968374534258720808),(131,17114808510),(132,499942443484323884),(133,123709488275649),(134,1031441422455193640),(137,8080543201829485658269),(138,468429891147636781),(139,15168315599),(140,123709488177345),(143,475406757596495665631452299304),(145,4686035980413466746909),(146,968382784287989800),(147,35738288889877),(148,572025876515356719),(149,2474728823049017546345404615213100),(150,534854476883351222128501760041),(151,8449563658843757846568),(152,14647106637932219383812),(153,7564025361115448058004),(155,9335115469570778382486),(156,2576168106051072734124731871535159),(157,118761685901447),(158,2361467000100808409132),(159,959370085461631123),(160,1139528367697559616),(161,123155771826209),(162,123154966519841),(163,17114603713),(167,11602063208964857975651991795072845887106684665900),(169,4686035980413466550289),(172,999917328870793351),(174,123709689569484),(175,12483698833),(182,869298094524833937),(183,10469777493),(188,1031446924644491461),(194,14429438073),(195,95118829191208),(196,906210496763794023533355827232),(197,139103322169501),(198,90718635196456),(199,125905154768936),(201,95118829854772),(202,15101255825),(203,292768063391244305),(204,76473007717332883029270569),(205,1026915284114505769),(206,1026911433608568873),(209,116558701961237),(210,80274080735272),(212,1992455546985175367684),(213,100617059360808),(214,15101075580),(215,11745419304),(216,100616522227752),(217,12282290216),(218,130855373692968),(221,76473265985272811695153204),(222,14905541237433698803765),(223,819750800901324841),(224,1116994424627699753),(225,120411020501140),(226,1148541614937514141),(227,7969952822022347350069),(228,563017027187785773),(229,139103322177751),(230,9334881264242776244252),(233,140201222529064),(236,17114603560),(237,101716034101288),(238,91820295004200),(239,119860794851473),(241,8043753310768690602117),(243,139104865656919),(244,828762948495523990),(245,101166814920744),(246,828757448319205416),(248,56221397012697277078241320),(249,16913170529),(250,220455974060076),(252,869295341517209652),(253,1842040971433844782),(256,1031448024693006549),(258,38388006927186405009727526),(260,7933059331675972051077),(263,968391031363395741),(264,12819292332),(265,4686035980413466746921),(266,123709555400861),(267,1067459227310989472),(270,1148539963522252840),(271,314474551271776011940933238820),(272,1031448574113259726),(273,138554371768461),(274,8707709974639616860300),(276,139103322169557),(277,6789226060328819474483),(278,4685909879623900373021),(280,28412966872730374338822148),(281,972895730904744068),(282,5132034002409779003846944143679636),(284,6936777500419930759220),(285,2576173048440578835925082298351638),(287,7822122104324419395625),(288,69825297080375),(289,1148543811880140841),(291,1139511321575981201),(292,140202162528296),(293,572024226576769071),(294,1139511322648936488),(295,8449410521610939695156),(297,571992889958408224),(298,17114636454),(300,891818841843621928),(301,8301904128514372903062),(302,3099179116718851145732),(304,37782916828106973918961705),(305,16980418753),(306,106114751782952),(307,68009752068149049893576829),(308,1017933926738911284),(309,25389656068923176257732614),(310,136901613223976),(311,824228557307437096),(312,38388006882170751916015662),(314,1148543814027886792),(315,100616857894952),(316,6107619413),(317,12953460776),(318,11879456808),(320,9408798854825701965864),(326,9408708775684785545364),(327,9371765713300472725533),(328,12282388532),(329,12550823988),(330,12013690932),(331,65289853027069074268921897),(333,106115556941876),(334,1121500773102043188),(335,981899631423725713),(336,136904298897568),(337,123709488275616),(338,1148541613997940919),(339,972894627433595012),(342,77076658673141387415822388),(344,74961665957369358910537911),(345,846777896961876020),(346,103916265185332),(347,101715899752500),(348,1837537373954097228),(349,14295007304),(350,846777896961998900),(351,828760198978109492),(352,846774597487591476),(353,846777896022474804),(355,74961665921339463051092116),(356,123617277034373528068292625),(357,69827377356839),(358,118210453495848),(360,1148524020469547165),(361,118211594543239),(363,118211795820727),(364,118211594543254),(365,1013427572224737344),(366,106113677631585),(370,29017429782565180408381468),(372,1139533865389334624),(373,101717106917416),(374,136901614297140),(376,14430101670),(377,38388006747045169297997868),(378,106115287646248),(379,9408623190248629870644),(380,9408771827179080302737),(381,8191327264457543008388),(382,139101174431904),(384,170161456297023164783209935899113134817300),(385,1116998273120780329),(386,1116998273119723561),(390,15101313169),(391,391843407506776071),(392,8449563658843488419880),(393,12483657775),(394,101709120962600),(395,13503588687835732623441),(396,562985690300915729),(397,9335083949320987803688),(398,572025878931218477),(399,4686036001853406519304),(400,15101313040),(401,8707894651365021622478),(402,14942434710188626018333),(407,67299590963000855324857628331914436616),(413,292758717542432797),(414,7859182271294428389428),(417,16980123676),(420,8449568153646620778548),(423,1022420481855356980),(425,106115557081245),(427,103916399468596),(428,139100906020916),(430,123708011642932),(431,1013428127953821748),(432,117108525670452),(436,828757449729155124),(438,139100905775156),(440,4575197900431155626012),(441,140203706269883),(442,1139536614437593294),(443,9408744807232529891380),(444,855785096552300596),(446,544991085417013256),(453,846777897297674292),(455,4686035994709265457196),(457,534854476883409767271974215721),(458,12953575596),(463,119305065365576),(464,15369691343),(466,38388006927186405009727496),(468,10470006881),(470,125909249400884),(473,69827377619015),(475,77076695566629534834950196),(477,17114456236),(484,828762946817654836),(485,124258102992936),(486,69827377635407),(489,103915527053364),(491,77078171598920196925407414),(498,69827377741871),(499,68723436593172),(500,55531041890309),(502,846779546632224820),(506,6936696433976565342260),(509,1031444175731146949),(510,828760199582089268),(511,139100905914420),(512,1031442526463230085),(513,7084121750183130882103),(516,7379166059376108929044),(520,828762948495392820),(521,125907840344228),(523,562985690569449504),(524,562980193548214313),(525,117662039375993),(527,118208037281844),(531,123709488275657),(536,140203102314702),(544,499951789333135404),(545,270246217769164845),(546,65289853040595266313822249),(547,109960826789897),(548,2048704128861739008102404838277124),(549,968389382498730167),(550,1139541562978107444),(552,869299193969295412),(553,35738289020960),(555,106115287662644),(557,224306412503116),(559,968391031027638324),(565,564565040962561218605871243316),(566,34088551882759),(568,571992890495377430),(570,436884902009708561),(571,14228357245),(573,4686036001857030864941),(574,1139523418821107852),(576,118761551274131),(577,35737752207393),(579,572025878663061551),(583,118761551192116),(584,17114636423),(586,3837359664329499680776),(587,7121298999746991915048),(588,122106193690957170881167389),(590,7859141735599918260276),(591,117107988676660),(592,1148524020200898612),(594,12483698728),(595,14430101649),(598,436900846203306001),(599,51682885427219),(601,968391031363182644),(602,1013416031379972253),(603,68177841807444),(604,117112150016204),(608,562979093835259945),(609,125907236134964),(614,7711207437308577259537),(617,118781573913544846685339688),(621,968389381893906455),(622,1121520016703365172),(623,123709488275639),(624,14757823148216879308818),(626,1000293937535716012892723871773),(630,436896997912944672),(631,139104999710772),(636,3837215523849904463880),(637,9334899245653924028484),(650,972891332455571592),(651,3837251565841264443409),(655,968391031362986036),(658,1148515222295814196),(659,7859258841836291145780),(660,959353042293112966),(664,572025876515356727),(666,828762948562386984),(667,4464566958540355608614),(671,490947338857463852),(672,1139516819603095592),(673,788187116173033512),(674,314474552452529779289507725340),(677,9408857406568660320428),(679,1076477972109123721),(681,17114816720),(683,1148513574035103796),(684,572025876515373109),(685,15101255800),(686,140202431127709),(691,1013431975707943069),(707,16979968052),(714,3542202753600629358668),(715,104465887019143),(718,136903694671924),(729,8301904132362797957277),(738,140202833616936),(739,15369347112),(740,959370087072161844),(741,15369347124),(742,1071980420131061933),(748,4686036001855554265096),(752,1819489987679658030),(753,4612176966317611827237),(756,8191178622027387027601),(759,842263300809064500),(760,123709488177312),(763,855784546461073543),(770,1148543813423792321),(796,571987392802971689),(797,4685765758937326682129),(806,1013431976580464800),(809,572025876515373116),(832,391853303446970375),(838,85770296074293),(851,67294743462145358904603691075447914528),(864,454896551404675113),(875,572025879400980509),(876,123709353959617),(877,83019436843078),(879,9334723594822894395433),(881,869298093920936096),(882,213858904293420),(883,222652312633348),(886,309514329740787404001386004512),(890,12953329760),(891,9335011875782755852436),(892,85768417058849),(894,571990141984759834),(900,1071980970491101384),(904,3320765255823988736044),(906,855785096552529959),(908,16980123822),(916,125908712857806),(917,968378385838825650),(920,855785096552431751),(922,16980418724),(923,123709957988512),(929,216057927548972),(931,217707194990636),(933,222105241501740),(934,224854020571180),(940,454899300049502253),(942,17114636486),(945,106114751635604),(946,10846933240811196956678),(947,16711688244),(949,101167352086678),(959,562985691240636452),(964,26643038307),(965,123708011126856),(968,16710795336),(970,8302003219252859297939),(973,563017027993190445),(974,1013430327178821792),(979,572010484829003831),(982,8322211925),(985,1013427027905683604),(994,1324106122894049299),(995,3837377668281373466665),(998,959377234770149510),(1000,1026930674324283433),(1002,117107988004892),(1007,16980123805),(1038,16980123821),(1044,824249999797526615),(1045,139101174472756),(1091,69827377741886),(1093,69825297276990),(1097,15973376166),(1099,76473782489592829501210756),(1105,138003206545556),(1116,1116981226327769152),(1119,3837359656632179826705),(1123,17114325164),(1127,101709120978984),(1131,1819487788119474205),(1137,32989040255012),(1139,972894631259349140),(1140,13893181616),(1141,30240126828564),(1142,16980418748),(1148,123709488275604),(1155,16980222140),(1157,1026935627428962436),(1158,16912228437),(1162,69825498669118),(1171,32989040254996),(1174,571992890495352870),(1177,972894631259349128),(1182,499949041896489006),(1183,743151116342337574),(1188,76469022657601429519638569),(1195,572010484829167686),(1204,2089213),(1207,571992890495377446),(1211,14228103265),(1212,69822679752751),(1218,12953518237),(1245,139103590695076),(1253,1148543813423841480),(1256,118761551708181),(1262,855785096552300595),(1264,16980271292),(1265,117110270566547),(1267,986391683225854100),(1269,1013431976379195542),(1274,16979255349),(1275,117108525670534),(1276,1139536613296578748),(1284,15369552038),(1291,4685909879623900274705),(1293,1013428676904648840),(1298,77078245336349749439611014),(1302,140204712583325),(1308,15167725703),(1309,125352446599209),(1312,17114808542),(1326,17114341553),(1327,1013428676904157319),(1333,69827377872958),(1349,752158315597078564),(1352,139102919516317),(1355,16980402364),(1356,16040542380),(1361,37478951172067865758367772),(1366,122609976590540),(1369,62871559003799854209179781),(1373,118211795820692),(1377,118209782145156),(1378,69827176046639),(1380,129756332163183),(1385,16711606324),(1386,122060220833993),(1390,999917329072070806),(1403,57181383270436),(1404,968378385771675814),(1410,69825297129531),(1414,118211795779732),(1418,563007134804353069),(1419,572025876515348512),(1428,17114603665),(1429,4464566955791106752548),(1431,572024229395554366),(1432,69826370822199),(1438,4021840617514677665836),(1440,9334908288592877338781),(1443,15168102575),(1447,4648863265240792809516),(1449,292764215503224849),(1450,562985691509088288),(1453,16979968157),(1455,1139540459775164573),(1461,17114439873),(1464,14631444681),(1466,572025878461554743),(1473,1824027674583752780),(1474,14942434723934132338750),(1479,12953534641),(1481,981902929958609095),(1484,972895731106570441),(1487,69827377872990),(1490,936844940499099788),(1491,17114808495),(1494,3837359659931050475552),(1497,140203571937456),(1500,563017030878896181),(1502,4021840609816753848364),(1505,1013428677307343008),(1514,1139548160047677613),(1516,15839568036),(1517,15839568068),(1518,100615448576132),(1519,12282159236),(1531,123709958054089),(1532,972894630990553221),(1539,140202833731774),(1546,1013428677844213893),(1551,571992890830938160),(1552,571992890830938144),(1557,122060220809351),(1565,4686035998007800373303),(1566,118211795853513),(1570,454893802491289620),(1576,139103590383803),(1582,130856313757862),(1584,7563957791726800871560),(1586,31434395847454166983286789),(1590,436884902144081949),(1601,436884902143926289),(1602,71637267500358471861739718),(1609,17114382502),(1622,16617114660564635238629881849370001412),(1632,572025879535558743),(1635,1148556458746839212),(1640,138003005079700),(1642,123709353959584),(1644,9224227824150620070045),(1648,139101979811997),(1658,33539064520742),(1662,123709958037705),(1663,1013427027637182621),(1675,123709957972128),(1680,38386900045993434027507756),(1681,4464566973385440542788),(1683,53332622811168),(1685,119311306784854),(1688,136903760986196),(1697,3837359664329499680836),(1699,454892702778335252),(1708,572004986935435337),(1718,572025878663061566),(1720,15973761159),(1723,27204041026120537960800260),(1725,499942443484299308),(1727,589327770019236242009468158039),(1747,69827377856572),(1749,454896551270432809),(1751,454910297112125460),(1754,68723436593188),(1775,2398355985748178935849),(1791,572025877991931983),(1802,563017030409134125),(1812,68726725025851)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2753257 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x29ac44383070881 0x244097837b03fa 0xfc0d187f106a6 0x92c26987c300b6) (w 0x1f9c1428003085a 0x1a442ed80cf059a 0x6c3fc82630fee 0x3f430880b30fde)) (q (w 0x1fa421680b30052 0x1f841ed86f68053 0x5fc4718341022a 0x98c3f887f3007a) (w 0x10b404d87f7035a 0xb343f3801b0ff2 0x26c3fb405b8166 0xa402d80fd04c6))) (q (q (w 0x10b43f482cd0fce 0x2cc3f7801b0ff2 0x2c32014c003018a 0x38c0088327112e) (w 0x67c12e826b013a 0x25bc002822d08da 0x1fc4278842d0706 0x1fbc47c801b0ff2)) (q (w 0x2cc0148003018a 0xcdc05a8498800b 0x9dc31882350fc2 0x1f9c0d9810305e2) (w 0x1fe447c87f1000a 0xc06287ef0036 0x352002c0b30052 0x150c5ad405b8706)))) (q (q (q (w 0x1fc418d87f307c2 0x143f6803f0346 0x2cc3f78003085a 0x13d405784e0812b) (w 0xaa431e85e3173e 0x2ef457c82831126 0x1f9c23781f50366 0x2ee4094837b06fe)) (q (w 0x1a4419c855901ce 0x1fe400180950fee 0x2cc01487ef0036 0xcd42218c1e8007) (w 0x1f9c0818276812b 0xc04ac1ff012a 0xa43f7801b0ff2 0xc6c3f840038166))) (q (q (w 0x3f43f78005007e 0x16059842d0006 0xe141bf853f1771 0x143fb86910ab2) (w 0x1fe401480030c22 0x25405987ef0036 0x1fbc00d87f90052 0x163406440038166)) (q (w 0x3c4236837d0b26 0x1d1c1c781310072 0xf9c49383010302 0x2cc348824b11d6) (w 0x97400f8d42800b 0x12bc12080431af6 0x1c2c685751982 0x2cc348824b050a))))) (q (q (q (q (w 0x2e7c28584348053 0x18f425485e30bd6 0x2f6432e86650fe6 0x238c6d381730c3e) (w 0xa1400189f50fee 0x279c099815c8073 0xf543f0839504ce 0x1bd401c8327068a)) (q (w 0x1406280290fe2 0xc13d89f50fee 0x9642a78892800b 0x6cc1cd853505be) (w 0x1fa413d87e7119e 0x143418b84368053 0x5433987650a1e 0x32b43c48001003e))) (q (q (w 0xa1447583e70e8e 0x134c39c87c50f86 0x10da000c6910496 0xecc1e6801f0026) (w 0x3cc02a874701de 0x4e348824b0482 0xdec048857d0fc1 0x1fc45988a6b1a42)) (q (w 0x4c2c9858d0c82 0x92c26987c30002 0x1a4400280fd0c22 0xa43f489f50fee) (w 0x2cc001842d0a12 0x85c16e87f08003 0xe8c32e8cc70b8a 0x27d43fb86430c0a)))) (q (q (q (w 0x10b428487e904f6 0x26c00040058006 0x10b401480050ff2 0xc4fa87f70a12) (w 0x3484308814e8003 0x432002c691177a 0x9dc3f980ff01f2 0x1fb400281ff063a)) (q (w 0x6cc41487f1006e 0x4a43f3837f08de 0xce407385591b4e 0xc00089f50fee) (w 0x7643f840138166 0x27d43fb811f002b 0x13c40018001076a 0x2cc00987f9008e))) (q (q (w 0x6cc0338048803f 0x9d410e40298c86 0x5fc0ff87f3118e 0xa43f3877f003e) (w 0x1fdc00080130ff2 0x2cc001850913ea 0x16c04b4001885a 0x48c03888e308da)) (q (w 0xe19c838308e2 0x1b040b987350fe5 0x1c62009c00111c6 0x2c3200fc5db168e) (w 0x1f1c15783db018a 0x1f9c00f87f302f6 0x430b803d0026 0x235a00fc42d0166)))))) (q (q (q (q (q (w 0x1c640908227064a 0x1fe405986170162 0xc9c47687f30036 0xd0c0598001003e) (w 0x1fdc3f481ad0fe2 0x86434e8bd48053 0x18c42ed87350646 0xb8c0cf84488073)) (q (w 0xa0c1438289003a 0x5ec6d587c7055e 0x40c3b580390fe6 0x4c3ed87e7094e) (w 0x1a0c1da830508ea 0x430b842d007a 0xe841ba40138166 0x8945d281fc8073))) (q (q (w 0x132435d807f0d3e 0x584231819d0c5e 0x145c3ed84a70412 0x2a4401c87f302f6) (w 0x4c19383370fc2 0x430b842d007a 0x6645ed40138166 0xfe2ed87350c52)) (q (w 0x25243f686df11f1 0x430b803f0fe6 0x4c3f840498166 0xa63fb80290092) (w 0x1f8421680fb0079 0x430b80290aea 0xc7c37240558166 0x97406b805d0e02)))) (q (q (q (w 0xabc3e38289003a 0x185c0bd8db50552 0x184197401d8166 0x1c843e1818902b6) (w 0x15d431c87430e96 0x2cc30b817b1b6a 0x2b14165853680b7 0xbcc038c6910166)) (q (w 0x1fcc0bd8db500b6 0x6c3fc87e900aa 0x15605980290002 0x741bf85711779) (w 0xce43298bb90252 0xf42ba84f100aa 0x1a440008617085a 0x2cc00d87f90052))) (q (q (w 0x71c10089ea803b 0xf6271852d00a2 0x1a0c16281c11309 0x2cc3548001010e) (w 0x282428e85d480ab 0x118c0cf84c70ace 0x2e3c223811303aa 0x2d1c2d9825104fe)) (q (w 0x5c402a87e70736 0x176c01e87ed010e 0x185c21687f30742 0xa435480b30002) (w 0xa5a01ec01d0fe2 0x429680510d1a 0x14406187ec80a3 0x430b803d02f6))))) (q (q (q (q (w 0x743f880290166 0x40c4ee8056803b 0xdec1bf87e708de 0x194c1098bb90252) (w 0x743f483050672 0xa434880010d06 0x1fbc059801b0ff2 0x2cc30b8072803b)) (q (w 0x5b405b81c08053 0x75c3f08061088e 0x7c19382030682 0x1243f880130fd2) (w 0x1fbc30b842d0d06 0x400e81750166 0x19c57c40138fee 0x8143f38283033e))) (q (q (w 0x7400984190982 0x185c3f7801b0ff2 0x56a009c0b30002 0x1d0c24a872100c2) (w 0x330401486ed1af6 0x1c24385750b1a 0x2f6200ec0b30c2e 0xec3f9861f02e6)) (q (w 0x26143f080590dae 0x1a0c16286810382 0x185c0098007096e 0x7e3f480b30002) (w 0xf6c1d983cd0869 0x11bc2b48bdb167a 0x14a2014c6d70c3e 0x20c12d876301fe)))) (q (q (q (w 0x2d1c01487e113c6 0x142421687f30bb6 0x4c00384b70fda 0xa605980010c2e) (w 0xa40bd8071043d 0x743f8801f0fce 0x2cc30b8007096e 0x763f480010026)) (q (w 0x151c09686af052d 0x142421686830b76 0x4c00384b70fda 0x7e05980010c2e) (w 0x118c0dc85cd0a95 0x1fc41eb8c071afe 0x19dc33c86a1003e 0x1b443f985850cea))) (q (q (w 0x18141d18a5d0daa 0x142421686830c86 0x185c00980070fda 0x6a200fc0b30002) (w 0x814144805d00be 0x7240f783a50832 0x7c3fc8691003a 0x4c00384b70fd2)) (q (w 0x7605980010c2e 0x4a41bf846f0009 0x292002c6531b4e 0xdcc010815f00ee) (w 0x176c2dc8117011e 0x5843f989cb0922 0x151c2ae87db0726 0x1a0c2dd83a908ea))))))) (q (q (q (q (q (q (w 0xce43f68509085a 0x185c00384b7003a 0x190c00980b30002 0x301c1528242803f) (w 0x41a010c9cb097a 0xf6c062806719a2 0x1b043e382af0fce 0x1fc401087f302f6)) (q (w 0x1fb4284842d003e 0x1c25b801d0672 0x4c05980010c2e 0x8141418714803f) (w 0x140e4837b0fce 0x1fe434886530426 0xed419c8305003e 0x1c25b8683003a))) (q (q (w 0x2cc00086170026 0x4e16d88688003 0x12b200ec075014d 0x7e2f087111706) (w 0x2fe4240823308c5 0xa65488c3d0a5e 0x16d42d7802b08c5 0x27dc140402b95aa)) (q (w 0x58c17e403b83a6 0x126262829e807b 0x10040bc8159001d 0x112a028c4e307f6) (w 0x104c33d84631726 0x11c03140559376 0xdc040802680af 0x219a009c2e90026)))) (q (q (q (w 0x15c415c4027808e 0x228c25c80ea80b3 0x59429c87b31786 0x1762d581c480b7) (w 0x20ea030c5ab19f9 0x4f2031c61305ae 0x5ec03888871b6a 0x83c56e880b0b0a)) (q (w 0x18845c240738206 0x4b46da813d0e96 0x1cc41d817b00e2 0x2cc031852f0d22) (w 0x1c418e821e80c7 0x11bc063407182f6 0xce4059861304c2 0x5ec57b80c680e7))) (q (q (w 0x3362041c0b30c26 0x11da043c2d10d46 0x23e00087eb084e 0x1fac04781650be1) (w 0xac3f6408f8002 0x1fc400087eb0ada 0xac3f74091811e 0x1fba015c0010fd6)) (q (w 0x14cc0e540918122 0x118a04ac0010fd6 0x2543fb4097920e 0xb5c61087e6812b) (w 0x43f5801b0ff2 0x15bc3f6409d8166 0x1f840a1809d014b 0x1074092409d8fe2))))) (q (q (q (q (w 0x30843f383c106f6 0x274548801d028a 0x1fac059801b0ff2 0x24404a87f70002) (w 0xac052409d8fde 0x24404a87f10fc2 0x23a4231402b8fde 0x1fbc0158ce11522)) (q (w 0x1fa413d80010fd6 0x27604887f7013a 0x1f9c20e8a970795 0x7a054c0010fd6) (w 0xe0c1e1856b04ae 0xca40a2855f0152 0x1fb404e8327066a 0x1fe4548801d0fb6))) (q (q (w 0x1fdc01580290036 0x2543f880010fd6 0x7e05987ef0122 0xac00f87df0fd1) (w 0x1f8200fc0910fee 0xa640424029814a 0x286c52f87cc8057 0xaa042c53900da)) (q (w 0x118a015c1b300ce 0x1e7403a85151266 0xa3c0a981510fb6 0x1f9c29c84cb0d7e) (w 0x142400b80850056 0x27d43fb80010fd6 0x335203ac0b3003e 0x36c02d40918dea)))) (q (q (q (w 0x2443f480750fc2 0x14240598017010a 0x43f587f1003e 0xc9c0b1813e80eb) (w 0x255c00787ed04d6 0x35ec37383b30022 0x10c12081bd0fd2 0xa1461d84af0136)) (q (w 0x18f40da826f0fce 0x1f842438cc10d8e 0x1a4403a858d0aea 0x27d43fb80010fd6) (w 0xec1d44011803e 0x11c0ec87f10fee 0x2cc00087eb13ea 0x1d6408f403b803e))) (q (q (w 0x302021c2850fd2 0xe8c5b581070d42 0xec3f3804304f6 0x13c415d81d90fe2) (w 0x1fdc00887f9008e 0x1fac00f80b313ea 0x1eb425b40118002 0x4410a823e803f)) (q (w 0x43f58533084e 0xec01f87f28077 0x1e2c3f4808f0fee 0x1fc405980110002) (w 0x33fc34684448077 0xaec30983930fd2 0x14e43f7801f0022 0x1fac059803b002e)))))) (q (q (q (q (q (w 0x18a00bc7f10002 0x43f5852f0726 0x1fcc18e80170aea 0x2cc00d87f90022) (w 0xee00b8977058a 0x239c4f38b9908c5 0x58c0f9852f09c6 0xc06283270fd2)) (q (w 0xec3f388eb11c6 0x1fac35485750fc2 0x1fcc0bd80170002 0x1fbc00d87f90022) (w 0xb5c3f540038166 0x2744475403b8002 0x14bc271803b0fce 0x440bd80010fd6))) (q (q (w 0x1f6c06282468077 0x5c0088475055e 0x351c03c822a807f 0x118a021c011002e) (w 0x2784225852b008a 0x2a4420e876b06de 0xc140818043018a 0x1fac34180230fd2)) (q (w 0x1f8400d87f90002 0x1fdc01d87ed0ade 0x10e0598011002e 0x32c07b803d0fd1) (w 0x10c3f381c111d6 0x1fb42b783e90fc2 0x5ec00187f70076 0x5c00886830fe6)))) (q (q (q (w 0x2cc3f7801b0ff2 0xc01789768007 0xee00b80010fd6 0x5cc4768327007d) (w 0x15bc3f08a9100aa 0x1fac00b802f0fda 0xc01187e90002 0x1fdc05987ef0002)) (q (w 0xc9c47640238076 0x1fe400883831bbe 0xa201ec0b30036 0xf43f489f906ce) (w 0xec3fb80230fce 0x1fac3f78003005e 0x1c2001c0170002 0x44309800700e6))) (q (q (w 0x2cc001801f0002 0x8c04387f88047 0x1fa419382c500ce 0x20c1a287e100e6) (w 0x40088613000e 0x8e0598003003e 0x35b40798c650461 0xf42014c0070b1a)) (q (w 0xa43fc83a314ba 0x704142830f188a 0xd143f480230fce 0x1c0418073064e) (w 0x7c00086830c26 0x2cc0088003002e 0x37fc2bb8040800f 0x1fe413c84d70b1a))))) (q (q (q (q (w 0x1c15d80470fda 0x2cc0008003003e 0x154c5204001802e 0xecc1e68d228007) (w 0x12f42d38002800f 0x231c10e40038862 0x1d744e585c70936 0x5e02f85d88023)) (q (w 0xf52011c00104d1 0xa6000829b0ec6 0x1cd2017c0e30fdd 0x431480390376) (w 0x2d419d80ba8073 0xc43f3403b8fc2 0x106c01c87f6807b 0xfe00085408073))) (q (q (w 0x130a01cc0390fe9 0x9b4343404189fa 0xe2022c0010087 0xd646284039801a) (w 0x17bc0fe40558002 0x35ec3f0822706c2 0x187c6d38e29067e 0x221c2c98bd90b8e)) (q (w 0x63c3488a6b0f36 0x1fa400083830072 0x41ae402f805e 0x1f842ba87f100bf) (w 0x63c01782f5067a 0x24f2017c0010072 0xb02031c56100fa 0x24b40e8828302e6)))) (q (q (q (w 0xcb40848d7b0342 0x29ac329879b064e 0x1c600083830d22 0x129c6158209001d) (w 0x320c3f087db083e 0x16143f784e30aea 0x1ce0008383110e 0x1d63f0833f0ca5)) (q (w 0xe403987f106be 0x1e600087ef0706 0x164c19f87d500e1 0xaec30b88870ca6) (w 0x1e41c180390bba 0xbc3fa87e90002 0x107c028845e80f3 0x58c000836113ce))) (q (q (w 0x1fc41d480010536 0x1fbc08580390fde 0x1f841b0806280a3 0x15d42438cc10ae2) (w 0xd8401440638002 0x13343ed40298002 0x141418685d107b6 0x185c39b8d170972)) (q (w 0x16a42cf87288107 0x196427e85d2810f 0xadc1ea8bd90bfa 0x17c0438083056a) (w 0xe5403187f10dea 0xaec30b85db0b96 0x402880390bba 0xbe01780790fea)))))))) (q (q (q (q (q (q (q (w 0x187c35881fb00b1 0x1a3c00c82270cbe 0x11fc2498a25037e 0x95424882430c86) (w 0x42e589cb0eba 0x10b400d80108033 0x1fd401787f9005a 0x181400c87e88023)) (q (w 0x10b43fc801b058a 0xbc01c87f1005a 0x8200cc0110fea 0x4400c802d085a) (w 0xbc3fa87f90036 0xa5406e82be8023 0x417a833c8033 0xb633e83ac8043))) (q (q (w 0xf200cc0010031 0x17da008c0110002 0xbe0008291036e 0xf60008361049d) (w 0x34c4028c6850021 0xf2031c01109e2 0x882016c001005a 0x155c1dd8ba70cea)) (q (w 0xb6000855d005a 0xf600080430021 0x5440b4863b0fb5 0x18c61d87f10542) (w 0xf60088039007a 0xf43fc802d0751 0x14401c853b0fe2 0x1fa2016c7e70022)))) (q (q (q (w 0x4008802d0ece 0xf240208210805b 0xd242ce8bdf053a 0xb400882ed0522) (w 0x11c3fa40118002 0x11343238b5e805b 0x5bc2e5890d0c52 0xe600080110fda)) (q (w 0xf60008161076d 0x2ab2020c0110fd9 0xd5c1f640438276 0x1eb43f740518002) (w 0x1e6000819280c7 0xda2041c001057d 0x415e40878002 0x24600082c0811f))) (q (q (w 0xd8204ac0010585 0x406e409b8002 0x29600080e4813b 0xa42054c0010529) (w 0x414940ab8002 0x2c6000882a815f 0xc5205bc00106d9 0x41c540bb8002)) (q (w 0x30e00083c88183 0x2b4a063c00107a5 0x41fe40c98002 0x34e00083fe8197) (w 0x107a06ac0010821 0x422840d78002 0x376000845e81b7 0x123a070c00108d5))))) (q (q (q (q (w 0x455140e38002 0x39e000849c81cb 0xaca075c0010941 0x425940ef8002) (w 0x3ce00084ee81e3 0x149207ac0010a3d 0x429340f78002 0x3ee000845681f3)) (q (w 0x732083c00106f1 0x42c341098002 0x436000835e8217 0x1722089c00109b9) (w 0x401a41158002 0x45e000849e806b 0x262018c0010061 0x40fc40998002))) (q (q (w 0x48600085ca823f 0x362074c00101d1 0x417640d98002 0x19600080648247) (w 0x37a092c0010535 0x415640df8002 0x4be00083f4825b 0x17ba098c00105ed)) (q (w 0x417a41338002 0x4f6000834e8277 0x2a09fc0010319 0x4175400b8002) (w 0x53e00081868287 0xdda0a9c001092d 0x412641558002 0x56e00081ec82b3)))) (q (q (q (w 0x120a082c0010209 0x4188415d8002 0x59e000823882bf 0x2fa000c0010111) (w 0xc4a044c5770aca 0xe43f840bf8046 0x48454c80988073 0x1fdc31480550022)) (q (w 0x15dc05f871080ab 0x12342b28e2908c6 0x1e6c5ba861f0c56 0xe0c535863d0132) (w 0x1a4409085db0022 0x2ec0af40998742 0x1b8c0df40bf8022 0x19320afc6091ae2))) (q (q (w 0x2e7c0fe85850046 0x4940af863d0c8e 0x1fa405f847702e2 0x1fbc06883a10132) (w 0x1fd400180370ff2 0x15400685db0242 0xe01c80410022 0x4634a854d0d8d)) (q (w 0x17a011c0df001d 0x165413840398276 0x1f9a020c5770aca 0x49404740038006) (w 0x26605781fc80ab 0x2fe3fa81130fd1 0x1caa013c02710c5 0xc400140d180ce)))))) (q (q (q (q (q (w 0x2f45a081fc8007 0x84405580d7001e 0x14bc17d4031816e 0x44405340bd81ea) (w 0x40404580690292 0x27c104406982c2 0x9f40b08069001e 0x2cbc2c280b90fb6)) (q (w 0x15d43f080d716ea 0xc0c3fb86910706 0x45c02180bc8117 0x2aec2978c3d013a) (w 0x2d42728c6c8087 0xe0c3f086f9013b 0x119416c8462813f 0x25e411d837101da))) (q (q (w 0x5445d684530786 0x2a4406e80e107b6 0x245404f811b016e 0x1aa402180fd0fd6) (w 0xc1c184e30116 0x10c04f87ea8117 0x1440f8404381d2 0x4fc043806f00f6)) (q (w 0x1f6c0b08069001e 0x1cc2c2858f0172 0x15d43f080d7110e 0xe0c04580430fee) (w 0x55c04e40438fce 0x10c3f640518706 0x10e3f487ef0fea 0x1a62b886a70e95)))) (q (q (q (w 0x1be00180b701c1 0x30a021c0430fe1 0x1ce0a18105022e 0xf6c0b088bf0fb5) (w 0x1fac27180dd00de 0x94c16b87eb0076 0xc00587f30c26 0x1a410787ea8077)) (q (w 0x15d470a8b170fc2 0x94c01d87f70d22 0x40c00587f300e6 0x20a01dc7ed0006) (w 0x1fd2034c0a5027e 0x1fc43f780430076 0x24f4598403b8fd2 0x15ac5d6897901ca))) (q (q (w 0x24541e183c108a6 0x10e1f080510706 0x2cc40cf863d18b9 0x114c4bc80e519ea) (w 0x740a283c30782 0x762b787e10706 0x10c0a281a5014d 0x1aa4548801d0fd6)) (q (w 0x15bc3f080d7121a 0x1f9c001803b0fe6 0x3c0508406803b 0x132403f812f08fa) (w 0x2a440b084a708c6 0x5bc3ed80d7016e 0x13c450b856d0fee 0x1f9c001801d0076))))) (q (q (q (q (w 0x8ec26d8240803b 0xf044bc820301ca 0x278405381450786 0x35c03680b71522) (w 0x1aa420e83830fc2 0x7407e890d0ade 0x7451d80030076 0x222a00ec7e70006)) (q (w 0x49c6d786690272 0x461c185790022 0x1fa43fa801d0fe1 0x42406887f6803b) (w 0x10e08281430156 0x1fdc17081590421 0x2ac02185750206 0x5dc54540438286))) (q (q (w 0x11d41bd80e505ce 0x146055825f1906 0xc4012c025001d 0x1443ed8161025e) (w 0x1fcc05b861301ae 0x170c2b681f30952 0x94c08184f1160a 0xc6001811b0016)) (q (w 0x94c641837f00a1 0x12401240518016 0x1f6c0b0812f0bd2 0x184c06b8a9100a2) (w 0x15b43fb80b70fe6 0x96001811b0206 0x92024c0030fe5 0x960b780310b0a)))) (q (q (q (w 0x2eb427d893d0d85 0x1fcc3f580b707c2 0x157c2788d2703e6 0x10d2018c0030016) (w 0xac41f0840b0b7a 0xc42c287f30fd6 0x943e8800b04a6 0xec021816f0006)) (q (w 0x1fd43f487f1003a 0xe541e7401d8fde 0x7f4132812502c6 0x4940a7808f015e) (w 0x8609d809b0042 0x96058827b02a5 0xfc012814f0729 0x3c09f8094804b))) (q (q (w 0x1fda018c115022e 0x843f08575004a 0x152010c01d0fda 0x843f840258136) (w 0x58c07880e08043 0xc27187e1024a 0x1a7416980968077 0xfe05884e301e6)) (q (w 0x207428280330335 0x3cc33c80910006 0xfc08b84e30162 0x242c23c80a28067) (w 0x260018009080a 0x221c5cf83891af5 0xcc2ba87f6807f 0x843f6801d0076))))))) (q (q (q (q (q (q (w 0x15bc1a140218fe2 0x74010856d0fee 0x8606c8022803b 0x343f7801d0fe1) (w 0x14243d38140803b 0x743fb81e7003a 0x56c04c80e68047 0x100c011403383d6)) (q (w 0x7c3fa4023803a 0xb7a021c01d0077 0x2ac0a1805180ce 0x10c3fa87e70366) (w 0x6ac0f440238046 0x6c439840558286 0x34011406f8286 0x1ce61d87e68047))) (q (q (w 0x15c424384170125 0x1ca03dc58d0d22 0x1fa400e807b0016 0x66a011c0430046) (w 0x3401140738196 0x9433f85008047 0x242012c13b0136 0x8dc49e407b8436)) (q (w 0x118c26a82c680ff 0x158403f847f1bfe 0x49404d857113ce 0x15d45cf87e102c6) (w 0x8c2c68509110e 0x10a00ec043003a 0x1fc4006801d12ee 0x32145618136803b)))) (q (q (q (w 0x14cc265841d182a 0x137c00e40238006 0x16e04d805a8087 0x39c4f18bdd00a9) (w 0x1fba02ac0ab00d2 0x4343f7407f8452 0xe0c03f87f700ea 0x10c3f7407f803a)) (q (w 0x33a021c07f0fce 0x1fe05b810b152e 0x16945fb80110fd5 0x16ec3f6807f0fc2) (w 0x1fdc0218049003a 0x1fe0cb83208023 0x442d2818b0fc2 0x743f787f70706))) (q (q (w 0x3143ca84088023 0x3bc0478173001e 0x2ac3f689070182 0x34c08180d4810f) (w 0x3f2043c01d010e 0x50c08280870046 0xc024801d0fce 0x1fe03f801c8047)) (q (w 0x6543ed844709f1 0x1fc1bd8af9033e 0x62c3f0804d0a66 0x184c3f380ab0b4a) (w 0x1fdc3f780110046 0x460218049003a 0x742dd83830111 0x8e02180110fda))))) (q (q (q (q (w 0x8400780790121 0x91402581fd018e 0x52c57c814d021e 0x40c2d2816501ae) (w 0x8c3f380ab00ce 0x10c00887ef08ee 0x156c3f74011803a 0x102008c01d0022)) (q (w 0xf8404480070712 0xa8c08c87ed0fd6 0x1243f785bb0dea 0x7400887e9035a) (w 0x14b408b8500800f 0x13c2bd87ed09c6 0x19c16f87e101b6 0x1f9c07d80ab096a))) (q (q (w 0x743f481ad000e 0x1fbc05f80110fde 0x1ea003c01d0022 0x4d407083950cfe) (w 0x5ac04d81250052 0x12f432f40118006 0x19ec111870900a6 0x151419380e1026a)) (q (w 0x46c04d816500b6 0x1fb40a185090b76 0x7c354801d006e 0x1bf2010c0030c7a) (w 0x8403a4023823a 0x29ac44385930b22 0x2ec0a187e70706 0x212010c007003e)))) (q (q (q (w 0xa607e853901c6 0xcc018813d1471 0x2dd42c88545064e 0x1543f587e700fa) (w 0x16ec08d809b00b6 0x7c00e80370fda 0xf040118d208063 0x4a42be838316ea)) (q (w 0xac0074023867e 0x2ac033806900de 0xc43f080230fce 0x7c3f686911c2a) (w 0x124010801d006e 0xe43f44021800e 0x1fb2010c01d0042 0x8400180370052))) (q (q (w 0x863fa8007003a 0x14242dd80130fed 0x7e00f80068027 0x184c5ba859300e1) (w 0xc0a011c0070092 0x59c0074029876a 0x1fac0028597064e 0x740b2805b13c6)) (q (w 0x19c05586911c2a 0x2e7a002c0070092 0x187c12884d11592 0x369c1e287db1a42) (w 0x1f8419f83190afa 0x2c1298b17000a 0x1a4470a801d0052 0x1240038021003e)))))) (q (q (q (q (q (w 0x26c01187e68053 0x1f8419f85308047 0x41a011c0230fce 0x348422d83b30db6) (w 0x143f0857d0ad2 0x19c1298b170e9a 0x385401480230016 0x124010801f0d22)) (q (w 0x7401b87ed000e 0x4c00e4005800e 0x1fa2009c005000e 0x4600e805b0022) (w 0x7e18186d90fd5 0x12bc01f80170dcd 0x124309874b1a42 0xccc0954017800e))) (q (q (w 0xe1c14582411662 0x5e2be8691002e 0x164c2c8817d1aed 0x2b141f282d51656) (w 0x1a0400b83890342 0x124003857d0d22 0x7c02f87e8802f 0x4400b87e0803f)) (q (w 0x10cc6ac82e48023 0x2bdc0eb866d068e 0x2c5423d8da70bea 0x7c008862302ee) (w 0x7401b85bb0fce 0x1c02480210c26 0x17a008c0050026 0x4416287e901f6)))) (q (q (q (w 0xdc3f68005003a 0x163fa8007003a 0x1e00180730105 0x1fba002c00d0009) (w 0x1fd4008c005030a 0x5e00287f88027 0x158402c82c90e21 0x14240408056803b)) (q (w 0x7e00287f70022 0x324a010c01b0fdd 0x31c048402381f2 0x139c01181db035e) (w 0xa60e9809b0152 0xd425282231765 0x4fc1fb8b710266 0x74c014806d001e))) (q (q (w 0x2042ae80030136 0x8a014c7e1008e 0x1b4273801903ba 0xa4023803303a6) (w 0x15d400a40198fc2 0x2043fb80190047 0x6600b8011008e 0x13b45aa8b530039)) (q (w 0x16ec3ed81450ae2 0x740468130803b 0x26c3f580810fee 0x443f08015008e) (w 0x8c3f38019002e 0x11c00880810fee 0x14200ac7f5002e 0x50c055801f0366))))) (q (q (q (q (w 0x443f4019802a 0x11400280150032 0x141c004800e8003 0x1fa2004c0e300ca) (w 0xe8c0a9400f8002 0x3c13d87eb02aa 0x941d44015802e 0x20400787f70a8e)) (q (w 0x16ec00b801b0fde 0x9c00a87f5085a 0xe43f84015800a 0x3aa007c015001e) (w 0x92442540159172 0x5c27880470002 0x15b443a4019801e 0x3c00b84f1008e))) (q (q (w 0x66007801900c6 0x4ec00c85bb0029 0x13c402380011096 0x60228017001e) (w 0x3e00b89690fed 0x5600d80f110b1 0x2acc03580a9000d 0x3dc2678161007a)) (q (w 0x1fbc30980cd0fb6 0x1fd43f483030fd6 0x1fb400a809b0092 0x5c00783a90002) (w 0x58c14640078fe2 0xea400ac1250136 0x5c3f6800f000e 0x1e3c887e70fe2)))) (q (q (q (w 0x2d3c048822f127d 0x320c23a8309064e 0x16002800104be 0x1f6c267806b0079) (w 0x1f8404d89e3000a 0x1fa40ae84170aea 0x1fcc01d811f0c26 0x1fc400987f50fd6)) (q (w 0x1c05582c50fda 0x3e0018001002e 0x1a0c091839f0d15 0x1faa003c007001e) (w 0x1fb4003801700c2 0x4c401782a6800f 0x26c0e183af03c6 0xf463081de801f))) (q (q (w 0x4e2ae816101ee 0x2043f8801d0fed 0xc0c2a380088033 0x26c00c816101ee) (w 0x6c34183b5085a 0x1fdc2ba87e10002 0x5c3f880210102 0x2605987e7000e)) (q (w 0x4b417c80ff00ed 0x1f6c0b08013001e 0x151c0338417000a 0xb14516809b0fee) (w 0x1f4400d800b0156 0x434187f1085a 0xea425b40038006 0xe3f880030022))))))))) (q (q (w 0x2400180c90fe9 0x1fa2001c017000e 0x2043fb83a9002a 0x2cc00d87f10fde) (w 0xe3f68003002e 0x443f78d2b0159 0xc6459487da800b 0x2043fb805d0fc2)) (q (w 0x1fb40598001000a 0x1fa2000c003002e 0xc0008017028e 0xb400b400189e2) (w 0xd0002 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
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
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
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
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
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
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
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
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h15 h28 h44 h46 h51 h58 h59 h64 h76 h79 h116 h120 h122 h123 h128 h188
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u110 := (R u46 Z2329 46)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3920 u12 12) u76 76)
  have u81 := (R (R Z3921 u12 12) u76 76)
  have u33 := (R (R Z3926 u12 12) u76 76)
  have u97 := (R (R Z3927 u12 12) u76 76)
  have u115 := (R (R (R Z3933 u12 12) u51 51) u76 76)
  have u53 := (R (R Z3934 u12 12) u76 76)
  have u117 := (R (R Z3935 u12 12) u76 76)
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2753257 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3946,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u21 Z1077 21),Z1758,(R (R Z2593 u116 116) u122 122)⟩,⟨⟨Z290,Z4167,Z290,Z290⟩,Z1229,(R u37 Z1959 37),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨(R u79 Z556 79),(R Z1444 u76 76),(R (R Z2166 u110 110) u122 122),Z3412⟩,⟨Z903,Z1558,(R u46 Z2353 46),Z3651⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4033,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1111 85),(R u115 Z1801 115),Z2770⟩,⟨Z401,Z1293,(R u101 Z1998 101),(R u121 Z3143 121)⟩,⟨Z683,(R u85 Z1490 85),Z2214,Z3470⟩,⟨Z941,Z1588,Z2413,Z3749⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4067,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1159 85),Z1846,(R (R (R Z2829 u51 51) u53 53) u56 56)⟩,⟨(R u65 Z450 65),(R Z1339 u122 122),Z2048,Z3227⟩,⟨(R u79 Z760 79),Z1517,(R Z2271 u76 76),Z3506⟩,⟨Z989,(R (R (R Z1629 u28 28) u64 64) u160 160),(R u46 Z2450 46),Z3817⟩⟩,⟨⟨⟨Z160,Z4116,Z160,Z160⟩,(R Z1205 u56 56),(R u101 Z1895 101),(R (R u120 Z2909 120) u128 128)⟩,⟨Z503,(R Z1390 u123 123),(R Z2086 u33 33),Z3321⟩,⟨(R u79 Z805 79),Z1539,(R u46 Z2332 46),Z3604⟩,⟨Z1026,Z1726,Z2547,(R (R Z3918 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3952,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1082 21),(R Z1763 u97 97),(R (R (R u115 Z2642 115) u116 116) u123 123)⟩,⟨(R (R Z326 u5 5) u15 15),(R u57 Z1245 57),(R u37 Z1970 37),(R (R (R Z3101 u122 122) u123 123) u128 128)⟩,⟨(R (R Z642 u5 5) u15 15),(R u21 Z1449 21),Z2170,Z3420⟩,⟨Z921,Z1571,Z2385,Z3666⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4041,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u21 Z1130 21),(R u115 Z1811 115),(R u120 Z2790 120)⟩,⟨Z406,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2011,Z3158⟩,⟨(R Z692 u142 142),Z1501,(R Z2221 u123 123),Z3475⟩,⟨(R (R Z962 u17 17) u51 51),(R u79 Z1595 79),(R u79 Z2417 79),Z3765⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4071,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1169 85),Z1859,(R u120 Z2840 120)⟩,⟨Z466,Z1353,(R u120 Z2053 120),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u79 Z772 79),Z1523,(R Z2275 u76 76),Z3522⟩,⟨Z995,Z1643,Z2479,Z3824⟩⟩,⟨⟨⟨Z173,Z4124,Z173,Z173⟩,(R u120 Z1215 120),(R u46 (R u37 Z1907 37) 46),(R u57 Z2924 57)⟩,⟨(R Z507 u76 76),Z1421,(R u121 Z2102 121),Z3326⟩,⟨(R u79 Z812 79),Z1543,(R u46 Z2339 46),Z3612⟩,⟨(R Z1039 u116 116),Z1732,Z2557,(R (R Z3925 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨Z35,Z3960,Z35,Z35⟩,(R Z1102 u150 150),Z1774,Z2661⟩,⟨(R u79 Z343 79),(R u121 Z1265 121),(R u37 Z1974 37),(R u57 Z3106 57)⟩,⟨(R u79 Z648 79),(R u21 Z1461 21),Z2188,Z3428⟩,⟨Z925,(R Z1579 u15 15),Z2394,Z3690⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4050,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 Z1141 21),Z1821,(R u120 Z2794 120)⟩,⟨(R u1 Z417 1),Z1319,Z2029,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R Z721 u110 110),Z1507,Z2252,Z3493⟩,⟨Z970,(R u79 Z1599 79),(R u79 Z2424 79),Z3774⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4103,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1182,(R Z1869 u116 116),(R u115 Z2850 115)⟩,⟨Z478,(R (R (R Z1364 u28 28) u59 59) u155 155),(R u120 Z2057 120),(R (R Z3259 u123 123) u128 128)⟩,⟨Z777,Z1527,(R u46 (R u37 Z2285 37) 46),Z3557⟩,⟨(R (R Z1011 u28 28) u148 148),(R Z1654 u128 128),(R (R Z2485 u110 110) u128 128),Z3866⟩⟩,⟨⟨⟨Z180,Z4132,Z180,Z180⟩,Z1219,(R u46 (R u37 Z1914 37) 46),(R u57 Z2928 57)⟩,⟨Z532,Z1427,Z2117,Z3353⟩,⟨Z819,Z1547,(R u46 Z2343 46),Z3635⟩,⟨(R u21 Z1046 21),Z1749,(R (R Z2565 u58 58) u178 178),(R (R Z3931 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z4024,(R u1 Z40 1),(R u1 Z40 1)⟩,(R u85 Z1107 85),(R u115 Z1797 115),(R (R Z2669 u51 51) u56 56)⟩,⟨Z353,(R u121 Z1277 121),(R u101 Z1988 101),(R Z3129 u53 53)⟩,⟨(R Z669 u69 69),(R u85 Z1481 85),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3446⟩,⟨(R Z930 u81 81),Z1584,(R Z2408 u15 15),Z3742⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4056,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 Z1145 21),(R (R Z1842 u44 44) u164 164),Z2799⟩,⟨(R u65 Z434 65),Z1331,(R u120 Z2043 120),(R (R (R Z3207 u110 110) u122 122) u128 128)⟩,⟨(R u79 Z753 79),Z1513,Z2260,Z3500⟩,⟨(R u115 Z980 115),Z1609,(R u79 Z2428 79),Z3810⟩⟩,⟨⟨⟨Z147,Z4111,Z147,Z147⟩,Z1193,(R u37 Z1879 37),(R u120 Z2901 120)⟩,⟨Z491,Z1372,(R u57 Z2070 57),Z3317⟩,⟨Z797,Z1533,(R u101 Z2313 101),Z3598⟩,⟨Z1016,(R Z1658 u128 128),(R (R (R (R Z2511 u17 17) u33 33) u51 51) u53 53),Z3872⟩⟩,⟨⟨⟨(R Z272 u5 5),Z4140,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u120 Z1224 120),(R u101 Z1938 101),(R u121 Z2941 121)⟩,⟨(R u79 Z550 79),Z1435,(R (R (R Z2141 u44 44) u58 58) u170 170),Z3375⟩,⟨Z897,Z1552,(R u46 Z2347 46),Z3642⟩,⟨(R u85 Z1062 85),Z1754,(R (R Z2588 u116 116) u122 122),(R (R Z3939 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3949,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u21 Z1078 21),(R Z1760 u97 97),(R u115 Z2636 115)⟩,⟨Z291,Z1235,(R u37 Z1960 37),Z3052⟩,⟨(R u79 Z557 79),(R Z1445 u76 76),(R Z2167 u122 122),Z3415⟩,⟨(R Z906 u17 17),Z1560,(R u46 Z2354 46),Z3661⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4034,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1112 85),(R u115 Z1808 115),Z2771⟩,⟨Z403,Z1294,(R u101 Z1999 101),(R u121 Z3144 121)⟩,⟨(R u46 Z684 46),(R u85 Z1493 85),(R Z2217 u123 123),Z3471⟩,⟨Z942,(R u79 Z1589 79),Z2414,Z3752⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4068,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1166 85),Z1849,(R u120 (R u115 Z2837 115) 120)⟩,⟨Z455,(R Z1340 u122 122),(R u120 Z2049 120),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u79 Z763 79),Z1518,(R Z2272 u76 76),Z3517⟩,⟨Z990,(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3820⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4121,(R Z162 u12 12),(R Z162 u12 12)⟩,(R Z1206 u56 56),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R (R u120 (R Z2910 u116 116) 120) u128 128)⟩,⟨Z504,(R Z1391 u123 123),(R u121 Z2093 121),Z3322⟩,⟨(R u79 Z806 79),Z1540,(R u46 Z2333 46),Z3608⟩,⟨Z1029,Z1727,Z2548,(R (R Z3922 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3953,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 Z1083 21),Z1765,(R (R (R u115 Z2644 115) u116 116) u123 123)⟩,⟨(R u79 Z331 79),(R u57 Z1248 57),(R u37 Z1971 37),(R (R (R Z3102 u116 116) u122 122) u123 123)⟩,⟨(R (R Z644 u5 5) u15 15),(R u21 Z1452 21),Z2181,Z3424⟩,⟨Z922,(R Z1574 u15 15),Z2387,Z3668⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4042,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1131 21),(R Z1813 u97 97),(R u120 Z2791 120)⟩,⟨(R u1 Z408 1),(R (R (R Z1311 u28 28) u58 58) u154 154),Z2016,(R u46 Z3166 46)⟩,⟨Z718,Z1503,(R Z2222 u123 123),Z3488⟩,⟨Z967,(R u79 Z1596 79),(R u79 Z2418 79),Z3767⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4076,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1170 85),(R Z1865 u116 116),(R u120 Z2841 120)⟩,⟨Z469,Z1355,(R u120 Z2054 120),(R (R Z3237 u59 59) u191 191)⟩,⟨(R u79 Z773 79),Z1524,Z2276,Z3524⟩,⟨Z996,Z1644,(R (R Z2482 u110 110) u128 128),Z3825⟩⟩,⟨⟨⟨Z174,Z4125,Z174,Z174⟩,Z1216,(R u37 Z1908 37),(R u57 Z2925 57)⟩,⟨(R Z509 u76 76),Z1422,(R u121 Z2106 121),Z3327⟩,⟨(R u79 Z813 79),Z1544,(R u46 Z2340 46),Z3613⟩,⟨(R Z1040 u116 116),(R Z1734 u33 33),Z2560,(R (R Z3928 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4017,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1103 85),(R (R Z1788 u33 33) u51 51),Z2662⟩,⟨(R u79 Z344 79),(R u121 Z1268 121),(R u101 Z1985 101),(R u57 Z3112 57)⟩,⟨Z654,(R u21 Z1462 21),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3430⟩,⟨Z926,Z1580,Z2399,Z3694⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4053,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1142 21),Z1822,(R u120 Z2795 120)⟩,⟨(R u1 Z420 1),Z1325,(R Z2032 u56 56),Z3193⟩,⟨(R Z722 u110 110),Z1510,Z2254,Z3495⟩,⟨(R u115 Z971 115),Z1601,Z2425,Z3793⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4104,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1187,(R Z1870 u116 116),(R u115 Z2851 115)⟩,⟨Z479,(R (R (R Z1365 u28 28) u59 59) u155 155),Z2059,(R (R Z3260 u123 123) u128 128)⟩,⟨Z791,Z1529,(R u37 Z2287 37),Z3559⟩,⟨(R (R Z1013 u28 28) u148 148),(R Z1655 u128 128),(R Z2486 u128 128),Z3868⟩⟩,⟨⟨⟨Z183,Z4133,Z183,Z183⟩,(R u120 Z1221 120),(R u101 Z1932 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨(R (R Z533 u12 12) u15 15),Z1429,(R u46 Z2122 46),Z3357⟩,⟨Z883,Z1548,(R u46 Z2344 46),Z3637⟩,⟨(R u21 Z1050 21),Z1750,(R (R Z2566 u58 58) u178 178),(R (R Z3932 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4025,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1108 85),Z1798,(R (R Z2670 u51 51) u56 56)⟩,⟨(R Z376 u136 136),(R u121 Z1280 121),(R u101 Z1995 101),(R u121 Z3132 121)⟩,⟨Z671,(R u85 Z1482 85),Z2198,Z3447⟩,⟨(R Z932 u81 81),(R u79 Z1585 79),Z2409,Z3745⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4057,(R u1 Z91 1),(R u1 Z91 1)⟩,(R Z1154 u151 151),(R (R Z1843 u44 44) u164 164),(R Z2804 u117 117)⟩,⟨(R u65 Z441 65),(R Z1336 u122 122),Z2044,(R (R Z3209 u110 110) u122 122)⟩,⟨(R u79 Z754 79),Z1514,Z2261,Z3501⟩,⟨(R u115 Z981 115),Z1614,Z2435,Z3811⟩⟩,⟨⟨⟨Z148,Z4112,Z148,Z148⟩,Z1194,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R (R u120 (R Z2906 u116 116) 120) u128 128)⟩,⟨Z492,Z1373,(R u57 Z2074 57),Z3318⟩,⟨(R (R Z798 u12 12) u15 15),Z1536,(R u101 Z2320 101),Z3601⟩,⟨Z1017,Z1712,(R u121 (R u115 Z2516 115) 121),(R (R Z3895 u12 12) u76 76)⟩⟩,⟨⟨⟨Z284,Z4146,Z284,Z284⟩,(R u120 Z1226 120),(R u101 Z1941 101),(R u121 Z2942 121)⟩,⟨(R u79 Z551 79),Z1438,Z2147,Z3380⟩,⟨Z898,Z1553,(R u46 Z2348 46),Z3644⟩,⟨(R u85 Z1066 85),Z1755,(R (R Z2589 u116 116) u122 122),Z3943⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3950,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u21 Z1080 21),(R Z1761 u97 97),(R u115 Z2639 115)⟩,⟨Z293,(R u57 Z1239 57),(R u37 Z1961 37),(R (R (R (R Z3099 u116 116) u122 122) u123 123) u128 128)⟩,⟨Z558,(R Z1446 u76 76),(R (R Z2168 u110 110) u122 122),Z3417⟩,⟨(R Z908 u17 17),Z1562,Z2382,Z3663⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4035,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1128,Z1809,(R (R Z2776 u53 53) u56 56)⟩,⟨Z404,Z1296,(R u101 Z2000 101),(R u121 Z3150 121)⟩,⟨(R u46 Z687 46),Z1496,(R Z2219 u123 123),Z3472⟩,⟨Z944,(R u79 Z1591 79),(R u79 Z2415 79),Z3756⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4069,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1167 85),Z1851,(R u120 (R u115 Z2838 115) 120)⟩,⟨Z459,Z1341,Z2050,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u79 Z766 79),Z1519,(R Z2273 u76 76),Z3519⟩,⟨Z992,(R (R (R Z1632 u28 28) u64 64) u160 160),Z2466,Z3821⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4122,(R Z163 u12 12),(R Z163 u12 12)⟩,Z1213,Z1905,(R (R u120 (R Z2911 u116 116) 120) u128 128)⟩,⟨Z505,(R Z1392 u123 123),(R u121 Z2096 121),Z3323⟩,⟨(R u79 Z807 79),Z1541,(R u46 Z2335 46),Z3610⟩,⟨(R Z1037 u116 116),Z1728,Z2551,(R (R Z3923 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3958,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1084 21),Z1770,(R (R (R u115 Z2645 115) u116 116) u123 123)⟩,⟨(R u79 Z334 79),(R u57 Z1251 57),(R u37 Z1972 37),(R (R (R Z3104 u116 116) u122 122) u128 128)⟩,⟨(R u79 Z645 79),(R u21 Z1456 21),Z2183,Z3425⟩,⟨Z923,(R Z1576 u15 15),Z2388,Z3670⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4048,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1133 21),Z1818,(R u120 Z2792 120)⟩,⟨(R u1 Z414 1),(R (R (R Z1312 u28 28) u58 58) u154 154),Z2020,(R u46 Z3168 46)⟩,⟨(R Z719 u110 110),Z1504,Z2250,Z3489⟩,⟨Z968,Z1597,Z2420,Z3769⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4077,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1171 85),(R Z1867 u116 116),(R u120 Z2842 120)⟩,⟨Z476,Z1358,Z2055,Z3257⟩,⟨(R u79 Z775 79),Z1525,(R u46 (R u37 Z2278 37) 46),Z3525⟩,⟨Z1001,Z1646,(R Z2483 u110 110),Z3854⟩⟩,⟨⟨⟨Z177,Z4130,Z177,Z177⟩,(R u120 Z1217 120),(R u46 (R u37 Z1910 37) 46),(R u57 Z2926 57)⟩,⟨Z512,Z1424,(R u121 Z2109 121),Z3328⟩,⟨Z817,Z1545,(R u46 Z2341 46),Z3632⟩,⟨(R Z1041 u116 116),(R Z1735 u33 33),(R (R Z2562 u58 58) u178 178),(R (R Z3929 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4018,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1104 85),(R (R Z1791 u33 33) u51 51),Z2663⟩,⟨(R u79 Z346 79),(R u121 Z1271 121),(R u101 Z1986 101),(R u57 Z3117 57)⟩,⟨(R u79 Z656 79),(R Z1470 u157 157),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3441⟩,⟨Z927,(R u79 Z1582 79),(R Z2404 u15 15),Z3701⟩⟩,⟨⟨⟨Z87,Z4054,Z87,Z87⟩,(R u21 Z1143 21),(R (R Z1839 u44 44) u164 164),Z2796⟩,⟨(R u1 Z421 1),Z1326,(R Z2035 u56 56),(R (R (R Z3205 u110 110) u122 122) u128 128)⟩,⟨(R Z723 u110 110),Z1511,Z2255,Z3496⟩,⟨(R u115 Z972 115),Z1606,(R u79 Z2426 79),Z3794⟩⟩,⟨⟨⟨Z139,Z4105,Z139,Z139⟩,Z1188,(R u37 Z1873 37),(R u120 Z2888 120)⟩,⟨(R Z480 u12 12),(R (R (R Z1366 u28 28) u59 59) u155 155),Z2064,(R (R Z3262 u123 123) u128 128)⟩,⟨Z792,Z1530,(R u37 Z2290 37),Z3560⟩,⟨(R (R Z1014 u28 28) u148 148),(R Z1656 u128 128),(R (R Z2487 u110 110) u128 128),Z3870⟩⟩,⟨⟨⟨Z186,Z4138,Z186,Z186⟩,Z1222,(R u101 Z1934 101),(R u121 Z2939 121)⟩,⟨(R (R Z534 u12 12) u15 15),Z1431,(R u46 Z2124 46),Z3359⟩,⟨Z894,Z1549,(R u46 Z2345 46),Z3639⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z1752,(R (R Z2567 u58 58) u178 178),(R (R Z3937 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4026,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1109 85),(R u115 Z1799 115),(R (R Z2672 u51 51) u56 56)⟩,⟨(R Z377 u136 136),(R Z1282 u81 81),(R u101 Z1996 101),(R u121 Z3137 121)⟩,⟨(R u46 Z675 46),(R u85 Z1487 85),Z2201,Z3449⟩,⟨(R Z933 u81 81),Z1586,Z2411,Z3746⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4063,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1156 85),(R (R Z1844 u44 44) u164 164),Z2806⟩,⟨(R u65 Z447 65),(R Z1337 u122 122),(R u120 Z2045 120),(R (R (R Z3210 u110 110) u122 122) u128 128)⟩,⟨(R u79 Z755 79),Z1515,Z2263,Z3503⟩,⟨(R u115 Z982 115),Z1620,(R u46 Z2437 46),Z3813⟩⟩,⟨⟨⟨Z151,Z4113,Z151,Z151⟩,Z1196,(R u101 Z1889 101),(R (R u120 (R Z2907 u116 116) 120) u128 128)⟩,⟨Z495,Z1375,(R u57 Z2076 57),Z3319⟩,⟨(R (R Z799 u12 12) u15 15),Z1537,(R Z2325 u110 110),Z3602⟩,⟨Z1018,Z1723,Z2541,Z3908⟩⟩,⟨⟨⟨Z287,Z4147,Z287,Z287⟩,(R u120 Z1227 120),(R Z1957 u110 110),(R u121 Z2943 121)⟩,⟨Z554,(R Z1441 u76 76),Z2158,Z3384⟩,⟨Z899,Z1554,(R u46 Z2349 46),Z3645⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z1756,(R (R Z2591 u116 116) u122 122),Z3944⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z3951,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,(R u21 Z1081 21),(R Z1762 u97 97),(R (R (R u115 Z2641 115) u116 116) u123 123)⟩,⟨(R Z296 u69 69),(R u57 Z1242 57),(R u37 Z1969 37),(R (R (R (R Z3100 u116 116) u122 122) u123 123) u128 128)⟩,⟨(R (R Z640 u5 5) u15 15),Z1447,(R (R Z2169 u110 110) u122 122),Z3418⟩,⟨Z920,Z1566,Z2383,Z3665⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4038,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1129,(R u115 Z1810 115),(R (R Z2777 u53 53) u56 56)⟩,⟨Z405,Z1305,Z2009,(R Z3155 u117 117)⟩,⟨(R u46 Z690 46),Z1500,(R Z2220 u123 123),Z3473⟩,⟨(R (R Z959 u17 17) u51 51),Z1592,Z2416,Z3757⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4070,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1168 85),Z1855,(R u120 (R u115 Z2839 115) 120)⟩,⟨Z465,Z1352,(R u120 Z2051 120),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R u79 Z771 79),Z1520,(R Z2274 u76 76),Z3521⟩,⟨Z993,Z1633,Z2468,Z3823⟩⟩,⟨⟨⟨(R Z165 u12 12),Z4123,(R Z165 u12 12),(R Z165 u12 12)⟩,Z1214,(R u37 Z1906 37),(R u57 Z2923 57)⟩,⟨(R Z506 u76 76),(R Z1393 u123 123),(R u121 Z2100 121),Z3325⟩,⟨(R u79 Z811 79),Z1542,(R u46 Z2336 46),Z3611⟩,⟨(R Z1038 u116 116),Z1729,Z2553,(R (R Z3924 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3959,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,(R u21 Z1085 21),Z1772,(R (R u115 Z2646 115) u123 123)⟩,⟨(R u79 Z335 79),(R Z1256 u17 17),(R u37 Z1973 37),Z3105⟩,⟨(R u79 Z647 79),(R u21 Z1458 21),Z2185,Z3427⟩,⟨Z924,(R Z1578 u15 15),Z2390,Z3689⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4049,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1140 21),Z1819,(R u120 Z2793 120)⟩,⟨(R u1 Z415 1),(R (R (R Z1314 u28 28) u58 58) u154 154),Z2024,(R u46 Z3178 46)⟩,⟨(R Z720 u110 110),Z1506,Z2251,Z3491⟩,⟨(R u115 Z969 115),(R u79 Z1598 79),(R u79 Z2421 79),Z3773⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4078,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1180,(R Z1868 u116 116),(R u115 Z2849 115)⟩,⟨Z477,(R (R (R Z1363 u28 28) u59 59) u155 155),(R u120 Z2056 120),(R (R Z3258 u123 123) u128 128)⟩,⟨(R u79 Z776 79),Z1526,(R u46 (R u37 Z2284 37) 46),Z3545⟩,⟨(R (R Z1010 u28 28) u148 148),Z1653,(R (R Z2484 u110 110) u128 128),Z3865⟩⟩,⟨⟨⟨Z179,Z4131,Z179,Z179⟩,(R u120 Z1218 120),(R u46 (R u37 Z1913 37) 46),(R u57 Z2927 57)⟩,⟨Z528,Z1425,(R Z2112 u97 97),Z3351⟩,⟨Z818,Z1546,(R u46 Z2342 46),Z3633⟩,⟨(R u21 Z1044 21),(R Z1737 u33 33),(R (R Z2563 u58 58) u178 178),(R (R Z3930 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4022,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1106 85),Z1796,Z2667⟩,⟨(R Z349 u69 69),(R u121 Z1274 121),(R u101 Z1987 101),(R u57 Z3118 57)⟩,⟨(R u79 Z660 79),(R u85 Z1475 85),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3443⟩,⟨Z929,Z1583,(R Z2406 u15 15),Z3703⟩⟩,⟨⟨⟨Z88,Z4055,Z88,Z88⟩,(R u21 Z1144 21),(R (R Z1840 u44 44) u164 164),Z2797⟩,⟨(R Z429 u137 137),Z1328,Z2042,(R (R Z3206 u122 122) u128 128)⟩,⟨(R u79 Z751 79),Z1512,Z2257,Z3498⟩,⟨Z979,Z1608,(R u79 Z2427 79),Z3800⟩⟩,⟨⟨⟨Z141,Z4106,Z141,Z141⟩,Z1190,(R u37 Z1875 37),(R u120 Z2889 120)⟩,⟨(R Z481 u12 12),Z1369,(R u57 Z2067 57),(R Z3263 u123 123)⟩,⟨Z793,Z1532,(R u37 Z2291 37),Z3561⟩,⟨(R (R Z1015 u28 28) u148 148),(R Z1657 u128 128),Z2488,Z3871⟩⟩,⟨⟨⟨(R Z191 u76 76),Z4139,(R Z191 u76 76),(R Z191 u76 76)⟩,(R u120 Z1223 120),(R u101 Z1937 101),(R u121 Z2940 121)⟩,⟨(R (R Z537 u12 12) u15 15),Z1433,(R u46 Z2135 46),Z3372⟩,⟨Z896,Z1550,(R u46 Z2346 46),Z3641⟩,⟨(R u85 Z1060 85),Z1753,Z2586,(R (R Z3938 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4032,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1110 85),Z1800,Z2753⟩,⟨Z400,Z1288,(R u101 Z1997 101),(R u121 Z3138 121)⟩,⟨(R u46 Z681 46),(R u85 Z1488 85),Z2205,Z3469⟩,⟨Z936,(R u79 Z1587 79),(R u79 Z2412 79),Z3747⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4064,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1157 85),Z1845,Z2826⟩,⟨(R u65 Z449 65),(R Z1338 u122 122),(R u120 Z2047 120),Z3211⟩,⟨(R u79 Z757 79),Z1516,Z2266,Z3505⟩,⟨(R Z983 u81 81),(R (R (R Z1628 u28 28) u64 64) u160 160),(R u46 Z2439 46),Z3816⟩⟩,⟨⟨⟨Z157,Z4115,Z157,Z157⟩,Z1199,(R u101 Z1891 101),(R u120 (R Z2908 u116 116) 120)⟩,⟨Z502,(R Z1389 u123 123),(R u57 Z2080 57),Z3320⟩,⟨(R (R Z800 u12 12) u15 15),Z1538,(R u46 Z2330 46),Z3603⟩,⟨Z1020,Z1724,Z2545,Z3917⟩⟩,⟨⟨⟨Z288,Z4166,Z288,Z288⟩,(R u120 Z1228 120),Z1958,(R u121 Z2944 121)⟩,⟨(R u79 Z555 79),(R Z1443 u76 76),(R (R Z2164 u110 110) u122 122),Z3385⟩,⟨Z901,Z1557,(R u46 Z2351 46),Z3649⟩,⟨Z1076,Z1757,(R Z2592 u122 122),Z3945⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
