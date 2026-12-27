import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def s2722816 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 103916265447603) (lf 8389500973) (lf 17046986878)) (node (lf 86321931657363) (lf 8523358271) (lf 16980599003) (lf 17047683198)) (node (lf 6375858191) (lf 14027448519) (lf 3244337) (lf 6375858191)) (node (lf 1433773) (lf 123709890863261) (lf 3383707) (lf 1433773))) (node (node (lf 2617434119) (lf 136901614280873) (lf 16040960177) (lf 117659824472116)) (node (lf 47830433718279) (lf 1441187619047604256) (lf 1139544861982818492) (lf 47830433718279)) (node (lf 35736342732825) (lf 14027432081) (lf 3522881) (lf 35736342732825)) (node (lf 15906218149) (lf 8523604047) (lf 10200834072) (lf 15906218149))) (node (node (lf 684626317392527492) (lf 35738222026805) (lf 2056439) (lf 14362001475)) (node (lf 84122774184073) (lf 1859779) (lf 3227907) (lf 84122774184073)) (node (lf 123708011454609) (lf 1761367) (lf 3408215) (lf 123708011454609)) (node (lf 16040583343) (lf 193520556703776) (lf 10940022812) (lf 16040583343))) (node (node (lf 10134659219) (lf 139100906021021) (lf 17114783975) (lf 138552827412566)) (node (lf 120407060603027) (lf 1695939) (lf 3522841) (lf 120407060603027)) (node (lf 810742502000967812) (lf 136904298930391) (lf 3482023) (lf 810742502000967812)) (node (lf 12953460905) (lf 127008828350631) (lf 12886237248) (lf 12953460905)))) (node (node (node (lf 1597573) (lf 9002839869819446395028) (lf 139104127393965) (lf 1597608)) (node (lf 99516339658901) (lf 516143) (lf 2072701) (lf 99516339658901)) (node (lf 1318945) (lf 16040714439) (lf 3506485) (lf 1318945)) (node (lf 1925295) (lf 1826911) (lf 3539327) (lf 1925295))) (node (node (lf 11208351879) (lf 136902151184537) (lf 130857723101360) (lf 16644472884)) (node (lf 5838659591) (lf 106115288670369) (lf 1720444884831944766) (lf 5838659591)) (node (lf 35736342700049) (lf 712787) (lf 3195211) (lf 35736342700049)) (node (lf 3288719399) (lf 140202833862871) (lf 105563317338136) (lf 3288719399))) (node (node (lf 112710479126669) (lf 35738221977629) (lf 2056419) (lf 1884355)) (node (lf 119307280490633) (lf 127008023109831) (lf 3350935) (lf 119307280490633)) (node (lf 417827) (lf 1540278906820018198) (lf 3318163) (lf 417827)) (node (lf 35737416605713) (lf 123709890961617) (lf 10469531676) (lf 35737416605713))) (node (node (lf 14161240211) (lf 106115557073053) (lf 136905641107641) (lf 16644833376)) (node (lf 119859250954395) (lf 1053962173398220994) (lf 3440927) (lf 119859250954395)) (node (lf 127004935774343) (lf 123159866687640) (lf 3539315) (lf 127004935774343)) (node (lf 434227) (lf 1071983720075411622) (lf 14362001443) (lf 434227)))) (node (node (node (lf 1335443) (lf 170428463464486) (lf 17114718439) (lf 1376363)) (node (lf 810733704834072708) (lf 140200686117039) (lf 1711436586065690684) (lf 810733704834072708)) (node (lf 6509830173) (lf 1712209) (lf 3424567) (lf 6509830173)) (node (lf 4094042157) (lf 6510338135) (lf 98965710602256) (lf 4094042157))) (node (node (lf 1677795335) (lf 4094124083) (lf 1007667) (lf 13087801408)) (node (lf 118207768879239) (lf 869299194036617376) (lf 1148555360443678942) (lf 118207768879239)) (node (lf 88521223381137) (lf 14698602707) (lf 3391821) (lf 88521223381137)) (node (lf 7449468967) (lf 1008928926708973774) (lf 123155503644696) (lf 7449468967))) (node (node (lf 95667176464518) (lf 68723570810925) (lf 1728691) (lf 2031811)) (node (lf 7969822186296669536392) (lf 1035941177349128326) (lf 3547567) (lf 7969822186296669536392)) (node (lf 1466531) (lf 122610110881991) (lf 3490145) (lf 1466531)) (node (lf 11879702697) (lf 1013431976714698912) (lf 15436316700) (lf 11879702697))) (node (node (lf 1677893651) (lf 139100905971885) (lf 1121531563521802424) (lf 2031846)) (node (lf 10478020867438799962132) (lf 15906513101) (lf 3309863) (lf 10478020867438799962132)) (node (lf 6789194545579406164104) (lf 14967070875) (lf 3219847) (lf 6789194545579406164104)) (node (lf 12148170899) (lf 909419) (lf 1884195) (lf 12148170899)))) (node (node (node (lf 10000343173) (lf 106115288703145) (lf 17114718383) (lf 17047027838)) (node (lf 47830433718291) (lf 139650796044462) (lf 1139548161054703836) (lf 47830433718291)) (node (lf 4362346513) (lf 15101206735) (lf 3375425) (lf 4362346513)) (node (lf 12685025453) (lf 69825364451415) (lf 16644177936) (lf 12685025453))) (node (node (lf 92918464454791) (lf 12550824091) (lf 2056437) (lf 15772155968)) (node (lf 1261025489527685140) (lf 680003) (lf 1148553160883421374) (lf 1261025489527685140)) (node (lf 123705863938193) (lf 22817685524) (lf 3473749) (lf 123705863938193)) (node (lf 12819243183) (lf 193520556818512) (lf 16644243480) (lf 12819243183))) (node (node (lf 114909770817673) (lf 106115557187741) (lf 16980549813) (lf 17047249022)) (node (lf 1946378259) (lf 12175328519692063703106) (lf 3408153) (lf 1946378259)) (node (lf 3557072901) (lf 9076798002144061571222) (lf 3211631) (lf 3557072901)) (node (lf 11879686313) (lf 893027) (lf 1376419) (lf 11879686313))) (node (node (lf 1677893637) (lf 1564735) (lf 8523849851) (lf 2031851)) (node (lf 8117414157133615939732) (lf 1695823) (lf 3260715) (lf 8117414157133615939732)) (node (lf 828759099802173576) (lf 139103322218715) (lf 3441021) (lf 828759099802173576)) (node (lf 1387141674136125476) (lf 1925347) (lf 2031779) (lf 1387141674136125476))))) (node (node (node (node (lf 1106053) (lf 6936804533563976614036) (lf 16980484301) (lf 12080971828)) (node (lf 99516071190675) (lf 4362592303) (lf 16980598971) (lf 139654889193596)) (node (lf 10551960982613844508694) (lf 14966989007) (lf 3375413) (lf 10551960982613844508694)) (node (lf 1532077) (lf 139103322218653) (lf 3408255) (lf 1532077))) (node (node (lf 10134560903) (lf 136901614280857) (lf 15973843152) (lf 123157382692916)) (node (lf 5838675991) (lf 1441187618913386528) (lf 2089087) (lf 5838675991)) (node (lf 53328528777241) (lf 15101206673) (lf 3547567) (lf 53328528777241)) (node (lf 15906349229) (lf 123710025195735) (lf 10939990040) (lf 15906349229))) (node (node (lf 756683911430455428) (lf 68723839311931) (lf 2023651) (lf 15033172035)) (node (lf 101715631349911) (lf 1630279) (lf 3252619) (lf 101715631349911)) (node (lf 864779649611399312) (lf 52232641372183) (lf 3424599) (lf 864779649611399312)) (node (lf 16040452239) (lf 123710025212121) (lf 11275567132) (lf 16040452239))) (node (node (lf 10403094675) (lf 106115557138605) (lf 17114783959) (lf 139652339056726)) (node (lf 120409073885339) (lf 1794255) (lf 3244315) (lf 120409073885339)) (node (lf 1368103) (lf 123709622509721) (lf 3359091) (lf 1368103)) (node (lf 11879653521) (lf 131407143297191) (lf 548899) (lf 11879653521)))) (node (node (node (lf 1204359) (lf 9002857884217955877012) (lf 1135037413930401964) (lf 14362673238)) (node (lf 99516071190661) (lf 8523341871) (lf 208915598884972) (lf 99516071190661)) (node (lf 2214830105) (lf 16040845519) (lf 3522869) (lf 2214830105)) (node (lf 1532067) (lf 69825498701915) (lf 83572547584016) (lf 1532067))) (node (node (lf 13355901063) (lf 136901614182553) (lf 15973613744) (lf 138550545711156)) (node (lf 712727) (lf 869299194305118384) (lf 1720444884026638398) (lf 712727)) (node (lf 53328528744465) (lf 745555) (lf 3244363) (lf 53328528744465)) (node (lf 4228259887) (lf 140202833862863) (lf 10201096216) (lf 4228259887))) (node (node (lf 918828892453707908) (lf 68723839311925) (lf 2056403) (lf 876611)) (node (lf 6789122479188201341064) (lf 118211393151111) (lf 3416479) (lf 6789122479188201341064)) (node (lf 811043) (lf 1540282755446259734) (lf 3375457) (lf 811043)) (node (lf 1369129474381430828) (lf 123709890961569) (lf 13087506460) (lf 1369129474381430828))) (node (node (lf 7748434236364146507923) (lf 139101174472877) (lf 136905708437720) (lf 138553498501216)) (node (lf 981886983818403986) (lf 1679437) (lf 3490079) (lf 981886983818403986)) (node (lf 783718705347707014) (lf 136354006220952) (lf 3252619) (lf 783718705347707014)) (node (lf 483379) (lf 1108012517094375590) (lf 14362632278) (lf 483379)))) (node (node (node (lf 1597587) (lf 170428463464470) (lf 16040911055) (lf 1925288)) (node (lf 1237015) (lf 105565935583406) (lf 208915598770236) (lf 1237015)) (node (lf 2214797329) (lf 6510223439) (lf 3506487) (lf 2214797329)) (node (lf 3288702989) (lf 69825498701903) (lf 9664225296) (lf 3288702989))) (node (node (lf 1677795333) (lf 12819341499) (lf 679987) (lf 117660629778496)) (node (lf 83573018345606) (lf 869298094524989600) (lf 1148555360443678910) (lf 83573018345606)) (node (lf 106113677893785) (lf 14430134419) (lf 3375445) (lf 106113677893785)) (node (lf 7449600047) (lf 1144037465621479630) (lf 15436283928) (lf 7449600047))) (node (node (lf 113261375774854) (lf 68723570810909) (lf 9224480056518695862450) (lf 16912449603)) (node (lf 7969822190145161576584) (lf 663623) (lf 3383707) (lf 7969822190145161576584)) (node (lf 1859747) (lf 122609976533143) (lf 3514795) (lf 1859747)) (node (lf 106114751783057) (lf 1013431976446263456) (lf 16644276252) (lf 106114751783057))) (node (node (lf 29139004497941) (lf 139100905971869) (lf 136905708208312) (lf 16913318012)) (node (lf 103914654638235) (lf 14027432077) (lf 3162411) (lf 103914654638235)) (node (lf 828759099802173604) (lf 14698569883) (lf 3375485) (lf 828759099802173604)) (node (lf 12550824083) (lf 1007723) (lf 1884323) (lf 12550824083)))) (node (node (node (lf 11074084997) (lf 106115288703129) (lf 16040714415) (lf 105565196386356)) (node (lf 204823) (lf 1581121) (lf 1139548161054703804) (lf 204823)) (node (lf 6509830161) (lf 123709085573265) (lf 3408193) (lf 6509830161)) (node (lf 15906250925) (lf 6376087639) (lf 138548129792016) (lf 15906250925))) (node (node (lf 92919001325703) (lf 16845856923) (lf 2007267) (lf 16644571200)) (node (lf 1261021641035644936) (lf 811075) (lf 9408965512754617893054) (lf 1261021641035644936)) (node (lf 123708011454621) (lf 22817685524) (lf 3490133) (lf 123708011454621)) (node (lf 16040468655) (lf 1585320401457250336) (lf 138548666662936) (lf 16040468655))) (node (node (lf 6493974569610265067656) (lf 139101174472891) (lf 17114800375) (lf 123159664394326)) (node (lf 3959660571) (lf 1695949) (lf 3424537) (lf 3959660571)) (node (lf 99517413531813) (lf 9076770979996205891734) (lf 3244399) (lf 99517413531813)) (node (lf 106114751766673) (lf 811045) (lf 12080021539) (lf 106114751766673))) (node (node (lf 3556974613) (lf 4362592315) (lf 8389615675) (lf 16913358972)) (node (lf 8117414157133615939724) (lf 6376005711) (lf 3309867) (lf 8117414157133615939724)) (node (lf 828759099802157192) (lf 123709890977949) (lf 3506557) (lf 828759099802157192)) (node (lf 1387141674136125460) (lf 2056427) (lf 16912449571) (lf 1387141674136125460))))) (node (node (node (node (lf 1204357) (lf 9002857885867424759972) (lf 16980484269) (lf 12886278208)) (node (lf 99516339626131) (lf 69823350956079) (lf 17114816731) (lf 99516339626131)) (node (lf 10551960982613844475918) (lf 16040730831) (lf 3391797) (lf 10551960982613844475918)) (node (lf 1925293) (lf 139103053652125) (lf 3441023) (lf 1925293))) (node (node (lf 11208302727) (lf 106115288604825) (lf 15973843120) (lf 15436513332)) (node (lf 5838659603) (lf 106115691389089) (lf 1720444884832075870) (lf 5838659603)) (node (lf 53328528777233) (lf 1008921229322190992) (lf 3424585) (lf 53328528777233)) (node (lf 15906218125) (lf 140202833862875) (lf 11275534360) (lf 15906218125))) (node (node (lf 86321394720901) (lf 68723570860085) (lf 2023635) (lf 15033983072)) (node (lf 119307280507017) (lf 5839118407) (lf 3293443) (lf 119307280507017)) (node (lf 303139) (lf 1540282755446358086) (lf 3490135) (lf 303139)) (node (lf 1450033) (lf 123710025179345) (lf 98966515908636) (lf 1450033))) (node (node (lf 10403111059) (lf 106115557138589) (lf 16577781975) (lf 15436873824)) (node (lf 102265051635858) (lf 1925327) (lf 3440925) (lf 102265051635858)) (node (lf 1324083581831888902) (lf 136903762043033) (lf 3391859) (lf 1324083581831888902)) (node (lf 12953460881) (lf 1108016365720846534) (lf 1335363) (lf 12953460881)))) (node (node (node (lf 1335431) (lf 9002857885867424645268) (lf 1957999) (lf 15033761888)) (node (lf 99516339626117) (lf 1040447) (lf 1711436586065690684) (lf 99516339626117)) (node (lf 2214830097) (lf 16040714383) (lf 3359031) (lf 2214830097)) (node (lf 1053944579064430754) (lf 6510338139) (lf 85771570872336) (lf 1053944579064430754))) (node (node (lf 13356032135) (lf 864792845361676440) (lf 15839396016) (lf 139650057355316)) (node (lf 5838659591) (lf 869299194305118368) (lf 14093884496544365527102) (lf 5838659591)) (node (lf 53330676293657) (lf 6107619411) (lf 3293515) (lf 53330676293657)) (node (lf 7449485359) (lf 140202699612375) (lf 13087473688) (lf 7449485359))) (node (node (lf 1140973575) (lf 68723839311917) (lf 2056371) (lf 1925187)) (node (lf 7969714099905612644488) (lf 127008023044231) (lf 3449251) (lf 7969714099905612644488)) (node (lf 1351843) (lf 12617996332616565440534) (lf 3408225) (lf 1351843)) (node (lf 1369121227842879504) (lf 1013431976714764496) (lf 117658213859356) (lf 1369121227842879504))) (node (node (lf 1220629) (lf 139101174472861) (lf 136905708437688) (lf 139653010145376)) (node (lf 119859250946194) (lf 1495254455284244492) (lf 3522847) (lf 119859250946194)) (node (lf 101716705222823) (lf 14967087323) (lf 3449251) (lf 101716705222823)) (node (lf 417811) (lf 1108016365720617126) (lf 15033172003) (lf 417811)))) (node (node (node (lf 873787397950718084) (lf 170427658059798) (lf 16040911023) (lf 2031784)) (node (lf 1677910035) (lf 139650863194298) (lf 139105067180253) (lf 1677910035)) (node (lf 4362346521) (lf 6510223437) (lf 3522871) (lf 4362346521)) (node (lf 7315365933) (lf 6510338127) (lf 117657408552976) (lf 7315365933))) (node (node (lf 1677860873) (lf 12685107355) (lf 1666398938913718322) (lf 123158187999296)) (node (lf 117657878806662) (lf 1597507) (lf 1148555360443547838) (lf 117657878806662)) (node (lf 123705863938201) (lf 14698569875) (lf 3391829) (lf 123705863938201)) (node (lf 7449468943) (lf 1144036915530088654) (lf 10201423896) (lf 7449468943))) (node (node (lf 1187857) (lf 95509714816837451367415836) (lf 16980582645) (lf 16913031292)) (node (lf 7969822190145161560200) (lf 581641) (lf 3457297) (lf 7969822190145161560200)) (node (lf 1351717) (lf 9076798002144061571270) (lf 3539297) (lf 1351717)) (node (lf 12953460911) (lf 1013430876934635680) (lf 139648446742556) (lf 12953460911))) (node (node (lf 1946361877) (lf 139100905906333) (lf 136905573990584) (lf 17047535742)) (node (lf 121506840682651) (lf 15906611405) (lf 3195179) (lf 121506840682651)) (node (lf 792726454291169416) (lf 16846119067) (lf 3391869) (lf 792726454291169416)) (node (lf 837768498751226002) (lf 1941739) (lf 1925283) (lf 837768498751226002)))) (node (node (node (lf 11074117765) (lf 136902151184565) (lf 140203773452495) (lf 12080144436)) (node (lf 5838675991) (lf 1441187619047702576) (lf 1139548161054572732) (lf 5838675991)) (node (lf 6510092321) (lf 14027448465) (lf 3440961) (lf 6510092321)) (node (lf 12684992677) (lf 8523604059) (lf 139647641436176) (lf 12684992677))) (node (node (lf 92919001325701) (lf 9224227824150620029082) (lf 2007251) (lf 138551351017536)) (node (lf 1261025489527685128) (lf 1630403) (lf 3195139) (lf 1261025489527685128)) (node (lf 106113677861009) (lf 22817685524) (lf 3539285) (lf 106113677861009)) (node (lf 12819226791) (lf 193520556818464) (lf 139648178307096) (lf 12819226791))) (node (node (lf 7674638256168252850312) (lf 103916399665309) (lf 16712130791) (lf 15436791894)) (node (lf 10404369013426366930962) (lf 1679555) (lf 3473689) (lf 10404369013426366930962)) (node (lf 99517145063557) (lf 9076798002144061472918) (lf 3285391) (lf 99517145063557)) (node (lf 12953460909) (lf 892965) (lf 12080930868) (lf 12953460909))) (node (node (lf 1946329093) (lf 4362592315) (lf 8523833435) (lf 17047576702)) (node (lf 8117414155484147122316) (lf 7449731143) (lf 3326251) (lf 8117414155484147122316)) (node (lf 483375) (lf 139103053766813) (lf 3539325) (lf 483375)) (node (lf 1387137825643986964) (lf 1941613) (lf 16912769148) (lf 1387137825643986964))))) (node (node (node (node (lf 1335429) (lf 9002857885867424759956) (lf 15906480301) (lf 1376323)) (node (lf 86321931657349) (lf 8523358271) (lf 17114816699) (lf 86321931657349)) (node (lf 10551960982613441822734) (lf 14966972615) (lf 3424565) (lf 10551960982613441822734)) (node (lf 1532079) (lf 1008927827197264028) (lf 3506559) (lf 1532079))) (node (node (lf 13355786375) (lf 136902151184553) (lf 130857723101360) (lf 15772057652)) (node (lf 5838659603) (lf 106115557171361) (lf 1720444884832075838) (lf 5838659603)) (node (lf 53330676293661) (lf 1728595) (lf 3457353) (lf 53330676293661)) (node (lf 1433647) (lf 123710025162959) (lf 98966247473176) (lf 1433647))) (node (node (lf 95118293082253) (lf 35738221977645) (lf 2023603) (lf 1884227)) (node (lf 119307817394325) (lf 5839052807) (lf 3326211) (lf 119307817394325)) (node (lf 319523) (lf 1540282755446358038) (lf 3539287) (lf 319523)) (node (lf 35737416622097) (lf 123710025179297) (lf 105563585773596) (lf 35737416622097))) (node (node (lf 12013756563) (lf 139101174472885) (lf 136905775325369) (lf 15772418144)) (node (lf 119857237680274) (lf 1794243) (lf 3522845) (lf 119857237680274)) (node (lf 127005338443943) (lf 136904298930329) (lf 3424627) (lf 127005338443943)) (node (lf 1466419) (lf 1108016365720846502) (lf 1597603) (lf 1466419)))) (node (node (node (lf 1597575) (lf 1396149972701069334) (lf 1648378493627121710) (lf 1884328)) (node (lf 702645114753925252) (lf 140200686117051) (lf 208915598884924) (lf 702645114753925252)) (node (lf 4362346525) (lf 8781650092566125265038) (lf 3408183) (lf 4362346525)) (node (lf 1417261) (lf 69825498701911) (lf 11275468816) (lf 1417261))) (node (node (lf 1122313) (lf 4228358203) (lf 1007699) (lf 12885450816)) (node (lf 118207768879251) (lf 869299194305052832) (lf 140204578824415) (lf 118207768879251)) (node (lf 53330676293649) (lf 5839151123) (lf 3342667) (lf 53330676293649)) (node (lf 4228243495) (lf 140202699579599) (lf 117657945423896) (lf 4228243495))) (node (node (lf 3154255887) (lf 68723839311901) (lf 1859763) (lf 2031683)) (node (lf 7969822190145161576596) (lf 963883583311200390) (lf 3514795) (lf 7969822190145161576596)) (node (lf 1368227) (lf 119311441748167) (lf 3440993) (lf 1368227)) (node (lf 106114751783081) (lf 1013431976714764448) (lf 123155772080156) (lf 106114751783081))) (node (node (lf 29138736029715) (lf 103915996946589) (lf 1121531563521802424) (lf 1925350)) (node (lf 1286173) (lf 14832771277) (lf 3211559) (lf 1286173)) (node (lf 101716168319113) (lf 14832853147) (lf 3187075) (lf 101716168319113)) (node (lf 12550840499) (lf 893035) (lf 15033720928) (lf 12550840499)))) (node (node (node (lf 1409359877) (lf 170428463366166) (lf 17114718415) (lf 16912810108)) (node (lf 1677910035) (lf 139650863194286) (lf 139104127525053) (lf 1677910035)) (node (lf 6509830169) (lf 6510223377) (lf 3277117) (lf 6509830169)) (node (lf 11879686309) (lf 8523620447) (lf 123154966773776) (lf 11879686309))) (node (node (lf 84122371432583) (lf 12819325083) (lf 2023669) (lf 15436611648)) (node (lf 1253401) (lf 581699) (lf 1148555359906676926) (lf 1253401)) (node (lf 106113677893777) (lf 2785362) (lf 3424597) (lf 106113677893777)) (node (lf 11879702695) (lf 1843297) (lf 15771828248) (lf 11879702695))) (node (node (lf 82209907429036952849072136) (lf 106115557187765) (lf 16712114357) (lf 17046683715)) (node (lf 1269787) (lf 180325276237832) (lf 3375385) (lf 1269787)) (node (lf 3557138469) (lf 8191327264458147414166) (lf 3457381) (lf 3557138469)) (node (lf 106114751766697) (lf 1053968771877191842) (lf 1376291) (lf 106114751766697))) (node (node (lf 29138736029701) (lf 9298010295745849426076) (lf 2056315) (lf 2031723)) (node (lf 121508719730843) (lf 15906480269) (lf 3244331) (lf 121508719730843)) (node (lf 828755251310133384) (lf 9224371956933029675162) (lf 3416479) (lf 828755251310133384)) (node (lf 1482805) (lf 1958123) (lf 2031651) (lf 1482805)))) (node (node (node (lf 11074183301) (lf 101716973658265) (lf 140203773452463) (lf 13087703092)) (node (lf 1677910023) (lf 1441187619047702560) (lf 1139548160517701820) (lf 1677910023)) (node (lf 18143888220177) (lf 15101206733) (lf 3506497) (lf 18143888220177)) (node (lf 11611185293) (lf 8523604055) (lf 85772107743256) (lf 11611185293))) (node (node (lf 92919001391241) (lf 1548349) (lf 2007219) (lf 139650862661696)) (node (lf 1261025489527668744) (lf 1728707) (lf 3219847) (lf 1261025489527668744)) (node (lf 123708011454617) (lf 2785300) (lf 3359063) (lf 123708011454617)) (node (lf 12819226767) (lf 1585320401457250336) (lf 10469269532) (lf 12819226767))) (node (node (lf 7674638256168252833928) (lf 139100906021045) (lf 16712130775) (lf 16644751446)) (node (lf 102814874558611) (lf 1794253) (lf 3490073) (lf 102814874558611)) (node (lf 774711505958748292) (lf 9076798001593970114710) (lf 3342703) (lf 774711505958748292)) (node (lf 106114751733905) (lf 195720318304292) (lf 12885426211) (lf 106114751733905))) (node (node (lf 3557007381) (lf 532543) (lf 17114833147) (lf 16913465468)) (node (lf 6375858209) (lf 7449862223) (lf 3178801) (lf 6375858209)) (node (lf 10994736881380318609442) (lf 139103322218701) (lf 3359103) (lf 10994736881380318609442)) (node (lf 11363464594523139899412) (lf 8389501005) (lf 17046683683) (lf 11363464594523139899412))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1a16087827f053d 0x153e26d856d0a9d 0x80e101843f0419 0x12a2046c08d02ba) (w 0x1a26146868788f2 0xcda345c329068d 0x632346c48b085e 0x12a2347c28f0522)) (q (w 0x14fc1a54691885e 0x1a4e05e84d709a6 0x127e2508439093d 0x7ea250c3910695) (w 0xd5234ac1e900f6 0x14fa34bc463075e 0x160428646998b02 0x84c34ec4d70d37))) (q (q (w 0x1ec34fc1e90172 0x1a8e1cb86888d43 0x1534352c5770ae9 0x1aa605180b88d4f) (w 0x1aae222844b0961 0x135a356c23501d9 0x1ac61a386af8d32 0x1ace25484310425)) (q (w 0x133426785850a26 0xd1a35ac5430a8a 0x7a410946b78866 0x11fc24c46b98156) (w 0x1af619483388d77 0x15fa35fc46306b1 0x12a42b986c18b02 0x1b0e23c839f091e)))) (q (q (q (w 0x5be105816f040d 0xd1a362c0ab0691 0xca4055839f0d6a 0xd5c222835c8d8f) (w 0xd7603981fa86af 0x1812250c09d0941 0x1aea364c63b0456 0x88423846bb88aa)) (q (w 0x115c22c867e8d97 0x1b3e23f849c8d9b 0x1b4629f85810a65 0x1396283856d09c9) (w 0x1b22369c5770a35 0x10dc23946d58452 0x1b5e36a847588ea 0x185236cc5710a51))) (q (q (w 0x1b2636486d5044a 0x15fc36ac5810a95 0x1b76368833a8db7 0x158e26985630869) (w 0x87e10f82230c29 0x11d236fc56d0a0d 0x1a6c28146e18442 0x1b962bb85348dc7)) (q (w 0x1b5429f46e78a9a 0xd12374c3bb0dab 0x154c2a846eb8daa 0x1412377c51f0ddb) (w 0x89c2dc46f18da6 0x1bce36485a50b52 0x14da37ac45508dd 0x10bc25246f78ada))))) (q (q (q (q (w 0xcfc37383ba8df3 0x180c11586288df7 0x11fc24d421f843e 0x1bfe14084a88dfb) (w 0x14622c0c5810a31 0x111c10347018d36 0x1c160eb818c8e07 0x7f2383c1e10565)) (q (w 0x117c331470983d2 0x1154315470b88b6 0x784212470d88ae 0x13ec2a4852c8e1f) (w 0x11ba27dc17f05b2 0x1154314452d88be 0x7c4103471188b2 0x1c560f082aa8e27))) (q (q (w 0x1c5e22c82670939 0x13f60bf84c909f9 0xd1238cc43d06b5 0x116424e471b8d22) (w 0x120c0c6471d84e6 0x1c860cb818c8e3f 0x52391c5770a09 0x127a328c5f90ca2)) (q (w 0x1c9e1c287258806 0x1ca629d85530a11 0x1cae0f4833b03fa 0x15fa373c6e70781) (w 0x10cc19e45818b02 0x1b9e373833e8e5b 0x11b2397c5530a75 0x884236473188b6)))) (q (q (q (w 0x1cd60f0817a8e67 0x12a239bc19b0319 0x12041bb447d88fa 0x1cee1bf83cc8e73) (w 0x11ba39ec37d05d1 0x5a40bc473f88b6 0x1d0e1c1871c8e83 0xcd619a80e106ed)) (q (w 0xaca3a2c1a10849 0xa7a3a3c13304da 0x1b7c2bc47498e02 0x84434d85728dbf) (w 0x1d2e23c8281091e 0xa7a3a6c2810421 0x1d24108474f8a32 0x1b4c2ba47498502))) (q (q (w 0x21c06a46d3853e 0xd3426885468ea3 0x10cc0fd47538a2a 0xb6436c85588eab) (w 0x151438d46d9881e 0x144c26684cf0b0a 0xa041c782110a22 0x16142b685428e37)) (q (w 0x10cc37f83450a87 0x1c6e1c7871b0862 0xa823abc45d08d5 0x5b42154759850e) (w 0x12c23aec16b0eb7 0x15b4288475f88fe 0x12a410887618b0a 0x1d960db842a8ec7)))))) (q (q (q (q (q (w 0x427b856b0981 0x97c138818c8ad7 0x1d9e143868684bf 0x7e2353c6a7091d) (w 0xe3c1a2476983d2 0x1db60f482108ed7 0x98613082750319 0x12a213ac3850e79)) (q (w 0xe5c1df873d8db6 0x1324263476f850e 0x134c2bf86a2898f 0x122c3b8c5730993) (w 0x1dd60a7816a8ee7 0x13342c2840f094d 0x1d8c10883930a22 0x161c37683b88a23))) (q (q (w 0x15123bbc6a3072e 0x1dee28987798aa6 0x214389477d868a 0x1c4e140876c810b) (w 0x6323bfc07f0671 0x120424182e90812 0x9d4130849f093a 0x7a414682108813)) (q (w 0x1514267851302c6 0xca4161838f068a 0x87438d85a88f03 0x1e042d3845708da) (w 0x1c6e0b1845d0586 0x10aa3c0c3fd0849 0x1e043b947838622 0x1d8a3c2c4790ee7)))) (q (q (q (w 0x120422981e7072e 0x12fc2ac85108f0f 0xe2c1c982d90a52 0xa042d585b50ec6) (w 0xe2c1c986d8897f 0x134c2bf84a9094e 0x12fc21983370a66 0x16dc3c382e905d6)) (q (w 0xbae14085ab0b6a 0x134c25fc533066d 0x10c410885118a1a 0xaf414082eb085e) (w 0x69c0db87850b76 0x87411085a902d6 0xb40b1814f0b4e 0xd3c16483e107c6))) (q (q (w 0x11b438d85af08d6 0x10242cf42eb88ba 0x16dc12582490b76 0x10243a585ba8a53) (w 0x14a43a481270b3e 0x53c14d822d02ce 0x7a40fb85b702c6 0x156623c848e8a53)) (q (w 0x11e41cb828d0ec5 0xaf429486f28e93 0x11b438d85af0592 0xbae2de82eb08ba) (w 0x10cc12581630e95 0x15e42668537066e 0x14a623c824b091e 0x16ea387c3fd0e1d))))) (q (q (q (q (w 0x16f417584550ee2 0x6dc0f0816a8e37 0x53c24583fd084a 0x11e41f1802d0e36) (w 0x115c2d385290b52 0x16f417584550b76 0x92c08e874e85d7 0x84428686f309a6)) (q (w 0x169c1a8827908ea 0x10e422b84b10966 0x15cc247452982c6 0x169c269824b0e37) (w 0x844110850d0de6 0x12e413c81bd02d6 0x14a4235846d06a2 0x10bc21983290b5e))) (q (q (w 0x1d3e0168163029e 0x15e42668537066d 0x12c423b848f0ec7 0x169c125836906a2) (w 0x1d3c1db82210de6 0x11b423583e305d6 0xd44167478588ba 0x5ac0de84b9060e)) (q (w 0x1e14016814f057a 0x117423583e305d6 0x133c289876c8f0b 0x1e1e13c83450a8a) (w 0x7a43c385290b5d 0x169c3a781630586 0x12c4259838908ae 0xbac22e87850872)))) (q (q (q (w 0x1bbc14f452987c6 0x8842d346ef877a 0x16bc0b583290f0e 0x12cc1a88389037a) (w 0x11fc235846d0962 0x58c0a782c308aa 0x14a42dd474f805a 0xf8c22e82eb0e9e)) (q (w 0x14a637583bc85d7 0x14d41078433066d 0x153426984cb0a1a 0x45c04d83bd0a96) (w 0x83e13c838902c6 0x14342698533067d 0x1d3e15e82ce8dd7 0x121423583510761))) (q (q (w 0xc1c10784b30872 0xbac1f183b708ba 0x1e16369848e841f 0x7ec378c6f1053d) (w 0xc0420382e88f0f 0x101e15e842b084a 0x11b40b5818d02da 0x10e42428487037a)) (q (w 0x83c25884b907f6 0xf8c016814f08ba 0x1a9e35383bc841f 0x1e26215819b0845) (w 0x12c23c5c6d50779 0x11d421c878d86a2 0x10e4235478f88da 0x12e425983510f23))))))) (q (q (q (q (q (q (w 0x1e563bd834a8f27 0x1e5e21187890815 0x12c43ccc307059d 0x6dc0b6816a8f37) (w 0x1e663cc84b88f3b 0x1d723cfc4870319 0xc043aec765029e 0x1dec10a4765859e)) (q (w 0xb3c180842a8ef7 0x138626884e08f43 0x1d260b181e90e91 0xb5a3d1c12d0eb1) (w 0x78c1888591006a 0x1dc424583fd0846 0xf02211c4790586 0x108c3b947718f06))) (q (q (w 0x149423c845707c6 0x186c0e287a28847 0x15e4245870f0f02 0x1712292c4790a3a) (w 0x1334211470f80ea 0xf8c22b862d0a4a 0x153418883c08847 0x122c2ba84cb0856)) (q (w 0x186c3c08479025a 0x884113816d0c5a 0xf8c22e842308da 0x149622b87328847) (w 0xce237bc6f70af1 0x15e429d848f085e 0x141c28484cd099e 0x18fc12586950a0f)))) (q (q (q (w 0x130c26080008a77 0xacc02c817a8983 0x102c19281a30342 0x10ac212830105e2) (w 0x78433e8489076e 0x108c3a483e3044e 0x108c03d87490a76 0x133429b833880b3)) (q (w 0x123c0fd85790866 0x6dc15544238a0e 0x6dc15744c3837a 0xbc420544cd837a) (w 0x6dc29bc4250856 0x53c309816b0302 0xe5c1de453b8912 0xf8c016853a8af3))) (q (q (w 0x166175820f00b2 0x83e03d824b0845 0x15e229dc1c50541 0x134428a45798a9a) (w 0x10cc286874c8c27 0x632399c33709a6 0x1ec384474982ce 0x142e268850a8e13)) (q (w 0x7ea2b5c56b02fd 0x1dce21885078a0e 0x83e107824b00f6 0x14ca27bc4f702fd) (w 0x42405f44c98992 0x14ae29582d88f47 0x6323d2c2570319 0x123a12ec26f04ba))))) (q (q (q (q (w 0x14d42ba8337085e 0x1ec373426f8996 0x1e3423545758c56 0x15d23c6c45508fe) (w 0x1e3431e812d0f06 0x5ac292822702da 0x53c3c78793037a 0x149430c4575805a)) (q (w 0x1b9c03d87838c5a 0x102413684cc8f1b 0x4b4091863f0baa 0x1e9e33e814f0212) (w 0x1e9c3c683110eb9 0x15d4341845508da 0xa4a2bac02d057a 0xbc05f478d8306))) (q (q (w 0xf8c22e85748f4f 0x15dc26c45758592 0x67410347a98a0a 0x1eae03d81fc833b) (w 0x1eb604d828d0d41 0x18e420485c70246 0x1ebe22a814f057a 0x152c15081c50ee1)) (q (w 0x1d3428684d30a32 0x1ebc096828103d2 0x1642ba816702c6 0x1dc61f182eb0592) (w 0xc443d7c0750dcd 0x11b4204875d0b8a 0x1dc4313861b025a 0xb40a7845d057a)))) (q (q (q (w 0x115417582c907c6 0x89c236440982ce 0x1494204462788aa 0x149a204c45d0c4e) (w 0x1ec38745278ac2 0x7d603381f48e1f 0x1d343b8c4310dfd 0x152c269850d0afe)) (q (w 0x1eb22bfc12d077e 0x14d419f47b1822e 0xd42c744cb8996 0x2fc2a783c08a6b) (w 0x1ed604d82168f67 0x14541e084d10aa9 0x11aa0f3c1e70e9a 0x1174236434f869e))) (q (q (w 0x180a28ac45509a3 0x125c26681090f5a 0x61c10e81f506ee 0x1204016814f02d6) (w 0x79e0f3860483eb 0x133609681230b8d 0x80424e827503ce 0x120422981f5045a)) (q (w 0x1094188840305d2 0x117415e83510eba 0x115416483e302c6 0x53c0b581b70312) (w 0x15d42048515005a 0x11ac1f082eb00b2 0x11541a7845508ba 0x1b9426c41e788ba)))))) (q (q (q (q (q (w 0x80628687b483eb 0x10ac18883970afd 0x4b428c82a1038a 0x134c10042758502) (w 0xf8c0b1828104ea 0x1ec438642018aea 0x8743d8862a84eb 0x15d422e827508da)) (q (w 0x1640f382010c7a 0x9fc31e41e785d6 0x144c10b84d1043a 0x28c1a48545099e) (w 0xbac19481630586 0xd22100c1e70cc2 0xca405186a90d5e 0x1ec161812d04eb))) (q (q (w 0x79c33082010c56 0x89c30b420185d6 0x1282100c2010c7a 0x804268434f8586) (w 0xf863bd83488403 0x1aa2204c0a303d2 0x14fc26984d7022e 0x804386834f00f6)) (q (w 0x8060f382eb0cc2 0x2e2175c3fb0f3d 0xce21a7c33903ea 0x5243d544a183ea) (w 0x16410044cf828a 0x8062b684da80b3 0x9fc10b44d38a3a 0xe3c3c5876a89b7)))) (q (q (q (w 0x14fe23f84b28a1b 0x11aa2a2c14f0f39 0x117402c845506d2 0x85a02cc3b703ce) (w 0x134c05e41e784f2 0x11e4140878489a7 0x15fe03b80be8aeb 0x11ac23683650ec9)) (q (w 0xf8c01682bd08ba 0x1d3638686a980b2 0xf82363c28d0d8d 0x7a416181630156) (w 0x1984194874d0cc2 0x11d21f0c6a908aa 0x60429b474d8456 0x8ac2a2875d82d6))) (q (q (w 0x53c1f0836508ea 0x19ec02c83e3005a 0x141a1f0c6a908aa 0x1db2283c25300fe) (w 0x1b419c467b84fe 0x94c08886a68d53 0x1dee18a83b88ecb 0x154c18b85510781)) (q (w 0x88c22b84708aa3 0x1e2e13187a48f0b 0xb9416d83010f2d 0x8ac2398365059e) (w 0xaf422e814f02d6 0x122402c83e3005a 0x1e4c3cc405987c2 0x14da239c2bd059f))))) (q (q (q (q (w 0x6040c481b70912 0x1661f083e300b2 0x8ac2a284550eb9 0x19f41b3847508d6) (w 0x1e6a0c4c14f0cda 0xf86236878f0872 0x8ac0b5467d857a 0x62423981bd0cfa)) (q (w 0xb3a0c4c02d029e 0xaf40a7816b037a 0xca420442cf805a 0x121420382ea8813) (w 0x11ce0a783fb87f6 0x85a33ec6e303f5 0x1e6a380c2a10e02 0x1514167816708e6))) (q (q (w 0xb415e83e308ba 0x85c34e80b888e7 0x18d404d811500f6 0x12c234ec3a90c46) (w 0x53c0b1869d07f6 0x12c21fdc79304f2 0x16c41d483610f22 0x59c113847307f6)) (q (w 0x11742a282cf0a4a 0xf8402c83e3005a 0xf8c01682bd08ba 0x15dc287867a859f) (w 0x18fc12586950a0a 0x11543418619044e 0xf8622e847508d6 0xf841b084090cc5)))) (q (q (q (w 0xd843d043e18586 0x115c0b5846b036e 0x53c1f0862d0a4a 0xb42de866d057a) (w 0x1640c482cf02c6 0x9d20b5c45d07c6 0x124a0c4c0750242 0xe7c37f42cf8ec6)) (q (w 0xf8e129842287c3 0xfee35e86f7091d 0xbc621582f10849 0x1e2a204c2c906d1) (w 0x11ce15882ad03a6 0xab415981db0d1d 0x14161b0852c83b7 0x126c22681970409))) (q (q (w 0x754158467b8336 0x1bde22b85048d3b 0x80a37fc3a706a9 0x1a2a3aec2b3032e) (w 0x9a40c6478f8dba 0x774159425984b2 0x7bc0af820484d3 0x4ec15947918306)) (q (w 0x35400d82088f27 0xe7c34447998116 0x9a613182688f37 0x1e7618c83a707a5) (w 0x1e7e18f838107a9 0x1e861d1837b079d 0x364026804f0ad5 0x434081810501b6)))))))) (q (q (q (q (q (q (q (w 0x13e3688336809b 0x33a06cc5610aad 0x11d206dc0d30032 0x6dc158410586ce) (w 0x15ae22682068aaf 0x1b460b182c307d5 0x1c822a1c5430d15 0x150c3cd47218372)) (q (w 0x1c822a1c0ab073e 0xacc103820d03de 0x1e6e2c184a6841b 0x1a723d2c4490965) (w 0x1044258469d8d1e 0x6ee0dd84b28f57 0xd5a263c4c70001 0x70421447b58746))) (q (q (w 0xab23dbc1d50562 0x1b0a3dcc23f04f2 0x13c1a346c3850e 0x8223ddc329009f) (w 0xea435f419d833a 0x1400180b48d7f 0x161c3bc834c816b 0x1b0e12786c28f7b)) (q (w 0x17a290c5230a41 0xbac25947bf8646 0x94014805a8f83 0x2c001808e804b) (w 0x9ac12d818c8053 0x1e3e194878e8f87 0xf82276c52309d9 0x106417543e188f2)))) (q (q (q (w 0x126a3e2c4b9096a 0x81c106844d07ea 0x12e2106c267055a 0x57a25bc4b70882) (w 0x67e0a6801d033e 0xf5a168c2bd05a1 0xfd420542c18582 0x57e0a6815e87af)) (q (w 0x1c820b0c14d02c1 0x51c0b2440b829a 0x103e1f8840e82cb 0x19ea25cc0ab09b5) (w 0x614203467b84e2 0xf8e03f83e2830b 0x20c5c18b0f21 0x12f40004407898a))) (q (q (w 0x12f6279817e8003 0x5fa262c4f502fd 0x14bc16c417f89f2 0xbb629882ec85b3) (w 0x10d2279c5650869 0x15a421a44f58ace 0xbb62bb82ec886b 0x1352279c57709e5)) (q (w 0x15b427a44d58ac2 0x137e2a984de89eb 0x139a275c55309d5 0x15bc25e44e78a46) (w 0x62b88000897b 0x5fa262c5710989 0x1524203417f8aba 0xb861708014880f))))) (q (q (q (q (w 0x5215fc2bf0029 0xaf400a42b5856a 0xb7616e8014857b 0x52173c2e70029) (w 0x18c400a44f98c12 0x14be32a80148a47 0x52298c6590029 0x16b400a45498c92)) (q (w 0x157632280148aa7 0x522b0c61f0029 0x4c17440158b96 0x15962f382e88027) (w 0xba2004c00905d1 0x17d42b2400f801e 0xb060a982c085d3 0x13e215ac5e50569))) (q (q (w 0x178429144f98bb2 0x14be2fe852e8a47 0x1522298c6010a61 0x168c2a945498be6) (w 0x15762f7855c8aa7 0x522b0c5dd0ac1 0x116433d40158b82 0x159e08e876e8acb)) (q (w 0x6742b4c01b02bd 0x4c328456d8412 0x15be33c8009001e 0x15c613f80ab0425) (w 0x16242bbc6130425 0x5dc0cb81608b5b 0x65e14686b882ef 0x1d7c25a81c10525)))) (q (q (q (w 0xb1c260429388fe 0x17061a3834b065e 0x172e125824f0b89 0x1ae22ecc3190799) (w 0x179e13f81e90cfa 0x84a2fac6b50d15 0xa4415846098136 0x6e40df805a8c3f)) (q (w 0x18c600f820480b7 0x6340c5c18b03de 0xacc15685650372 0x1d419f420d841a) (w 0x7d60fa833e8acb 0x192603a8645817e 0x1c8c372872d03f5 0x12740cd871e8cab))) (q (q (w 0x1dcc211419b893e 0x19ee23f84b48cb3 0x83613384590419 0x81a33ec1a102bd) (w 0x13020c5c1ef0316 0xe2c23e471f812e 0x1c86225835a88fb 0xef2396c38d0779)) (q (w 0x11f61c5847d0db6 0x25c0f6c1ed0425 0xe2e1c583bc812f 0x2e23b7c4630cf5) (w 0xeb42b74095812a 0x14fc3b7830b0ee7 0x10cc109479188c6 0x135c372869b0672)))))) (q (q (q (q (q (w 0x1f1e04d80b909b2 0x145a3e4c4830939 0x148a0bfc25502fe 0x956004800f0026) (w 0x1c7a28bc4310421 0x13b4081471f813e 0x184c36086b28f97 0x123a359c5550a96)) (q (w 0x6b4253447b88f6 0xae419b47cd8356 0x6a428b87cc8f9f 0x12f427f45178356) (w 0x1f4e13c876e8fa3 0x6a60d581a9042d 0x64620081910925 0xef20d5c24308f5))) (q (q (w 0x13042804401822e 0x1406208842a88f7 0x1f56105844d0939 0x1f5e1f983f10949) (w 0xa7a3eac4590fa9 0x57a13ec24304fa 0x104425d47d9880a 0xa0e14182a08fb7)) (q (w 0x2e23eec27f0541 0x10441f647df89be 0x26c05c47e188c6 0x3f400280ec8fc7) (w 0xd5a07ec19f02be 0x18e412a419f8126 0x9c420286fc84ab 0x157c207427188b2)))) (q (q (q (w 0x18e622484ba8abf 0x84a195c32b066d 0x1dc634d86c10ee2 0x1f023f2c68f0f89) (w 0x1f060ee81d50d1e 0x1a8a3f3c3110775 0x1b4c2ac47e98ec2 0x1fae37283368da7)) (q (w 0x2ca3f6c41507d9 0x1a9a3f7c3550056 0xf9a353c39708f2 0x1fc620884b10892) (w 0x164258844907c9 0x1c9a3f8c7f10822 0x7540c647f384e6 0x53410241dd83ba))) (q (q (w 0x9c434747f582a2 0x1fde09b82b284e3 0x84a3fcc2650405 0x1dc23fdc5190d36) (w 0xfe416047718502 0x18c631882068ffb 0xafa3ffc6ed0779 0x1b6c25248018666)) (q (w 0x11e425246db877a 0x201610e846e9007 0x12ca403c4170f2d 0x139c07848098832) (w 0x203622d846a9017 0x126c31887d90409 0xa0a3ecc441088e 0x9fc1094283838e))))) (q (q (q (q (w 0xefa219c4330136 0x1a32407c313072a 0xffe35286e507fe 0xa8a3e8c7d10399) (w 0xeb41aa41c98392 0x136e04d84da9023 0x128c1f2816b07cd 0x92c246416b88b6)) (q (w 0xc1c1a9874e891b 0x19407644a38056 0x117c1b2846e9027 0x4ac18b83be902b) (w 0x20662798582902f 0xa5614a8187052d 0xa5e34782630eb9 0x10a33ec67d0935))) (q (q (w 0x33c06980910016 0x10443e040db81b6 0x24021475d88c2 0x1f06191831f001e) (w 0x1b561de86d5068d 0x1f0c15584210df9 0x1d92210c53f0832 0x127a3b2c39708f2)) (q (w 0xc1c168481b880a 0xab240ec35b06b2 0x35240fc2690d1e 0x1e3a410c0cf0046) (w 0x1641f348238156 0xe441df482587ca 0x1cf41de43bf823a 0x20a61b48474904f)))) (q (q (q (w 0x3c2415c45b0cf5 0x644151482d81ae 0xa8e05183488323 0x102a417c2190e0d) (w 0x20c615982ad046e 0x181a419c6e50f9d 0x20de32788358456 0x142241cc1e903f5)) (q (w 0x2cc1ac47df8fbe 0x20dc22f837306e2 0x92c24e8652906f 0x14f42858695047e) (w 0x11a42d5807b0676 0x20da234c2b906ca 0xdd4234835900ca 0x117c1b7837106e6))) (q (q (w 0x20de113860688d3 0x181a234c4690c5e 0x11a430e883b8442 0x1926091864888d3) (w 0x48c41ec1f50171 0x2dc059483f80ea 0x117c1b8835900ca 0x1b4c32b484186e6)) (q (w 0x210e13f824f096a 0x210a422c13f079d 0x3bc0728237021e 0xf3a1bac37106ea) (w 0x18bc1ba85c9026a 0xdc437a8653108a 0xa34081437586de 0x1a8c1cb858909da))))))) (q (q (q (q (q (q (w 0x172401e87509087 0x42415a81110166 0x194059484780ca 0x5e40ef85929093) (w 0x13a2425c02f006a 0x45c08180bd0402 0x212c04d828d072e 0x21241af82d100b2)) (q (w 0xd841b286430b56 0xdc41b982e301ae 0x13a6303846908be 0x211432188471085) (w 0x1bd404985ab0ca6 0x35c27483591082 0x117c1b7837106e6 0x194a1b7c60708d2))) (q (q (w 0x24c42388430dea 0xdcc06b836506b2 0x181c234845f06e2 0x5e4290853a89d3) (w 0x192419f802f0a7a 0x23229dc12d00ea 0x210c30e865304e6 0x38415a809b0f5a)) (q (w 0xb4402c853b0b92 0x16ac096884906be 0xdcc17180d709d2 0x181c234845f06e2) (w 0x1661b7862f0502 0x16432183611081 0x3841ba85aa81c3 0x190c1b0835900ca)))) (q (q (q (w 0x117c1b8837300b2 0xd9423a405988d2 0x16aa1b7c46901c3 0x2e21bac36f1082) (w 0x1fc4168446989c2 0x117c1b882e309d3 0xd8432180590cae 0x21241af405986ea)) (q (w 0xdcc22f836f00b2 0x20cc2a0405986e2 0x15c21b9c2a306df 0x1ec19d437583d2) (w 0xe7c35a834c8a77 0xe3c14086b49067 0xae415b86c49083 0xadc1b786c49087))) (q (q (w 0x211e32086c58572 0xe7c3de405980b2 0xae415b80ab07c2 0xae415b82a28f7b) (w 0x21361b388449097 0x1fc3bf872903f5 0x213e20c84b68e53 0x1b52428c08b0569)) (q (w 0x214e05583910222 0x190202cc0590c9d 0xc8c1e848558546 0x1f6e23087da90af) (w 0x151a3d5c4610f55 0x158c38d47cb8f96 0xaec15c81e90496 0x216609a80e68e37))))) (q (q (q (q (w 0x2ac15c82b71065 0xadc3e5834c9067 0x1941ac47cb8572 0xad242cc85900d2) (w 0xc6442dc0130012 0x217e32682ef10bb 0x2172430c07f03f5 0x18c428485d863e)) (q (w 0x20c6418820290a3 0x20c411a826501d1 0x1d441e48318c9a 0x15de2bb854690c7) (w 0xae419b86e50af1 0x2196317811d0af3 0x190429e86130ae1 0x7a42358365066e))) (q (q (w 0x219e22d84550572 0x187413982230c61 0x18c2433c45510ce 0x1154139883b9076) (w 0x21ae04d883c90d3 0x21a430e886d80f6 0x195c43385ab025a 0x2196073862f10ca)) (q (w 0xaec15c84770ac5 0x142c34a823f093a 0x1ec19d853d0a66 0x219e0f484550572) (w 0x21a624e848301d9 0x16432788650569 0x11541c1886890cb 0x48443146ad8d5a)))) (q (q (q (w 0x217c1e948638146 0x190c35680e690bf 0x1ab6327805910ca 0x164356823901d9) (w 0xab411b80ec8d5b 0x1154434826d01ea 0x1ab402c883704da 0xc6c1e948658c9e)) (q (w 0x181c113871490d3 0x21940758235046e 0x3ae32780590d5a 0x1ab61ac830706b5) (w 0x1d404d810b1079 0x8a409f82ac907b 0x17241c3883d0b56 0x20f617a823701be))) (q (q (w 0x8a41b3813f019d 0xacc0dc873690cb 0x1cde32685e5055a 0x20dc39b80f501d1) (w 0x115424e849b107a 0x26c35983bc8e6f 0x21be096827f107b 0xe9c1d786430cae)) (q (w 0x102416048718712 0x21c41ac835f06c2 0xb0605b845f0c9a 0x114a438c4550939) (w 0x18bc22a845f0582 0x4c033806500d2 0xd9435642c18c9a 0x193400982c10b56)))))) (q (q (q (q (q (w 0xb0622f806500d2 0xdfc17a86fd0765 0x11541b2835910e2 0xb6c22f806500d2) (w 0x4b42bc86568d5b 0xdfc17a86430dfa 0xb0435685ab10e2 0x195a160c62f08aa)) (q (w 0x172437e81270a1a 0xdfc1c282f50c86 0x21c422a82b9056e 0x21c611182068d5b) (w 0x114c258841d0ff9 0x14341c4865708b6 0x115415c82b70a52 0x114e0338069023a))) (q (q (w 0x3c213ac07504e9 0x1fc078c1fb09ca 0x21c430e81e90492 0x172408782750b56) (w 0xadc22986430706 0x1154031806701ae 0x1ab40098455093a 0x1cdc31782c10c82)) (q (w 0x140c0fd42758c9a 0x7a4124807f0ac6 0x16aa160c2bb0572 0xb0430e88710312) (w 0xf52160c455056e 0x164c2d5832306ce 0x1f2c0848119022a 0x17241c180ab073e)))) (q (q (q (w 0x18c03380d70582 0x1c9c07442c18502 0xd841ac83a70026 0x1a432682c10c82) (w 0xc1c1d942c180ca 0x16ac1b2835906b6 0x162427681030136 0xe5c41984a90c82)) (q (w 0x190c08e86430cae 0x1a406b82810582 0x81a160c65700ca 0x7a43044307843a) (w 0x12a6114881488a7 0x16ac22984f30a1d 0x115415d82b90952 0x184c35c44e583d2))) (q (q (w 0xe7c1a685470a1b 0xa3427286410156 0xb0431783070c3a 0x11dc241847f0cae) (w 0xae415b82750882 0x19e033806308aa 0x8d413ac26d01d1 0x11de15c87288583)) (q (w 0x15c428987791085 0x3a4139861d03d2 0x11aa272c62f046a 0x117c1b2852988aa) (w 0x19c16084e50c82 0x40c27585088583 0x9fc04d81150d2a 0xe2407482730c3a))))) (q (q (q (q (w 0x19403480d706b2 0x40e22f8235047e 0x9cc07b88670c39 0x1594405853c81ef) (w 0x47407b85c900ea 0x35c08183610c86 0x6242e440f7847e 0x142c34a861d04e6)) (q (w 0x8fc15b884b0a8e 0x18ba07bc0f70c82 0xb042d580f704ea 0x1640758067046a) (w 0x1cc07840678c9e 0x191a075c1e904a6 0x117c1d7835f0592 0x3de26487ce81e3))) (q (q (w 0x195a078c0f10cae 0x62634b81038d46 0x3c403283650165 0x19c32986430c9e) (w 0x8ec11b84ba84eb 0x193c22f805901da 0x128c184810300ca 0x14cc36082750312)) (q (w 0x194c32180f10f9e 0xa7a078c64f00ce 0x105c35541038ff6 0x8fc41d4189875e) (w 0x15ec0f4848f0c3a 0x1f3c299872f0ac6 0xafc0c4865708f2 0x3c421e84510666)))) (q (q (q (w 0x193c15d82b90bca 0x3c632080670ca6 0x1a603484e906bd 0x117c11d82370969) (w 0x3b440980688313 0x117c35186570312 0x1f3c29986c10c82 0x33a034c6530c86)) (q (w 0x18bc2d583650452 0x18c084811d022e 0x15340768813077a 0x11d20c4c7cf0dca) (w 0xafe1b282758452 0x8dc25984110c8d 0x117c1d981890476 0x190403483890c86))) (q (q (w 0x62622b887080d3 0x193c02c80f100d1 0x2172034c6c500ce 0x8dc3e240f18c9a) (w 0xf4c09a80e90306 0x8ee1b385e501e2 0x8ee11d83a9108d 0x187434481e91031)) (q (w 0x18c03280cf0446 0x11e41b382bb0572 0x7a42b184be8583 0x8d40c4835f8c3a) (w 0xad407680870472 0x11e415d82b90582 0x146434240ed826a 0x18bc0f482530ac6))))))))) (q (q (q (q (q (q (q (q (w 0x1940c488650c3a 0x39c11c823500c6 0xae407685c901d2 0xe24031c4790576) (w 0x8ec031865681cf 0x1c6c30e40638ca6 0x1c6a076c4790446 0x8e43cc42c188f2)) (q (w 0x33c0328813056a 0xe7c320885910a2 0x3b4160861d08ae 0xd7a076c0e706ce) (w 0x18bc114846f08ae 0x195c23c806301da 0x194c15d82b90476 0x217c426406386ce))) (q (q (w 0x18ba076c367027e 0x190407380ed0f7a 0x18c22d845f0cae 0xd9c13a40638ca6) (w 0x9fc3be86b881cf 0xae415b83a90c82 0x20643b340ed8712 0xe24076865708f2)) (q (w 0x8e60f482bb0572 0x19c327805900c5 0x7a4279406380d2 0xd841b986408477) (w 0x15d215ac2b9056e 0x87431782c1849e 0x3d42e480eb0c3a 0x35c1e983cd0212)))) (q (q (q (w 0x3ae051834c81af 0xae415b836110a9 0xae415b80ea81eb 0xd36146845281d7) (w 0xae40f484350c26 0x19021afc4790576 0x3ac1b9c46b08be 0x1b441843b381ea)) (q (w 0x87423a83c70676 0x1b942c387670c5e 0x115c1d985410ef2 0xae41c4835f0c3a) (w 0xecc07880d68767 0x19c329836f01ea 0x1a403185ab00b2 0xdbc07a84750c9e))) (q (q (w 0x193c03480630b56 0x19e42486be80b3 0x19c32086dd1095 0xae4235843d00f6) (w 0x195c22d80630b56 0x19e327806900b2 0x1904425807b0db9 0x187403382b906c2)) (q (w 0x193c03480630b56 0x116c292860680c7 0x1a608a80bc80cf 0x16432b806700c5) (w 0xac1ac40598c9e 0xb2c1ab402b86aa 0x18bc096857880c7 0xd9411386430b56))))) (q (q (q (q (w 0x117c235846d06c2 0x4b4436406788aa 0x3d607b864281af 0x3de22a845f08d5) (w 0x5a403387e10cad 0x181a033c2cd0c0e 0xd8423543b382d2 0x195c07a83c788be)) (q (w 0xecc1f587e10876 0xb3422f80670ca6 0x3d6292861c80cf 0x191a1d9c43d08d5) (w 0x1fc202cc05900ce 0xae429d406788ba 0x5ae208816a88a7 0xd405e446f8876))) (q (q (w 0xc1e22b83068947 0x1d9a02cc059108d 0x16432744bb871e 0x1104225802a80b3) (w 0x132608a829e897f 0x99c41744e584fe 0x3c600780f089d3 0x20c0f8833300d5)) (q (w 0x138425144f3815e 0x158e007885a8a77 0x3c618c864d01e1 0x10a22b1c64d0ac5) (w 0x2c403145798372 0xe8c39c4063874e 0xe8c1d385628b0f 0xc0c18284b68bcb)))) (q (q (q (w 0x11de1298476896f 0xe0432986858b92 0x1d4c0cb46ad86fe 0x9243c341978156) (w 0x1904361862e8d8b 0x195c1e98505027e 0x194c22b82230e7e 0x11de0f484768d87)) (q (w 0x194c2e486c30c3a 0x1b0e1e6837f0702 0xd1223bc4770ca5 0x88c282864106de) (w 0x172423b861d08ae 0xae415b837f0702 0xed223bc6c30712 0x1cfc16f82db0a0a))) (q (q (w 0x1b76361822308ae 0xed422a88350a09 0x18bc11c80ed0ca6 0x1b7430e83d5027e) (w 0xb7c16d86c308ee 0x3ac05185768473 0xa041b983b583d2 0x193c2d580ed0cae)) (q (w 0x20dc28240ed8712 0x11dc1da864088ef 0xa9c36743b58712 0xed414686570e7e) (w 0xf341ea80ed0c5e 0x8e42d5845506fe 0xdbc07540ed8c9e 0x195c1d4864101d7)))))) (q (q (q (q (q (w 0xf34329838906be 0x16ac0f480ed0d5a 0x16aa076c64f0472 0x115c1b9823901d6) (w 0x12407d40eb8712 0x1a64425837281f7 0x172403a833d0a66 0x115c07583cd0702)) (q (w 0x8e42d580ed0c3a 0x84a075c64f0572 0xdec34240ed8502 0xe2414684ac8473) (w 0x13d42c28239079a 0x10442b1865708f2 0x1e5c0f4840d0826 0x115c22a861d0ca6))) (q (q (w 0xae4326845d08d6 0x65c32b42a78576 0xe2415c82b7074a 0x193c1538646832f) (w 0xcc401540eb81d6 0x8e60f48238854f 0x11d411081970c39 0xaee2f28641032f)) (q (w 0x18741bb82390ca5 0x149421c843d08aa 0xaec327805908d6 0x3ac07886070c9e) (w 0xaee23c83e28473 0x88432985c90c3a 0xddc23a837906f6 0x181c075805901e2)))) (q (q (q (w 0x116c32b84450882 0x158a02cc64f0472 0x190402c8303032e 0x193c303823908be) (w 0x166075831f01d6 0x1641b382b50b55 0x8ac40a40598c9e 0x3c612581f881d7)) (q (w 0x211a0cbc83508e9 0x18720cbc19706ca 0x16ac22983690dc2 0xc84024805e8473) (w 0x1b941a082388093 0x65c2d5884b0a82 0x11b211cc60700b2 0x3d215ac457043a))) (q (q (w 0x89c159433d88a6 0x2fc084812d0c5e 0x138434a807b047e 0x164c0f1853d0a16) (w 0x14e429382d7062e 0x8e4320845f067a 0x190c15b81970b56 0x181c07a860700b2)) (q (w 0x16611c864108be 0x89c0b184db0c5d 0x1c240aa817b02ea 0x164c0f185250c3a) (w 0x142c02c802f006a 0x181c19e853d0c26 0x16ac11c864108be 0x1f4202cc64f032e))))) (q (q (q (q (w 0xd5207ac64b0bc6 0x12dc214417585a2 0x8e608e829e832f 0x11b216bc33106b1) (w 0x11bc236433d88aa 0xdbe05186f286bf 0xdce16d8319100d 0x20021dac6b70429)) (q (w 0x11941ab8359059a 0x114e0e78704888b 0xfb223bc46107c9 0x1b6a25bc41108c2) (w 0x4c2a944f588f2 0x14162db8009001e 0x149e1bc83310b0d 0x1a6c05186b70425))) (q (q (w 0x8cc0c645638d32 0x161624e84990346 0x6600f801902e1 0x161e23183311021) (w 0x164e23c8253091d 0x1a2a2d5c4fd0abd 0x11742f845b78722 0x5140a480f08b93)) (q (w 0x144c3bc868a81e3 0xe442f1c6b90156 0x179611f82ad04f2 0x176c12586f101e1) (w 0x3c43ff85088be3 0x18761b3873e8c0f 0x1bf2317c6f9068d 0x172423646418806)))) (q (q (q (w 0x136e34d84da8c87 0x11b2323c0a30429 0x1724292464b88be 0x193605582148b93) (w 0x14fa2e4c5c90bad 0x195e208865388c2 0x20522e4c5c90bed 0xac2342c4570446)) (q (w 0x51c32646ad827e 0x51c323464d8292 0x2dc1b446478292 0x1b6e18b83c08d87) (w 0x1e2a36ec1670fd9 0x1a7640f82690d3a 0x1b861f383090e9d 0x39c09985e50bd9))) (q (q (w 0x1fc2ef85bf0452 0x5240fe81f901e2 0x1c8c2e485db028a 0x16fe2fb864d0a1e) (w 0x51438486e30c8d 0x16842f2c5c90bb6 0x8ac2eb45bf8b7e 0x190c2f285a10bee)) (q (w 0x16fc2fd85f708aa 0x17961c1849c8b7f 0xf52321c4190f85 0x17242f846478606) (w 0xea430385ec8be3 0x17c413c84b50712 0x10e42df85e908be 0x11542fd85c90bb6))))))) (q (q (q (q (q (q (w 0x12d404981e68be3 0x51c1b083a90d7e 0x10e42df85e908be 0x4742f841e7887a) (w 0x140c34d81e70bda 0x17ec2e485db01e2 0x1a6c38941e788aa 0x176c0a380f10a06)) (q (w 0x17ec0f385ff0b92 0x136c28140f188aa 0x51c07585a1099e 0x16fc2f485c90bb6) (w 0x1b9a078c5d701e2 0xacc21681090622 0x7fc1ef823f07fa 0x14f429c850b01b2))) (q (q (w 0x17b42d0807b067e 0x89c23a836106ca 0x52c0a2814903c2 0x16fc2f485c90bb6) (w 0x3662eb80f10bbe 0x3c6112803d01a9 0x10b206cc0d90bed 0x1e8a0a2c403063e)) (q (w 0x9b43934147805e 0x52e22a86fc8293 0xd7a0f3c45b0de9 0x1174412435f88c2) (w 0xa0e08c828287bf 0x1f021b9c2e506e5 0x10dc3ec44cf8632 0x14e609187ae89b7)))) (q (q (q (w 0xfa61f4844307d9 0x8bc14581950b55 0x1f5c245848f058a 0x15ec1a28687094a) (w 0x14cc39786990d82 0x65606c8329066e 0x1c720fec15903f9 0x13a1f6c48106fa)) (q (w 0x13e1c883290146 0xed634d86990769 0x1494252c45d0c6d 0x1abc34545a18c0a) (w 0x3d423d45ab8172 0x84207ac0d9039a 0xd1a108c22f0462 0xc048422f8132))) (q (q (w 0x20c06742318016 0x107c1f4447b815e 0x44408d858c8b7f 0x163632383ce8237) (w 0x172618f838107a1 0x7222ebc24d091d 0x9c1ab41c98252 0xe6c1a340238046)) (q (w 0x274034439b813a 0x13606c804c8bb7 0x131a000c0d90001 0x36426044c781b2) (w 0x101e06c84068983 0x13da27ec0d909f9 0x36425e44f781b2 0x131606c84c4897b))))) (q (q (q (q (w 0x13ea2e0c0d90b81 0x3640bf44fb81b2 0x36606c871e82ff 0x1942264c2870991) (w 0x592043c081010e 0x1bba203c40709e2 0x13c61cb8287023a 0x1d7a2efc03f01a5)) (q (w 0xd8437a45e988b6 0x116c22e86748bdb 0x17de05185aa8be3 0x14122fdc7eb0b05) (w 0x1e4a2ffc38506fa 0x4dc157460784b2 0x14fe321853e826f 0x6e0bc801b02e5))) (q (q (w 0x190e09f836307a9 0xd5a323c14f0e91 0x17da326c44505a2 0xb341f546af822a) (w 0x218235fc46502d2 0xca419b46e38492 0x1bbe22e82b48dcf 0x1bc60f480a30425)) (q (w 0xfdc1f3802d07c9 0xe3c0ca402d87f2 0x44c05f419588f2 0xd842a284748df3) (w 0xb41ef874f0cce 0xb941fb83e707ca 0xb6337845d07f2 0xed2172c4610965)))) (q (q (q (w 0xb433c43f98146 0x13f627e855e805b 0x5d22a2c6e50dcd 0x4b4150455f8056) (w 0x10dc22382048ccf 0xfd41fb84248cdf 0x92c278402d805a 0xfde39786bc87eb)) (q (w 0x1ec32a46798a12 0x1ad435b85ac8dcf 0x16b614080a30ece 0xcfa245c7630915) (w 0xc541e046b580f6 0x2ac35b85708e0b 0x9522b8c6990722 0x129a35bc37b0702))) (q (q (w 0x215c2c8471b8502 0x1c7e16282d88e3b 0xd2239bc21b0405 0x1d7a39cc2c70152) (w 0x7b239fc461083e 0xa5c15641ed814e 0xa5e016821b027e 0x632347c02d0d1d)) (q (w 0xb429b418d805a 0x98601682608a6f 0x1e2a12ec02d04b9 0xb412c4749805a) (w 0x1d3e016879684b3 0x1f0a205c02d0815 0xb412f4753805a 0x11ce016847284bf)))))) (q (q (q (q (q (w 0x832004c02d0011 0xb40ed420d805a 0x66e016819a83b7 0x4a007c02d001d) (w 0xb43f24013805a 0x133e01684ce8ec7 0x772210c02d0841 0xb434e41dd805a)) (q (w 0x9c601682708d3b 0x16123aec02d0eb9 0xb42294585805a 0x181e016860688a7) (w 0x14fa323c02d0c8d 0x242b0402d805a 0x11643fa820c8a7f 0x3c2a4420d84ce))) (q (q (w 0x1aa23bec0090026 0x98c34746a98dca 0x1e2e15882b30f0f 0x75c3a4868f0559) (w 0x14fa3c5c78b039e 0x1a3a29fc013001e 0x1e4e15682b303ae 0x99c3fa82710e29)) (q (w 0x4c27c427188b2 0x10dc38147158012 0x124e12584928e07 0x188a218c43103f1) (w 0x123a3cbc5b100f6 0xdfc28244318862 0x19ec20f841d0b0a 0x11fc2d184610ebe)))) (q (q (q (w 0x167c03f85a68f33 0x7640c647a38e1e 0xc2425847af83a2 0x9561be82548f7b) (w 0x55e123815703f1 0x592123c00f0e29 0x15ac38b4715835e 0x5c22b5c45904ce)) (q (w 0x6c40b247c182c2 0x1c403c84c68f87 0x1e63e6829c80e3 0xa763b687c30955) (w 0x16e2255c6e107d5 0x16f2370c5d300ea 0x1b523e1c5d500ea 0x151428746d5823a))) (q (q (w 0x1f2e20a83e68a8b 0x1b6a3e7c37b0add 0x2ac2db46db825e 0x2ac1c886d48fa3) (w 0x106c21446d58652 0x1f5e3f5854c8837 0x1f661c788410d15 0x9c4340839f0f75)) (q (w 0x1662138c63b0156 0xd9c37a47e1806a 0x11c622e84708fcb 0x1cc20bbc17702f1) (w 0x1f6430d47ed88aa 0x6c425347f18146 0x424094871c8feb 0x1fee09c88568e3b))))) (q (q (q (q (w 0x1ff63af81c10b09 0x1ffe22d847f1056 0x19c20a5c4050295 0x11fc3dd83890f56) (w 0x1f3e1c087ce9003 0xeae1d283ab0add 0x20a21c3c36d070d 0x56439548078442)) (q (w 0x1e614280789017 0x1a52142c0310175 0x92c13746798cf2 0x204e0b182149023) (w 0xe442f1c27f0bc5 0x9fc28886b89033 0xc7c2b745118652 0x14f407f850c903f))) (q (q (w 0xca419c878f069e 0x41207fc09d00f6 0x1ec33c41058456 0x143608a80b8869f) (w 0xdd233cc7230dc5 0x1a821bac4d70d36 0xd7a350c11504fe 0x9643c947238456)) (q (w 0x209611384748f27 0x20ae09982590565 0xcdc29986990fa1 0x4cc3c9482f8652) (w 0xa440e782b08f27 0x53c0b942918f26 0x6c0b04793829a 0x20ce22e84aa9063)))) (q (q (q (w 0x16aa41ac1090f59 0x16ae03d80a3022e 0x4cc1484837871e 0x16ae1c885aa8523) (w 0x1a2a33cc6790a1d 0x1b0414e45778aee 0x564309800109de 0xcec395853d0a66)) (q (w 0x29c05682810652 0xdfc2b7429d8fb2 0x7a4076472b86f2 0x1f66202818c81db) (w 0x1b3e1c182610d9d 0x208e03f83911045 0x41a357c39f0d5d 0xd9c33240dd81ba))) (q (q (w 0x41e11584d108ea 0x134214ec38f0539 0x135c05c483b8456 0x1f9611587e49083) (w 0x16f2421c09d0a19 0x1b3a3f2c66d0fca 0x1b3e3cb87a30b46 0x8ac30e84d10cc9)) (q (w 0x211e1c485e28c3b 0x11540fb86cf0e7e 0x1cfc1bc85848d9f 0x168c23f867b0f32) (w 0x127411f85e68cf7 0x1b3c2d8867b0786 0x11fc30e85b308d6 0x179e22a85f10fca)))))))) (q (q (q (q (q (q (q (w 0x19d230ec07f0ba9 0x95233dc5bd1076 0x6e40cd4255870a 0x179613685e48337) (w 0xee22bbc28d0aed 0x168430d46cf8fae 0x87413384da8e7f 0x15de1cf85768f33)) (q (w 0xf7a2f2c4550bc9 0x101434747e5881a 0x11ac11483689077 0xedc22a834108da) (w 0x1154379846c9097 0x1cfe425873f0b56 0x1a6405d82d50545 0xcec29e853309c2))) (q (q (w 0x1bcc07f860285ab 0x11542368227056a 0xdbc03d82d49097 0xca430285250c36) (w 0x18d41b385a908da 0x212c22a873f08d6 0x1cfe05587ba86df 0xdbc2f8884b871e)) (q (w 0x199407385b2909b 0x21361b7845d109a 0x1e62428c34106d1 0xedc41b8625100e) (w 0x11742f880b70682 0x174403a82d48f33 0x28c3cc86650bca 0xdbc22e84410652)))) (q (q (q (w 0xdbe1b784a5109a 0x129632b883b0df9 0x7a42bbc0ab0aed 0xc5c374868a8bcb) (w 0x1092345c5990156 0x1d7420886571076 0x19c42fc85e50d02 0x107c32946e986de)) (q (w 0x107e20f83e68ca7 0x9c610c836f04e1 0x1d4c135868f0ca5 0xdbc37486288ca7) (w 0x9c61b7861504e2 0x11840c68647083d 0xdbc138863a883f 0x13c21b7c6af04e3))) (q (q (w 0x38c1bb46e9847e 0x9c237ec43d0872 0xd9c11647999032 0x183430784d10eae) (w 0x1154138829b0f32 0x1b8a3ccc6150c06 0x1154320480783d2 0x17b622f85ec9033)) (q (w 0x1e2a1cdc32d0735 0x894148478b8432 0x1a8604d86a08523 0x20de22c82730109) (w 0x9e41c485630b49 0xd7c32b87ab0446 0xca419d853308fe 0x1c0a41dc7990c32))))) (q (q (q (q (w 0x183a426c2730112 0x4c406a483b9076 0x88c35785a48263 0x20ec30782710a2a) (w 0x120c3ec46af8f32 0x1f66130849d093e 0xb56051832905a9 0x11ac1b483b70bcd)) (q (w 0xd042de85a708b6 0x19ea2f3c27108aa 0x11542f3822b0fda 0x2fa33dc6af05aa) (w 0x16c23f6c129006a 0x20ee02c85a7053a 0x41a42ac5150c49 0x16422a8855053a))) (q (q (w 0x9c41b7883b0456 0x1f6214ec6af0cf6 0x101c2cf81a70706 0x7a440580a70dc6) (w 0x168c07687130e72 0x184c28586990b4e 0xcec29e8533020e 0x16413884550652)) (q (w 0x19ec14e83b706de 0x17c419e40a78d5e 0x1dac16983b8834f 0x1a64372854d071e) (w 0xa76194833b0a66 0x69c14e85150cc9 0xb542d9429d8442 0x88414e810509a2)))) (q (q (q (w 0x29e22a86af014e 0x1a0214ec1150b71 0xb5605382d38d8e 0xb541b7c0ab1001) (w 0x48405c40a7814e 0x49c096859e85ab 0xca43eb83bc8773 0x183436a82708cf7)) (q (w 0x120c0d080fc8d5f 0x9cc1f6849f0faa 0x57a07ec3830e86 0x8240ce80d1016a) (w 0xd9c37a84470ada 0x170a05ac4550446 0x1f0a0cec5a500ea 0xd0407e80b50d8e))) (q (q (w 0x1e6435780a700da 0x15b618d83d081fb 0x1b41a080b50339 0x1e6407e847f0e86) (w 0x18b205ac6af014e 0x2d41b740fd8c3a 0x83205ac0b505a6 0x14620cec13f0436)) (q (w 0x1fc2106c6670ac6 0x1d5c312451980f6 0x1154406461d88aa 0x1ec28c862c8ccf) (w 0x9c42f185a68a33 0x178e05387970722 0x178c1b486670a31 0xa6c05383410f2e)))))) (q (q (q (q (q (w 0x14ec2c8451984e2 0xf1419185470e3a 0x1054161842b0546 0x1f640e884670dba) (w 0xca430e88550c4a 0x9c42ee87a30706 0x115428c80b50146 0x179a233c0a700f6)) (q (w 0x119c05a85a70bca 0x119c11581a688cf 0x8ac42a85e5016a 0x20a2233c0b508ce) (w 0x2d423382210682 0x1744093867a8a33 0xcf44268107071e 0x69c11084550a2a))) (q (q (w 0x9c405a84670442 0x1d42e841078a32 0x149422087430b66 0x41c26880a7020a) (w 0x115405a84670442 0x1d41b782d300eb 0x1ebc0c2841e80eb 0x97c3e4818c814f)) (q (w 0x10ec24e40b588b2 0x92427841078892 0x26435880b8830b 0x66c1594099865e) (w 0x6840b0419b855a 0x63200dc1730036 0x89c26841618372 0x96e12d81dc8343)))) (q (q (q (w 0xd12138c6530949 0x1a4a15bc2b70572 0x66a15cc031058e 0x28415c419b8276) (w 0x66e136819a8143 0x101a094c1290945 0xb7c1d841af835e 0xcb41a3426d85b6)) (q (w 0x2a42e042b98732 0x8ac23840a98982 0x11541b38756858f 0xacc0de875285bf) (w 0x1ea441c432d8562 0x65c1d843458172 0x78411282aa832f 0x89400d842486df))) (q (q (w 0x1e5435c401b8c8e 0x8121ccc28d0156 0x15c21d8c21902b6 0x60c14c441f8d36) (w 0x1a3c01642998302 0x52c347402d84d6 0x1e32016c45b005a 0x105c2f4414b8302)) (q (w 0xed61da884088cf 0x17ca1f5c81307d5 0x1eaa252c15302d6 0x86410243a5874a) (w 0x8160a6815104ce 0x17d21ccc39f0731 0x1cf228cc28d0156 0x14ee15583bd04f2))))) (q (q (q (q (w 0x2962e080a50151 0x2a6161834307d5 0x8ba1a1c7e70855 0x8142f0422f865e) (w 0xcbe0168420840b 0x7360e684bd09fd 0x564262824103f1 0x55c0b2840709de)) (q (w 0x1db40f68213015a 0x2b60f486130a16 0x20320abc46f1019 0x115440a415986c2) (w 0x79e1b281e682cb 0x12420f6c43d06a9 0x6f42ab42418f02 0x8d407980e487d7))) (q (q (w 0x3dc32e406580ca 0xb42203c4550eae 0x19407283570016 0xac168400b846a) (w 0x127421b855e81cb 0x1fbc16b400b8016 0x149c079849d086e 0x120419a83cf0662)) (q (w 0xac42440f386f2 0x149c005846505ae 0x4ec24082e30662 0xc8c0a18379079e) (w 0x3cc1bc83cd079e 0x3cc203865e81e7 0x41430540f380ea 0x19e407641438cbe)))) (q (q (q (w 0x18ec2e9868103d2 0x30c24e84750e22 0x1eac16b809300ca 0xcc4293800b08ca) (w 0x3cc42281350286 0xf3c24082e300ea 0x9ac40d400b86f2 0x30e03a862080cb)) (q (w 0x10a2076c0750cbd 0x10c06a40f38612 0x118c3af40438122 0x10c3ce80088287) (w 0x4fc06d80b1015e 0xde41c1837f06c6 0xc0400782d08087 0x8a43ce872a81b7))) (q (q (w 0x10e0218363027e 0x12a211ac3a70e55 0x190c40f826b88aa 0xd8c1e783a30b1a) (w 0xc7c29f4335827e 0x10e0218334880f 0xf4a18dc31b0e55 0x9ac1b1813f046a)) (q (w 0x9ac18d80428843 0x10e19a8421066a 0x10a135c3a710d1 0x1ed40094043833a) (w 0x8c404880c105a2 0x13a41b187c10036 0x1d1c1f581870302 0x8940e782b10382))))))) (q (q (q (q (q (q (w 0x190a00dc13f0086 0x6c048c37f063e 0x143c03f86548037 0x542b081e90426) (w 0x33c4108093015e 0x1d1c27483630036 0xac413c82b3047e 0x4fc0218225039e)) (q (w 0x5400c80f0802b 0xd8c09f81cf07d6 0x2a00ac043044a 0x1d4c383400b8746) (w 0x2c00a809105d2 0xd8c021813f044a 0x6621b81ec802b 0xd8c09f879d0029))) (q (q (w 0x6e2208720802b 0x11da021c0030165 0x2e2048c41d0592 0xd5200bc0bd002e) (w 0x13e2060c44708a2 0x146c264419d844e 0x8ac27c41ed8dce 0x92c0f685530463)) (q (w 0x115c2b0819d0a46 0x3dc3ab84750a5e 0x1f94401419d86c2 0x4ec12c82ac83db) (w 0xcd61b084748637 0x10861d783ad0a7d 0x17ca214c1e10f25 0x180427885ef033a)))) (q (q (q (w 0x1e142b0824b094a 0x44291836508be 0x5920cec00d000e 0x440ce85fd0462) (w 0x17ca0b2c00d000e 0x5940a9814f1066 0x5962d1800d0bf2 0x12aa0cec36307a5)) (q (w 0x54e0a9814f001a 0x8c61e0831509f5 0x672237c30105a1 0x2243fc419d8752) (w 0x5342d181650436 0x79e11581e68903 0x12460f4824b0205 0x102e156840b0565))) (q (q (w 0xaa254c3a70055 0x29c23b44ab8746 0x10442248485090e 0x1bc00040a78f56) (w 0x1a0c12987288003 0x1d02037c0750652 0xc2c1ab40398072 0x8405e44778612)) (q (w 0xb2437f40218062 0x62c0ee44c588ca 0x143e1d182d689f3 0xdb418182ef0a7d) (w 0xfe4368834a86db 0x180a1fcc0a30d32 0x70c0294523820a 0x70e057856080a7))))) (q (q (q (q (w 0x1eac015837305a1 0x117c21c843d0032 0x70e05881c286e7 0x632293c3650459) (w 0x1c340ac452f8382 0x10822a9c62b0186 0x7040dc829305e2 0x18ac22d80c3030e)) (q (w 0x1084233853e830f 0x1f1a0dcc38506fa 0x61c2c281b90f46 0x9e423f870d0bba) (w 0x30c0f385a7025a 0x154c311861b0c56 0x177401640c38c06 0x1892016c62b0186))) (q (q (w 0xb6315802d0cae 0x18b2061c0750c55 0x20f20c3c02d0502 0x1c3407585a7072e) (w 0x61c0618621023a 0x186a016c02d0c5a 0x117c315802d0c4e 0xcda016c0c30c42)) (q (w 0x1b0414080c38d22 0xef42a6854b0dca 0xb6016860281d7 0xf4a0c3c319080d) (w 0xf1c31041b988de 0x1c34016862300ea 0x4543ac402d8c56 0x10ac0d1852e8383)))) (q (q (q (w 0x18920d1c233085a 0x9bc3cd41e786be 0xacc158823f04f2 0x10ec1ef438588f2) (w 0xf7a203c45d08da 0x20aa1efc45b0f4a 0x79a216c1330c3e 0x79e3148603044e)) (q (w 0x13d2233c1570c49 0x10341c28109072e 0x18b43128407070b 0x89c0f0802d03ce) (w 0x105429b446d8c52 0x11b6236860289eb 0x14660f385190c59 0x188c1b088250c05))) (q (q (w 0x1462236c62908da 0x18b42368621073e 0x7cc03541e783ce 0x161c15382d083e7) (w 0x14e186805285a3 0xfea186c6ab0d2d 0x61c1bd85cb0f46 0x79c30d84790a46)) (q (w 0x15f21fdc629005a 0x24c090848f08d2 0xb5c2e285cb0f46 0x11e429185a706f6) (w 0x11aa090c45f005a 0x48429f83010032 0xdb41fd862108be 0x79c30d862905de)))))) (q (q (q (q (q (w 0x210c2d341218792 0x14f427086230a46 0xdec3d183290672 0x188c29181e70c36) (w 0xce631181870c52 0xc0618283010619 0xa9c2c3815708dd 0xce431083010a7e)) (q (w 0xf24090862d08b6 0x18a4177836d0c46 0xdb403386248243 0x1882153c6290242) (w 0x159a182c3650daa 0x79c30d81210622 0xb4153862d08f2 0x10843d541218c52))) (q (q (w 0x4de0f28136854f 0x79620b83af0285 0xc361e98121079d 0x15d219cc4630ec5) (w 0xe5c200436d8b96 0xe8c1d3853e8793 0x4ae09584a287f7 0x100623f87fd0969)) (q (w 0x142c03f87550efd 0x10862a686e50aaa 0x16ea234c23702c1 0x2235c6170456) (w 0x121c3d7400180ee 0x582236c42b0962 0x2ea0b0c2330332 0x1cc2e641998a6a)))) (q (q (q (w 0xec0bb44878b5e 0x149421d88330006 0x5de1b2845d09a2 0x7060e0811509a5) (w 0x182a251c0750b5d 0x141c2e944b580ea 0x50413544d38cfe 0x84c38a821484d7)) (q (w 0x1a1c0d98802842b 0x146622a80ec8367 0x1d5a297c4550341 0x1164102453588aa) (w 0x154e10e86f6840b 0x1fea1d8c2630761 0x4fc0ce45578706 0x157e1138734833b))) (q (q (w 0xc02255c3310955 0x53c1964301875e 0x66e1c1819a829f 0x13f20d1c1610345) (w 0x1154197432d87e2 0x29615b80a4865f 0x18aa15bc0a30769 0xe921dac5bb00f6)) (q (w 0x9340e443a5890a 0xbac0db83e68393 0xc3a0dbc4610892 0x1604264430f8632) (w 0x27c03843e187c2 0x25205ec0bf017a 0xcc01884c700e2 0x94c1ae4031817a))))) (q (q (q (q (w 0x2f61108470812b 0x5d205fc3a70bb1 0x112c22082db097e 0x84c3dc81fa82eb) (w 0x4141da421383d2 0x6216dc6170d9a 0x1a8438640e581ca 0xed608285ba86bb)) (q (w 0xd841ae88250c79 0xfe405482a286bb 0x14f429986130d32 0x1984194833b03d2) (w 0x1c3421d843706ba 0x185c16d8673076a 0x2a426886728153 0x18f4350862a85b7))) (q (q (w 0xb6c23582270442 0xd7633f82db8c2e 0xefa1dac41107bd 0x1ec2fb43bf8a96) (w 0xd74417866a87bf 0xacc1f5825886bb 0x86c34e43eb82f2 0x1984342867e87f3)) (q (w 0x1cbc19f446b86ba 0x69417b83d688e3 0xbde09683c0834b 0x18b420684790e35) (w 0xd2416184b707d2 0x186c01685410b06 0x28c0b187eb03ce 0xf061c785ac8693)))) (q (q (q (w 0x40e12181eb0205 0xca42a28349042d 0x186c31282810146 0x7ae29185a703ce) (w 0x186c19483490971 0x189429185a703ce 0xca415185470c26 0x1d6a1a4c5230b4e)) (q (w 0x55c20884b7078a 0xb0c31280a706be 0x7ac31683490bba 0xc243a741eb8c06) (w 0x14fc1b083c70032 0xf34016848906f6 0x7ac310836107f6 0x15d41b9862c8613))) (q (q (w 0x42418485cb078e 0xb424483fb061a 0x18841b081e70c36 0x8407a430983d6) (w 0x4a400b85d70352 0x40c1508217012e 0x148430984e10d4a 0x16242c181150136)) (q (w 0x148c2d383890ece 0x186c140802d08f2 0xe041b6401783ce 0x5c18683cd0212) (w 0xb431281570c5a 0x18841b081e70c36 0x39200bc30903d6 0x21241bb4021887a)))))))))) (q (q (q (w 0x12ac19883c70872 0x4840c383fb0a1e 0x117c2918017063e 0x5e0f5862106c2) (w 0x169c1e483970d65 0x186c14080930386 0x39600b862303ce 0x147a07ac397104d)) (q (w 0x78c15085910aa2 0x8ac2d3812d038a 0x79c30d80170c46 0xa0408e80f48243) (w 0x5c31180f588f2 0x61e0f3861b005a 0x8ac21e80b31039 0x117c0ab8475101a))) (q (w 0x61c3168003000a 0x3942228624830f 0x61c2ee880d0c5a 0x1d9c406862c8387) (w 0xe241de854b0d82 0x8ac2d3812d0386 0x79c30d802d0a5a 0xe1c0170c46))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14499438108649850052614),(4,119860593524869),(5,1139534415481471191),(7,119860593524871),(9,119860593524883),(10,1139534415212847257),(11,136904298627124),(12,1103503968993730758),(13,1130522268155822230),(16,74357977846845786507894990),(17,999917878961578119),(18,6494006103054195196039),(20,85772108734599),(21,9076798002144061571207),(22,136901278269492),(24,1842126183651868697),(28,8523224521153614848135),(33,83573018345605),(36,7563957791726800871560),(38,47522051017481406482645613344060481540),(39,6510272537),(41,16040190086),(44,67),(45,7047444454062500708488),(49,8302007728900203028615),(50,139102986444973),(51,1148554809681100897),(52,1261043631469543432),(55,9371513490829813891101),(56,1842008533156143110),(58,2072663),(60,115464222261428487545389103),(66,9002857885867424587923),(67,1116979029519540358),(70,6936804533563372576901),(72,1148544913740849359),(74,11363757328498918924313),(75,170428463259667),(76,3468379716618840866835),(80,423386195876323335),(82,1788117074863382532),(83,1148544913472037026),(84,1135044011738538108),(86,1072088113765389847874928812078),(90,9335043392732535292066),(94,9187577554024525111465),(95,1013430876934693071),(96,999917878962077875),(97,1720561983155847230),(107,53330676457497),(108,1787965337627713540),(109,1035947775090065607),(110,47525620721578902731620965680362438670),(112,136903627571353),(114,75263565181693316146651188),(115,136904298733721),(117,572010485298765856),(118,16980574422),(120,65289115463598735545761925),(121,1062963875161890992),(122,69827377766465),(123,139104932790487),(125,66498484090639526938230929),(126,1144013271868620821),(127,5838905369),(129,4611978786491987132438),(130,136904298537113),(131,139103456428220),(141,85771571437601),(144,75262458377063189707210804),(148,1261043631469543441),(149,1261061223655587857),(152,65288783368158364619120776),(155,869299194304897169),(161,1148557009174118615),(162,139103322087600),(163,1261096415543894036),(164,139101979811997),(165,12886466733),(167,9334921797191997907104),(169,135255434117283),(171,140204444541144),(172,1148554810553540823),(175,94569275629700),(176,105016045478050),(178,12886237208),(181,140204444541154),(183,73751411787513494880026761),(186,9261301474976778084557),(187,75264155644155005490217113),(191,307041168527758110209454997532),(194,572010483352510493),(195,75263602232823395925401652),(196,9187325324955051303060),(197,9002857887516893552808),(198,102266259734690),(200,114859759342582637286236192),(202,69827377766487),(203,5172603779724764302148122281754800),(204,10330933365181262250004),(205,76473561115149296941154461),(206,9408852905719489896601),(207,999917878962077719),(208,1121530463137570985),(209,114362028630178),(210,16913375373),(211,139104932528254),(212,170427591024662),(213,208915598417979),(215,2435253965947869904900),(217,1720444885033271343),(219,77078282337941328869294242),(220,69521536662592224731857030),(221,9408965512751396298927),(224,4685765755087962161160),(225,75264635255014365479641140),(228,11806479192864682352657),(230,3910970979345934680080),(237,77076142290422957662797969),(238,106115355779234),(242,140204712845519),(243,12953485364),(246,945861454169715186086032711774),(249,7748474768760792842387),(250,2301972),(254,1387137825643855877),(256,3449113),(257,846777897163456660),(258,1139510222869782592),(262,29319919505389520752607257),(263,68723839246361),(264,170428396429350),(265,767615918766318059631719661588),(266,1396277516049760262),(271,12416393268),(279,1540282755445891091),(280,58488181990141856815126896510853546016),(282,9335169517714646212823),(284,1441205211435089980),(285,1878068121400131637),(288,14020597449495986257980),(291,119860593524904),(298,9335047910077265846336),(300,869298643609600157),(301,1139516821281841314),(302,851279847053607069),(303,1139514621721690274),(304,1139514621251829917),(308,869295895300382880),(309,8302007728900203356305),(310,123160269340877),(311,27985420348),(312,9408979022453518377122),(314,136903694753945),(318,1441220604597854240),(321,175926222905361),(322,1261021641035644935),(328,9408708765239559299225),(329,9408979023552426016954),(330,17047224511),(331,631417429234187251788138356884),(332,17047216301),(334,136349642924065),(337,1540278906820018201),(339,77078245412919189777580084),(346,136905708019893),(347,3468379719917845553172),(348,1540300897656692758),(349,69827377405981),(350,896305396087570564),(351,136903627645081),(352,572025876515127325),(355,9187577554024525013145),(359,68726725165116),(360,631423777459952433327488295118),(361,17047683159),(362,10330469431197724491796),(363,9076798003793396162710),(364,15053020595190753755202),(365,138555177050236),(366,923326993851793540),(367,1139547610426384537),(368,932334193106534532),(370,1148555359906750654),(371,986377388634980484),(372,119860593524899),(373,1148555905367113890),(374,1878060423610736652),(376,15973589168),(379,1585320400517603353),(384,1148536666665394383),(386,75263638968670708147167284),(387,9187347846801680384148),(391,8781663611061588770958),(397,68009198652320438912565405),(405,2785371),(406,499942443484299308),(407,77078356174465467019624610),(410,136904298913976),(412,9408839394919600980130),(414,139104933036216),(417,12987579781366372089888),(418,2213847997219260776468),(422,170432825565209),(423,47832782774297),(427,999917878962077846),(430,16912449623),(431,140204444541112),(439,869299194304995481),(442,154487222706229),(450,72240438993945642058883169),(451,1008928926910218396),(453,1585336894333083680),(460,69824827408437),(461,188022595969049),(466,140203236532443),(469,1148554259522642124),(472,9002880402216092803241),(473,136905708208339),(474,1148554809680838753),(476,702645111263600673),(479,1855536378629718081),(480,4686035998007800373273),(483,136905574064343),(491,138554371571884),(495,423386197285666841),(496,4686035992508765798425),(497,68727664451613),(500,130857387475110),(501,477900472245874170407066771592),(502,139102919237789),(506,572025878662881333),(507,28790415380),(508,9408708771836629090457),(511,27985420365),(512,77078356160953570572337314),(515,1121527164602613857),(516,8523404687681248616600),(517,7121289991448763343008),(519,201218077605934),(525,1062963875161702575),(527,227055661408321),(528,194067829268509),(529,563017027657572372),(532,106115221495971),(534,77076142272404161106780313),(536,14020912673427993042980),(537,170429872873497),(538,1945622115810689074),(553,869296994543542434),(563,1148554808674123828),(564,860284847150874779),(565,138550613057660),(566,77078097870495646051803298),(567,126457864577158),(568,3514388),(569,58337681387915715420618897),(570,16711876792),(571,1076479072627450006),(573,65289927187903518518485139),(574,572010485097414688),(576,99516742344728),(579,7895909108658213396501),(581,68727664902226),(582,14020088513050138124341),(584,4611978786491584479254),(585,1711436585125814325),(591,139104060407996),(592,18858262548),(593,139102583455768),(594,17114800291),(596,74357239914028594649227399),(597,9076811514592278274183),(602,16980295848),(603,140203236311206),(605,14093884498192760496193),(606,1751958533056086060),(607,1130525566757953671),(608,1787965337157812228),(609,869298094524981415),(610,8523409190731657134287),(613,3416084),(614,864776896871931929),(615,1013429776952918153),(616,136905574113464),(617,1135043456008626226),(618,3481873),(621,9335164993771436155048),(623,3514649),(624,3547417),(626,175926223011865),(627,3547421),(628,1139516820744904864),(629,3514655),(630,3547423),(632,69825498456124),(633,968373436022988947),(634,1135034111502966956),(635,1783483730447679532),(636,604173076778866513572361732258),(637,262470492037476332793191841836),(640,140203236393136),(642,981897982155882520),(643,68723033915421),(645,3547445),(646,1261043631469543444),(648,5839003701),(650,139104932913336),(651,1720545490481061935),(652,16980549846),(656,3547457),(658,136905707921577),(659,75263639126318141488398504),(660,139104933036248),(661,14610298737421724516418),(663,1139547610426122409),(664,1143994578694602878),(666,139104932913368),(667,138554438451372),(668,53331682893849),(669,3914970574576625223016298763239456),(673,8523849815),(676,126453636186244),(679,2892057),(681,1121520016703365301),(683,1139534415682314385),(684,208915733127228),(686,1008886589873487968),(687,1121502421430075528),(689,1860038328989499417),(690,22817251353),(692,94569275629705),(693,9335043399330276221076),(694,8302034753246746378385),(695,136354073264332),(698,572025876515356704),(699,8523538482),(700,1071986467646464175),(703,10330415389651463372805),(713,1711437685778194461),(720,136902084042816),(725,53332152852505),(726,4686035996358532931609),(731,188022998622230),(735,1148544911861473446),(740,1013431975707672733),(747,1711436586065338413),(749,1261055728781828104),(751,65288783422205408773849233),(754,8523538485),(758,1139547610023649464),(760,16712130686),(765,3137618),(767,9335047910074916995096),(771,68009198625294443101831325),(772,170428463464473),(777,3547447),(791,115465033918161135642271766),(792,9002857885867424759941),(796,9408947493957323702462),(800,1148557009576632508),(802,17593863929864),(804,53328260309000),(805,136905573982392),(806,549710667369995814319500083332),(808,136349240836228),(811,140204712976574),(812,68723503702036),(819,140204713124056),(823,1112492474403037348),(830,76473782561643824523026564),(834,136903627546777),(836,210015244755038),(837,9150233632238901846048),(838,208930027315308),(839,1148524020670759074),(842,169328817643545),(844,3383639),(845,3383607),(846,9408708773487171616928),(847,2287634973514098982932),(848,4362510361),(849,210015244755041),(850,3416445),(851,572025878662840352),(852,27985616978),(854,8301904132363334844569),(858,22817447961),(859,8302030241949530955840),(861,1148557009912430812),(862,22817726484),(863,1040455773166313607),(864,3383679),(865,123159866687513),(866,19647332203721134262427668),(867,1040471),(868,12416393280),(869,9187586568370605433001),(870,16443154556),(871,53332622852176),(873,4686035980413936566304),(874,6510272577),(875,136903694426176),(876,33551602609416438540681262),(877,193520556580881),(879,3121461),(880,136349912072213),(881,1387144422915194909),(882,3416405),(883,229252201357337),(884,103912372445249),(885,2547732),(886,3514721),(887,136904701386933),(888,1396163717401845785),(889,12415664152),(892,1261021640901402632),(893,436900846270414868),(894,9039904516195933970589),(896,2398355979149968146454),(897,1112492474403037332),(898,193520556679200),(900,169328347742233),(901,136905774579798),(903,98966515687445),(904,16980549684),(905,1396185707835727910),(907,1139548159443738805),(908,9076901584935490994326),(909,1720444884832075841),(911,123314344715807602564980802),(913,1148554809680666777),(914,139102986543292),(915,139101979771037),(917,1139547060267884750),(918,193520556793888),(919,3514709),(920,140204444647608),(921,1860173571604095014),(923,7121289988698641997972),(924,188022327492615),(925,9335065933273479381197),(927,770135),(929,1139548159779184797),(930,130853696282789),(931,9334921797191997825177),(932,869298644079460514),(933,4686035980413802266662),(934,136903694557337),(935,138554438713548),(936,65288783381671362859958405),(937,1139516821281816738),(939,136905574113496),(940,1441221704109391904),(942,1148544911525945506),(943,1148557009711120606),(944,3137847),(946,572025878662783005),(947,1720444885033271361),(948,169328817643556),(950,170428463489062),(951,1148557008100319422),(952,1860056471401144342),(953,9408956492909435797708),(954,95668787273862),(955,69827377766480),(956,3514711),(957,193520556818509),(958,126458468614348),(961,1144051211059576884),(962,1121531561642467481),(963,9408708777335999340706),(964,15973613741),(965,9408708771837098868896),(967,51682885156884),(968,9408979024651467980990),(974,1013428677844263072),(975,1013428677172789405),(976,8302021240249377882269),(977,98966516727829),(979,1261083214357930004),(980,2531609),(981,140204511650014),(982,69822545395737),(984,69825498357785),(985,3579028655863706583048),(987,8707800057628622971040),(989,6308945942),(990,9408965512753544028359),(991,8301827554674377588872),(994,9408947485158747242658),(995,34087008149524),(997,1108012517094187174),(998,1720444884831576111),(999,1117016417478754461),(1000,22952026199),(1001,1148557008100319295),(1004,9335151500564068843677),(1005,1148555359436914878),(1006,175926222913568),(1007,1391629878721429524),(1008,136349105725449),(1009,153933775577108),(1012,170982581968993),(1014,1261043631469527057),(1017,139101979713693),(1018,14093884496541143916583),(1019,7121289990348714778769),(1023,77078356174464369454448802),(1026,9187586568370605531317),(1027,169329153187869),(1028,1148555360443285679),(1030,140204444647640),(1031,193520556695584),(1032,229256563531829),(1035,1585320401456799761),(1036,1148557009912176828),(1041,53332152852509),(1042,136903694753961),(1043,4686022487209387999264),(1045,58337459990954185596313753),(1046,10478448724796764299284),(1048,55617229322867581235019941),(1050,88519209295897),(1051,1139511872942481555),(1055,53328260309014),(1058,8302034753247350628505),(1059,122601385500725),(1061,8523620439),(1063,140202632265903),(1064,123159866179671),(1065,53332153090077),(1073,47833118122009),(1077,2147688468),(1079,572010485298765849)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2722816,get4 s2722816 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2722816 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x84237841708d9 0xd64072862d02ae 0x117c2ee80190056 0x7ae0e1843d030e) (w 0x169c2c8822b0bbd 0x209c084812d025e 0x119c31684790502 0x79c30d802d06a6)) (q (w 0x7ac1c480170c46 0x394233862c825f 0x70c21e812f06b6 0xd62072c45f030e) (w 0x180a097c45f0766 0x13c31140e581ca 0x13e0728621002e 0x13c2d3821f08e9))) (q (q (w 0x186c00b8623060a 0x1b040f6404f83ce 0x188c09683bd0a96 0xb40f3861b002e) (w 0x61e2a6870481cb 0x3920e1c03105b1 0x5c31185a7072e 0xd0a072c16b0c5a)) (q (w 0x8342b181c50a96 0x10441da838904f2 0x18841e0862d00ce 0x188c2d3812d005a) (w 0x7ae0f3861b002e 0x9e417881210c05 0xd7c20883b5054e 0x209a090c0170c46)))) (q (q (q (w 0x186c00b8623025a 0xe5c016847903ce 0x48431680170c46 0x79c30d82870892) (w 0x7ac22481210c5a 0x5e02785a701ca 0x1892016c3ff030d 0xe240334017802e)) (q (w 0x1c1440781c2809f 0x18a2072c1170e5a 0x27c1424017802e 0x174179804a813f) (w 0x12e0c081d300b6 0x784133845909f1 0x1b9436080c28243 0x30e1de854d0a96))) (q (q (w 0x5a0c3c3f9002d 0x99c00b41c38e92 0x12ac254800e83a7 0x7ae1d7877283cf) (w 0xaca0f6c35d0cc1 0x84a106c2670242 0x77c0bd42138146 0xa1603d8658842f)) (q (w 0xa1e03d811710d5 0x252153c7e90699 0x26c0f480730fbe 0xc16146882685e7) (w 0xc261a687610d11 0xb5e23183ad05ad 0x19aa186c46b0b75 0x1b7c246433185b6))))) (q (q (q (q (w 0xd260b385be8687 0xc32038c0710e3d 0x99e11f82670d4e 0x5ac208844905c9) (w 0xd4e3a2853685cb 0xdb61f4816d05e1 0xfa21b9c6e9020d 0x16f21bbc4130592)) (q (w 0x88426843818b56 0x5c1e0c4570767 0x89c09d82128793 0x142434a824b0c7e) (w 0x1bc1fb85d50a26 0xd741b385bd00f6 0x20b2037c1e900ea 0x14c42ce806b024a))) (q (q (w 0x31401e80c9007e 0x94c0ff81550abe 0x78441585d501fa 0x1ae11580170c02) (w 0x92c24983dd03f1 0x139c2bd806b0c7e 0xcdc29e872f0a16 0x59c0b4843d087e)) (q (w 0xd74194817709a2 0x1bc33681e900ea 0x1bc1b4822b002e 0x1ae33183c1002e) (w 0x16f2037c74d0701 0x18fc1258105069e 0xd74037866d104a 0x1ac331801700ea)))) (q (q (q (w 0x1bc22b86ca80df 0x1d5a035c45d00d6 0x1ac30c406f88ae 0x3161b0882480d7) (w 0x8fc0bd81470565 0x142c38481fb02aa 0x1ec19f853d09c2 0x78423a83650b7a)) (q (w 0x3260f4806b044e 0x18fa07ec1670f95 0x49630c80c901ae 0x1b6c2ce803f0261) (w 0x9bc2ea806d0a9a 0x1a0c12585070cb2 0x16f411583650a2a 0x1ac064863f024a))) (q (q (w 0x1422064c61903d2 0x4c634a812588e2 0x14d4054820f0c7d 0xd841e380c50b7a) (w 0x1864064866d020a 0x115c05e406b80d6 0x11740358782817b 0x59c0e7817280d7)) (q (w 0x51e0c084f48193 0x78c0a5c14b0a6d 0x5de13c83b482e7 0x137c352851f0321) (w 0x40a0c8c24d09b2 0x107c1df410384f6 0x7ee113835e83f3 0x1c8c0fd86d50b51)))))) (q (q (q (q (q (w 0x84e278806a83ff 0x1b041f3840d0e35 0x15643a5857302c6 0xd7c035427b88f2) (w 0x7ec0ca806a869f 0xe0629781ed0b5e 0x51c41582bb0b99 0x65415a81e1002e)) (q (w 0x11741c081fb00d6 0x89c214852f03da 0x16bc073865a828f 0xaee363806a83f7) (w 0x89c1af814703f6 0x7ee08285ae828f 0x146c2c180790159 0x7a402c823b086a))) (q (q (w 0xa0423c824b0652 0xf641a1876880f3 0x92c23c807907b6 0x29e42380a680f3) (w 0x16a4053807900d5 0x5c0b281050b6a 0x1e60a381fb0782 0x8ac1af854300d5)) (q (w 0x1e603c85b10cb6 0x128c32d8367058d 0x1e4198845500ea 0x29e0ff806a80f3) (w 0x1e41158195069d 0xd7c07a806a815b 0x51c0568633020b 0x7b2056c22b00f2)))) (q (q (q (w 0x2b611580ad0a2a 0x29c19485fb0975 0x16ec2d781470b52 0x1e603c80ad0946) (w 0xd842d882210209 0x29e03c8685017a 0x1a1405385150b75 0x982053c0790442)) (q (w 0x100424e83510692 0x115422e847f0cce 0x1f641b980fc815b 0x2b4035845508ba) (w 0x2b603c829b02ca 0x55a05ec15700d5 0x1d5a07ec07906c2 0x416035827b0876))) (q (q (w 0x1e422e836101fa 0x29c00b824b03d2 0x51e290823881fb 0x92c07e85b10afa) (w 0xcda0b2c0a7002e 0x123c21781470a7a 0x92c07e85b102ca 0x1ac0bb80a7002e)) (q (w 0x5c07e85b107ea 0xd8429a40fd814e 0x1bb436d858a828f 0x1c4c2158513063a) (w 0xddc209816302da 0x117419e80a7002e 0x3f42dd81470b62 0x17fc056416580f2))))) (q (q (q (q (w 0x2b603c81470b62 0x167c1dc87a30d89 0x7a41408165015a 0x51c2d880a7002e) (w 0x29e03c80fd0b76 0xd441d6836d0a09 0x1ac208806703ca 0x16c419e8535014e)) (q (w 0x117407e85bb028e 0x5ac03540a780f2 0x29c11580e0815b 0xe1403540a780f2) (w 0x16c40f0835f080e 0x16a429780c50b76 0x38605386f300f2 0x1e407083650dad))) (q (q (w 0x9d42d24079814e 0xd842d840a780f2 0x1aa053c0a706ca 0xd7c00b80e18bca) (w 0x3f6114845d056a 0x51e053865b0b62 0x8a42d7815701c1 0x115c40240e188ea)) (q (w 0x29c22e80e1002e 0x38603c85a4814f 0x29e0a380a706ce 0x16c41b086c70b5d) (w 0x11d422b822c828f 0xe2439f41658eae 0x5ac20884490962 0xd840a385af00d6)))) (q (q (q (w 0x16c403c845d02ca 0x1e43064147814e 0x92c0ab810482cb 0xcc41b3845d03d2) (w 0x4160a3816505be 0x414037c06f002d 0x18140a3816506ce 0x1812053c0a700f2)) (q (w 0x444413410580f2 0x182a0a3c397051a 0x5de15f816580f2 0x5da0cac35f0575) (w 0x1e1c23940fd81fa 0x3f4082417783b6 0x13c03540fd81c2 0x7e4188874e809f))) (q (q (w 0xedc208806704da 0x16bc07e80a70912 0x5a082c5af0576 0x88c0ca41898312) (w 0x6560558491002e 0xa040edc3b500d5 0x7e607e80a704f2 0x594082819501f9)) (q (w 0x3f4053811d03f2 0x41434280e0820b 0x55c293835e82cb 0x41407e829b00f2) (w 0x59400b824b0426 0x185a053c0fd014e 0x3f629a80a700f2 0x1e405384b503d9))))))) (q (q (q (q (q (q (w 0x1e607080fd06ca 0x1832034c09b00d1 0xd8400b85150442 0xd8430640a780de) (w 0x26c38040e180de 0x6ac19681b1035a 0x175c3b3871b05fe 0xa0423c857d0b12)) (q (w 0x5bc03687ec81fb 0xe40bc844f0b2e 0x2342ae81690d7e 0x8fc12785cf010a) (w 0x1384150829f038a 0x45414080fd0a42 0x384110835f00d6 0xd8400b845700f2))) (q (q (w 0x18d4053833100de 0x1e201cc06f06c2 0x21601c806f0d86 0xdec3a78413048d) (w 0x4e419183d10b92 0x68c23480fa811b 0xb9428087890e9e 0xf0c2d6806b0822)) (q (w 0xc8c09c808d0712 0x1c2046c48900f2 0xcac35e82a30e72 0x135c37283ff0d32) (w 0x1c6194805909b2 0x8842e1808d0b1d 0x1c409484d102a6 0x1bc00b845708ba)))) (q (q (q (w 0x1c603c88630146 0x1c41f783f30915 0xf2430240718652 0xecc305407180e2) (w 0x1c600b845700e2 0xcc403a85250c15 0x21400b845d00e2 0xb9403540398072)) (q (w 0x18ca038c2790502 0x1d7a042c63506c2 0xe2046c41d075e 0x5a01cc0170dde) (w 0x2dc42840a78dde 0x147c3e6875881c3 0xc426b84df0d82 0x90c1c984fb05b2))) (q (q (w 0x11f43698827049a 0x4b41408479005a 0x16430286110c2e 0xb605380790072) (w 0x136426b86e50e65 0x145c108817e81f7 0x1b043ac829f0326 0x152c290861305da)) (q (w 0x1c1418a85550a9a 0xff407d803105b2 0xf940b184490936 0xbe4204841306ee) (w 0xa04123861108fa 0x9cc3f983ed025a 0xda401684890b42 0x115c05b805908ba))))) (q (q (q (q (w 0xe41db806f002e 0x76c053807901de 0x1c02016c3c90072 0x58c178809b038a) (w 0xeb41d784b7048e 0x4b4070860b06a2 0x9e41db806f0c0a 0x29c03c83c9005a)) (q (w 0xa5401c80670822 0x13a016c0a7005a 0x153429583bd0716 0xc54189803301b2) (w 0x14e4324883f0dca 0x29c26680590aca 0xb42e1861100f2 0x1ad4016c3c90072))) (q (q (w 0x12d2018c6e500f2 0x143201cc4550342 0x1ec01884d90136 0xb403a80390c66) (w 0x1ec403c403180f2 0xd84297860d005a 0x1a8431a40398062 0xc41b087b1009f)) (q (w 0xe603c802d0072 0xcc2bf87a903f9 0x1834297804e80df 0xb403c803106c2) (w 0xb406b8078809f 0xe1c03340a7809e 0x13c40c803106c2 0x1ac23f8455093a)))) (q (q (q (w 0x9c412a404f8072 0x129422a849d009e 0xe4035808d08fe 0xc6053845d0062) (w 0x1ec018823f0261 0x1ba018c02d00f2 0x12840cc403980ee 0xc60188534809f)) (q (w 0x1e409182f30059 0x166c113821680df 0x1e401780350c2e 0x18f40aa86490062) (w 0x11c428486e30e12 0x1cc01881e900de 0xcfa01ac02d00f2 0x254284872f00e6))) (q (q (w 0xcc403c802d03d2 0x1aa01ac031006a 0x20c4064406f854e 0x2360c08167039e) (w 0xb204ac1090fc5 0x13a053c079050e 0x67c262826b064e 0x1e7c12383a70592)) (q (w 0xb403d813b0f42 0x18342e1836100f2 0x3260ef87f6809f 0x165c08987ad0159) (w 0x9640d0843b0192 0x89c214808d0b9e 0xb40fb804f018a 0x1c3c098404f80f2)))))) (q (q (q (q (q (w 0x1e40fb85c70496 0x92c13d40ad805a 0x20d41e740c583d2 0x31626280c50d6e) (w 0x10f406283890611 0x1e422e87570876 0xcc40568361005a 0xd8405e804f0062)) (q (w 0x92c1428078815b 0xc4198802d0c6a 0xd4053804f015a 0x2340f08606809f) (w 0x17ac0fb860b044e 0x13c01680350b9a 0x1034253806a806b 0xc8c038842b0a02))) (q (q (w 0xcec305842f03c6 0x137c39787ed0b2a 0x1a5428185090d82 0x18cc125807900f6) (w 0x13c330802d006a 0x9fc24840358062 0xc94113817280e3 0x9b43a7860b0606)) (q (w 0x19c208835f0062 0x13c01a865b076a 0xc4330802d00de 0x13c03c80350cb6) (w 0x13e0858344806b 0x1ac01685e50069 0x6840b6814a80cf 0x10ec208835f0062)))) (q (q (q (w 0x1de41a582c3096e 0xb9413c86f10a26 0x11243d58389005a 0x1e401a80a302d6) (w 0x694012406b80ce 0x10941e28303064a 0x1d74152842b05e2 0x6f4035822d0eea)) (q (w 0x1de41a582c3096e 0x9e41c486f10a26 0x104422482e50f56 0x2dc0b5815706be) (w 0x28c018802d03ee 0x1e401a8067094a 0x643de8020804b 0x5a010c3a90872))) (q (q (w 0xa04248402d8442 0xd613280168063 0x941b0802102b1 0x87434e406788b6) (w 0x45c1cb830480d7 0x14021406f88f2 0x10e3188016800b 0xce01980770175)) (q (w 0x1de158825b0559 0x1cea03cc10f0581 0x15e4259408d863e 0x22400b40a78832) (w 0xb8c1d682d08113 0x2f60f88016815b 0x672062c21b002d 0x56c00b40c98602))))) (q (q (q (q (w 0x366111801681af 0x5a070c209002d 0x95c00b40ef840e 0x3f6131801681f7) (w 0x5a082c20b002d 0x20c00b410f8406 0x22e04580168107 0x5a091c457002d)) (q (w 0x57400b41318432 0x54e0fb82768297 0x5a0aac1ef002d 0x1b3400b415784e6) (w 0x56e12e801682b3 0x5a0aec269002d 0x62c00b416384be 0x5ae3a1801682cb))) (q (q (w 0x5a0b6c4db002d 0x1c5c00b416f860e 0x5fe279801682e7 0x5a0c0c685002d) (w 0x11ec00b418b856a 0x65633780168327 0x1e8a0ccc297002d 0x1e2c00b419f83ee)) (q (w 0x68e27480168343 0x5a0d5c56b002d 0x20dc00b41ad8e06 0x2d605a80168363) (w 0x5a0dec3b1002d 0x1cdc00b41c5840a 0x77e240801683b7 0x5a0f6c553002d)))) (q (q (q (w 0xc3400b41ef88d6 0x7de106801683e3 0x5a090c121002d 0x1e1400b41f984ce) (w 0x5de0bb801683f7 0x2b200bc06b002d 0x2ac038406b86c6 0x2b6169865e80e3)) (q (w 0x1a7a0ffc2270c15 0x121c04d828d0216 0x1c2c101c0b70b9a 0x25401783ea840b) (w 0x144c26f807b0176 0x182c0f0809b069a 0x1c2c0ff85eb040a 0x7fc0cd8202812b))) (q (q (w 0x198a0cdc5190bd6 0x7fc2f5819b065e 0x7fe09e81868337 0x118c24283ad0961) (w 0x81603a835c8407 0x38621b844701c1 0xea40ce82ef1089 0x1e7439583d4833b)) (q (w 0x36407081fa840f 0x386012865c81b3 0x55420542098cbe 0x83605e80ee8417) (w 0x18e2108c08901a9 0xe3c31742138886 0x1fb210bc6c10d32 0x2c4065421980f6)))))))) (q (q (q (q (q (q (q (w 0x5d406d4037806e 0x36e2258355079a 0x9820bac6ed01c9 0x94307421b814e) (w 0xdfc392421d8c2a 0x88e03a82088443 0x87204ac0950335 0x54111419b844a)) (q (w 0x16e401285b2844b 0xe0c2b64229844a 0x42c08985d30b32 0x1baa116c7ad0212) (w 0x1dbc13c860900f6 0x3b41d3822d0d02 0x252116c22903d2 0x1d410e82270bda))) (q (q (w 0x1df204ac229045a 0x69a114c56f004a 0x12d407682270d8e 0xe8c2b741a78412) (w 0x16640a48557045b 0x1eb408581130ba6 0x69c00a85b9012a 0xea4347876e8227)) (q (w 0x8e408986808473 0x17e404a872b00ca 0x11541e34065834e 0x1960d38065012b) (w 0x11041d384c501b5 0x2cc00d40db8896 0x2400982e9057a 0x112c06d840303ce)))) (q (q (q (w 0x74c0b9849f0882 0x6e0058065044a 0x6c03281ed0469 0xba4059864c81b7) (w 0x2600780090026 0x23c0a8814d0209 0x11dc215401385c2 0x125407983548167)) (q (w 0x4c4154867d0882 0x1c440e980ef020a 0x5b205ec0bd0666 0x74c1ac80b30552) (w 0x2cc0f0842a8167 0xccc05e806108ee 0x243ce831900ca 0x2c00d837f01b6))) (q (q (w 0x4c433e4061844a 0xb2c06080ef020a 0x1840478013097e 0xe0c032871103a6) (w 0x6c1bf80db0012 0x482009c2250016 0x52c08740618552 0x184215408f8262)) (q (w 0x4c003800508ee 0x36c00483190f3a 0xdfc0058065044a 0x130c0bc40058036) (w 0x10c22980b50082 0xa42268483037a 0x5041e581ab02e6 0x7140d181310276))))) (q (q (q (q (w 0x19438881d30536 0x1610e8005044a 0x1d400280e101d9 0x2635f821c800b) (w 0x45c04d828d0d3d 0x1b043fa876c8027 0x201a00dc28b0d36 0x1a9434640298a16)) (q (w 0x4fc07840418dca 0x604334404386c6 0x1960bd821c80c3 0x872059c0610411) (w 0x82404580b30086 0x64c0f686508087 0x1841b180c5027e 0x13ea021c2090086))) (q (q (w 0x3ba030c3a1073a 0x87205ac43b089e 0xbd43db40bd83c2 0x3060e184cf07aa) (w 0x1c6206dc1d50565 0x6340af8165032a 0x9c00180db02ba 0xe8c1d3800f0182)) (q (w 0x2c4069803b0046 0x314006813f06c6 0xe10480430166 0x3e21e845101dd) (w 0x2dc0ef8133030d 0x7e41cb853a8047 0x2ce22f818a8087 0xfc01b805300b9)))) (q (q (q (w 0xc4418b8599084e 0x160c020877707fa 0x4cc0fb81ef0d46 0x17e40f080c50112) (w 0x11e40a340378166 0x10bc18b86ce8083 0x4f40218599072e 0x2dc0f781f70212)) (q (w 0x10406281e10bf2 0x2cc34080370ba6 0x174a01bc0030412 0x20c1064041828e) (w 0x2bc05886508087 0xde01b821c80a7 0x6042fc80fd0671 0x12bc0ee82f080bb))) (q (q (w 0x1740f588090bf2 0x3f407d81c30d1e 0xdc0c085f908c6 0x23c10e405d8412) (w 0xa3c1b7815e811f 0x2ce0bf80e90306 0x1944060c0090ce1 0x2d409983ad0166)) (q (w 0x31c062808f03b6 0x3860c085f9030e 0xce406bc0d70439 0x61c06381db01c2) (w 0xdc02e81810bf2 0x1aa42a640e18412 0x194416b80b281d3 0x23c0c0802300a6)))))) (q (q (q (q (q (w 0x20c328402383b6 0x8e0c080230116 0xe2419380e90775 0x19c2047c35706b6) (w 0x118c18b808f059a 0x2c40ff85990212 0xc02e80e10046 0xdc0c085f9030e)) (q (w 0x3c1ad40038412 0x2c400180d1004e 0x118c02e80e10046 0xe0628209006e) (w 0x82410f80b50181 0x8e0f58142801f 0x9e21c844d01dd 0x1a3c0c681bb0555))) (q (q (w 0x1f4276804c806f 0x2ac3e8878f0a8e 0xdc155818f04f2 0x1361c8867703ba) (w 0x9b41b8830b0add 0xa3c11e87c50966 0x16642e9804d0306 0x19a40c381ff0266)) (q (w 0xc1a080590312 0x6640628027035a 0xda026c1db029a 0x31401381ad01ae) (w 0x1340aa81db029a 0xde1698002804f 0x82c0b7404d804e 0x76c062804d809a)))) (q (q (q (w 0x1f6363800280bb 0x19a434084790081 0x9e02e8133004e 0xc013807503dd) (w 0x9e06281ad0316 0x76c013813f0099 0x15a406c4027818a 0x3f4062836701aa)) (q (w 0x2b2020c13f004e 0x10409f85f9030e 0xda020c0030682 0x17e40d0403781ce) (w 0x4fc02080e7006e 0x4f41c8868a806f 0x31400182b10212 0x17e40e1868f03aa))) (q (q (w 0xdc01380fd0cd2 0x1360ea81c28083 0x9b424283d7032d 0x116c42784191012) (w 0x74c0018341009a 0x17cc34781c3006e 0x9c07e8041004a 0x173c08685968083)) (q (w 0x214c2ea404d8236 0xd42a183290cda 0xdc01381d303de 0x872013c0030082) (w 0x61c16940378076 0xee2fc8003027e 0x1a6401d87d10cd1 0x9c03686bd0a66))))) (q (q (q (q (w 0x31c00b40038006 0x1f42f8867503f6 0x9c00180250be6 0x199200bc8230007) (w 0x5e012801701ce 0x5c2e882910439 0x19d200bc0250be6 0x15dc00b8027804a)) (q (w 0x82200bc00303d2 0x1eaa00bc017057e 0xee1d780910892 0x322020c68f055d) (w 0x132c2c1405d86c6 0xc3a03ec06d0d46 0x942a4408f8826 0xb9c11440b18bf2))) (q (q (w 0x2c605882e105ba 0x1ffa054c4550151 0xd8c0ce40b388aa 0x1ae231806a8183) (w 0x1b62062c1150fb9 0x6fc02540c787e2 0x8623180208097 0x872064c22b0439)) (q (w 0x76410e40d183ae 0x3660e7821c81ab 0x872070c2270439 0x78c10e40e78262) (w 0x3be0e8821c81d3 0x87201fc03f0439 0x52c10e403d807a 0x3ce0b3821c81e3)))) (q (q (q (w 0x87207dc1690439 0x5c410e402d805a 0x4160bc821c81fb 0x54a086c19b0859) (w 0x32423a41138466 0x45612585748193 0x46e2eb87cd0399 0x48607481390f7d)) (q (w 0x39c1554131808a 0x51e1cb886e8287 0x942d980170c6d 0x35606a8064802f) (w 0x1cbc285857b0861 0xe9c116414b8a7a 0xc408481b8829b 0xac09780190126))) (q (q (w 0x48c05487670712 0x117c01283c7087a 0x37c0f9401986c2 0x22c078810e8057) (w 0x22e01286648063 0x24e05e819b0e8d 0x12640b182ef014d 0x1c4423f84030c82)) (q (w 0xa4c37e8400814f 0x2a623183ad06fa 0x8a206fc0f30f95 0x6da078c37f06f2) (w 0x4be20885010f12 0xaca0a8c14102ed 0x1ab20a9c19b027e 0x1ac11441558336))))))) (q (q (q (q (q (q (w 0x8a202ec0c100ba 0x1404178806b8632 0x30620883a5017a 0x57415984f50385) (w 0x2c20aec0e7017a 0x8a201bc037007a 0x4cc3a8415f8806 0x35606b80d482cb)) (q (w 0x2c20b3c1350421 0x1e0088007001a 0x4ec15880d90635 0x24418f8228801b) (w 0xea43d58449025e 0xec1144011874a 0x8a201dc4110406 0x2460f280a70406))) (q (q (w 0x29e07780f30209 0x2f420882f10075 0x84c06f82ea8077 0x36600384110fb6) (w 0x5d2008c0070021 0x3ce28e851f0402 0x5a614f86e70a35 0x1aec05983ad02bd)) (q (w 0x322059c00703ca 0xa743d340c986ca 0x4e4074814d0092 0x1ec10c85990aae) (w 0xb24047415f8b72 0x1f6437e822900a2 0x37c0048557031a 0x19c40a6840508ca)))) (q (q (q (w 0x8fc1108107093e 0x16e40af84d90dce 0xc7c0a64051800e 0x8a2047c207079e) (w 0x236046800b017e 0x14a05fc0e108e9 0x4c334403d807a 0x1a042dc85d300e6)) (q (w 0x1e42070c6710076 0x4c34f868104f2 0x1ec0a4809b022e 0x4e2dc866901c2) (w 0x16643f083170f65 0x91412884f68293 0x15c08083ba82bf 0x166408b87e1062e))) (q (q (w 0x4dc25e84ff0396 0x9e414484d50aaa 0x91412884dd09c2 0xd1405c869f047e) (w 0x26c08b829b0cee 0x38433485b900f6 0x1f4a009c0130cfe 0xef40b486810712)) (q (w 0x924210812d030a 0x18ec2e9820f0cfe 0x15e33485b90026 0x100c39383210435) (w 0x79423f80a90ade 0x19fc3d8868108c6 0x4b403d820f0292 0x15c00386690c76))))) (q (q (q (q (w 0x1be2009c5b90026 0x7d202bc5990fc2 0x1c34740a980f6 0x386003818c8173) (w 0x1d4a080c00702b5 0x1c0b14137800e 0x56e00386068293 0x5820b1c0070fb1)) (q (w 0x1c0fb4161800e 0x1de003807682d3 0x32020c0070081 0x1c086400d800e) (w 0x576003815c821b 0x542097c007025d 0x1c0484151800e 0x18ec00284d2800f))) (q (q (w 0x57a048c1e90026 0x25c04f81fd0982 0x184c270850b0036 0x7a419f853d0a66) (w 0x19dc23c807b0cb2 0x48200dc2790c9e 0x26c02380bb005e 0x1a0402080a900ae)) (q (w 0x196411f82af0036 0x19fc048813b00f6 0x18ec05e8013000a 0x83c33f401b8b72) (w 0x1594014853c8083 0x6c014c5d30b72 0x1ee23c842280af 0x6c009838300a1)))) (q (q (q (w 0x16e400d804100ae 0x6e3b2867e8027 0x10603f83170df5 0x3f409b801f0095) (w 0x53c03b82b30196 0x7e05e813d007e 0x3f409b801d00b5 0x53c03b82b300a6)) (q (w 0x2f409e803f003e 0x1341cb8040803b 0x19a42e9801d0b32 0xec34080130d92) (w 0xec340801b0c76 0x19c4334863b0ba6 0x7614c81128037 0x1b2405e82b102a6))) (q (q (w 0x174a00fc13f002a 0x174340847907c6 0x4c00d80150cfe 0xec00f40158c76) (w 0x4c31d801b002a 0x6e0928806802b 0x562e9801500fe 0x34c0678081006d)) (q (w 0x14c01b8164803f 0x14a00fc01f015e 0xfc02f80cb008a 0x1ddc18883170b32) (w 0x19fc05e813300fa 0xde00980150126 0x4c00a8133003d 0xdc0868680803f)))))) (q (q (q (q (q (w 0x4c05b86f3017a 0x3aa01bc63b002a 0x1a04020c11d072e 0x204428d4045806e) (w 0x92c08e827f053e 0x2dc379801e8097 0x18a00fc63b0026 0x92c03d404d86c6)) (q (w 0x1343e7808f0cfe 0xd8c066806d010e 0x1460098015026a 0x14202bc383011d) (w 0x166401f813100a6 0x19fc00f81150232 0x4c1b1813500ae 0xbc2009c681002a))) (q (q (w 0x195c011872702c2 0x12c33f401f8822 0xdc00a8045003e 0x4a00ac6710cd2) (w 0x4e00a86710022 0x9400b87b10ce9 0xd8433240158026 0x8e01280bf003f)) (q (w 0x4c00a80250c6e 0xde1438016802b 0x21431a80211019 0xd0400a80370046) (w 0x19d200ac013004a 0x3da010c025028e 0x7e0108025003e 0x8400f820f0661)))) (q (q (q (w 0x15cc3608018803f 0x14a416d824b0ab2 0x16f402085b106c2 0x54009845f003e) (w 0x7e35080148033 0x167a010c04b0b75 0x2cc2ff819f0036 0x16c200dc02103ca)) (q (w 0x6400f801b00ce 0x4c0648013002a 0x56039804e8027 0x66095854f102d) (w 0x1a7c15b8099035d 0x6e1c88117013a 0x85428986ed0775 0xe400d800109de))) (q (q (w 0x28434085010622 0x27432781e9054e 0x19fc1c885b9022e 0x2f4009865f00ea) (w 0x52000c6710c76 0x6d406e401584a6 0x138c2ad840f02fa 0xe6c11784ad014a)) (q (w 0x13ac3bc85890066 0x158c289861309ae 0x54146834d058a 0xe7c23c809d0732) (w 0x197c33880c10d02 0x1433f85b90026 0x631d80010cd2 0x4c32f839107bd))))) (q (q (q (q (w 0x16e40008669025a 0x6e076867e802b 0xa4000401f8026 0x16e41ba85da8043) (w 0x8e009865f0002 0x197a012c36b07a5 0x92c2dc801307c2 0x92000c001003e)) (q (w 0x8409c80490756 0xc8c07480010d02 0x54011802f0fc2 0x31a000c5b90026) (w 0xae40d982fd0ef6 0x1b0410b86ed0696 0x164c2b9857b0d32 0x197c340838f0c9e))) (q (q (w 0xd4c03240158026 0x8633880bd0822 0x19c421784110481 0x152c3528699068e) (w 0x166418b83bb0a9a 0x44400a8021007e 0xe4405e84890002 0x43200ac0130cbe)) (q (w 0x212c3404021817a 0x197c00a85d30042 0x436480010026 0x2b200ac01f0c76) (w 0x2ac00a40238026 0x174a00ac0130cbe 0x8c00f82530042 0x5600a863b0002)))) (q (q (q (w 0x4c32f80710035 0x5600a811d002a 0x3400dc0d10171 0x55200fc2d3021a) (w 0x2f40a98005003a 0x18ec00a86690002 0x740608670803b 0x7c31d80150cd2)) (q (w 0x4c32f863b0d92 0x600a86690002 0x400985110cbd 0x5611186608003) (w 0x2fa00ec0130411 0x3fc00e401f86d2 0xb3c1ee814a803b 0x400b824b066e))) (q (q (w 0x7410482050652 0xc7c03540018026 0x5e00081508027 0x42d780030c65) (w 0x1a6c0d484fa803b 0xa8426b819104fa 0x9fc07280f30e5a 0xef417b82fb0136)) (q (w 0x1392010c12d0e0a 0x4087402381e6 0xa60008082804b 0x1c42019c0010245) (w 0x40e940378002 0x10600081568073 0x402022c00102b1 0x40a4404b8002))))))))) (q (q (q (q (q (q (w 0x146000817e809f 0x6c202bc00102d5 0x40f6405b8002 0x17e00081f080bb) (w 0x222031c00102d1 0x401a40658002 0xb6000802c806b 0x87a001c0010005)) (q (w 0x407340678002 0x10e000804280d7 0x3a038c0010169 0x406b400f8002) (w 0xc6000803080e7 0x59a03ac0010285 0x406a40778002 0x1f6000815c80f7))) (q (q (w 0x174a000c001000d 0xcc433f400780f2 0x16e402e85a880f3 0x18dc02e867080ff) (w 0x1dc01e80ce80bb 0x19c1b18065026a 0x3400d82b2807b 0x2c2006c0350276)) (q (w 0x16c01880710012 0x2603280670082 0x2400dc0f500bd 0x30a004c6710b72) (w 0x174c093805b872e 0x2633482810012 0x18ec00481470cd1 0x8dc03980e08013)))) (q (q (q (w 0x2c40148051004a 0x2432f40298062 0xe405e80748013 0xc03785b88073) (w 0x146004867f0cd2 0x18c13c810900b5 0x2403586690072 0x6c2d4400980a2)) (q (w 0xa34061401b8192 0xe5c004801b022e 0x18cc07a80148037 0xb432540158036) (w 0x2200dc0090066 0xcf200ac0150116 0xb400a822308be 0xc00f40158012))) (q (q (w 0x1b1c00d8009002a 0x8a402680b08013 0xdc11080310086 0x2e1b1800b00ce) (w 0x3c424b83190835 0x5140a64015809e 0x13c0778015011a 0x17c1b180950016)) (q (w 0xf4003400b8012 0x2403383350012 0xcc1e340078016 0x82400385b90017) (w 0x32431d40078012 0x1c00e807f0006 0x36c0ad40078012 0x2f4035813b006a))))) (q (q (q (q (w 0x110406f8670802b 0x10402b8163020e 0x1e404a80450706 0x10cc19d401b876e) (w 0x136426b86e50d36 0x6c2e986e105aa 0x1e404a80b70136 0x1e4002863b076e)) (q (w 0x11400483c7076e 0x241db80790446 0x38c07c4005800e 0x104c02580e10452) (w 0x6940238427082a 0x3a419181210092 0x1b0408d401b8272 0x70426c84d70d4a))) (q (q (w 0x7604d847900d2 0x6943e78413084d 0x7401781210036 0x2dc37086448037) (w 0xffc0308770803b 0x70426c84d7038e 0x19dc2cc87e10252 0x6a00fc09b0c9e)) (q (w 0x7c02a832301d2 0x12243e3867100da 0x40c14680090cee 0xa742ba824d0136) (w 0x18ec0038005016e 0xb0200ac009002a 0x1f8400e401b8216 0x17403e8141003b)))) (q (q (q (w 0x6c31d810b0912 0x1c00a80090ba6 0x824004800b000a 0xc2dc40058d8e) (w 0x19c2dc40038c76 0xac0704007805a 0x2c403980df0666 0xc4012807100a6)) (q (w 0x197c3408461001e 0x142dc8065000e 0xfc36d85988013 0x12c13780a70a9a) (w 0x16e40038009047e 0x118420880010cfe 0x1a0432f80110cd2 0xa2004c0050ce2))) (q (q (w 0x38406c80fb0466 0x3a4053807b020a 0xef42cc8389007e 0x49c137854d0db6) (w 0x19fc00485d3049e 0x4420886690002 0x197c340867108c2 0x1e00285b9000e)) (q (w 0xa0c13e81c90461 0x137c270851f0aaa 0x64094838d072a 0x732004c09b025a) (w 0x155406286130352 0x3cc0048243049a 0x16404d80230042 0x19a4003867f0cee)))))) (q (q (q (w 0x118420880010022 0x14340865f0ce2 0x1eea003c6d50003 0x4bc05587ab0712) (w 0x1a0433883a50026 0x1400080070cd2 0x1cc400280270003 0x6000802d0066)) (q (w 0xcc3988005004d 0x143404007805a 0x18ec01d8670800b 0x16da004c0050002) (w 0xca419b85330d32 0x2432f80a30cd2 0x72004c0010006 0xc00b8599023e))) (q (w 0x1ac004800d0ba6 0x1c00280010c76 0x0 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1.H3 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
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
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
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
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h15 h27 h28 h36 h42 h44 h46 h50 h52 h58 h59 h64 h91 h100 h106 h114 h120 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
  have u34 := (R u50 (R u42 (R u36 Z1726 36) 42) 50)
  have u37 := Z1871
  have u101 := Z1872
  have u116 := (R u52 Z2647 52)
  have u51 := (R u52 (R u50 (R u36 Z2650 36) 50) 52)
  have u56 := (R u52 (R u50 (R u36 Z2659 36) 50) 52)
  have u60 := (R u52 (R u50 (R u36 Z2661 36) 50) 52)
  have u20 := (R u52 (R u50 (R u36 Z2663 36) 50) 52)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2722816 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1315,(R u50 Z2771 50),Z4016⟩,⟨Z486,(R u27 Z1560 27),(R u121 Z3137 121),(R Z4166 u60 60)⟩,⟨(R u15 Z744 15),(R u101 Z1985 101),Z3547,(R u15 Z744 15)⟩,⟨(R u85 Z1060 85),Z2370,Z3881,(R u85 Z1060 85)⟩⟩,⟨⟨(R u1 Z102 1),Z1435,(R u120 Z2889 120),Z4040⟩,⟨Z521,(R (R Z1631 u28 28) u64 64),(R Z3210 u128 128),Z521⟩,⟨Z789,(R u120 Z2053 120),Z3619,Z789⟩,⟨(R u85 Z1109 85),(R u15 Z2402 15),Z3920,(R u85 Z1109 85)⟩⟩,⟨⟨(R Z189 u100 100),Z1501,(R u121 Z2935 121),Z4083⟩,⟨Z593,(R u101 (R u65 Z1704 65) 101),Z3321,Z593⟩,⟨Z823,Z2170,Z3718,Z823⟩,⟨(R u85 Z1170 85),(R (R (R Z2461 u44 44) u46 46) u64 64),Z3942,(R u85 Z1170 85)⟩⟩,⟨⟨(R u65 Z434 65),Z1536,(R u121 Z3036 121),Z4131⟩,⟨Z651,(R u101 Z1894 101),Z3439,Z651⟩,⟨(R Z934 u114 114),Z2255,Z3830,(R Z934 u114 114)⟩,⟨(R u120 Z1226 120),Z2636,Z3988,(R u120 Z1226 120)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1338,Z2799,(R Z4021 u20 20)⟩,⟨Z497,(R u27 (R u15 Z1570 15) 27),Z3158,Z497⟩,⟨Z777,(R u101 Z1996 101),Z3569,Z777⟩,⟨(R u85 Z1068 85),Z2382,Z3886,(R u85 Z1068 85)⟩⟩,⟨⟨(R u65 Z126 65),Z1439,(R (R u120 Z2909 120) u128 128),(R Z4047 u60 60)⟩,⟨(R u15 Z530 15),Z1649,(R (R Z3234 u59 59) u64 64),(R u15 Z530 15)⟩,⟨Z794,(R u57 (R u42 Z2067 42) 57),Z3663,Z794⟩,⟨(R u21 Z1130 21),Z2414,Z3925,(R u21 Z1130 21)⟩⟩,⟨⟨Z288,Z1512,(R u121 Z2939 121),(R Z4090 u51 51)⟩,⟨Z606,Z1808,Z3328,Z606⟩,⟨(R u21 (R u1 Z847 1) 21),(R (R Z2194 u44 44) u59 59),Z3756,(R u21 (R u1 Z847 1) 21)⟩,⟨Z1196,Z2472,Z3947,Z1196⟩⟩,⟨⟨(R u65 Z450 65),Z1540,Z3094,(R Z4138 u60 60)⟩,⟨(R (R Z668 u69 69) u79 79),(R u101 (R Z1904 u69 69) 101),Z3463,(R (R Z668 u69 69) u79 79)⟩,⟨Z972,(R (R Z2271 u100 100) u106 106),Z3841,Z972⟩,⟨(R u57 (R u27 Z1239 27) 57),(R Z2643 u116 116),Z3997,(R u57 (R u27 Z1239 27) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R u27 Z1363 27) u28 28) u59 59),(R u120 Z2837 120),(R Z4028 u20 20)⟩,⟨(R Z510 u106 106),Z1588,(R (R Z3183 u46 46) u58 58),(R Z510 u106 106)⟩,⟨(R u15 Z781 15),Z2011,Z3575,(R u15 Z781 15)⟩,⟨(R u21 Z1078 21),(R u15 Z2389 15),Z3901,(R u21 Z1078 21)⟩⟩,⟨⟨(R u36 Z150 36),(R u21 Z1452 21),(R u57 Z2925 57),Z4066⟩,⟨Z547,(R Z1657 u128 128),(R Z3258 u128 128),Z547⟩,⟨Z814,(R u121 Z2102 121),Z3672,Z814⟩,⟨(R u21 Z1142 21),(R Z2430 u79 79),Z3931,(R u21 Z1142 21)⟩⟩,⟨⟨(R (R Z347 u69 69) u79 79),Z1518,(R u121 Z2944 121),(R Z4098 u60 60)⟩,⟨Z615,(R Z1814 u100 100),Z3339,Z615⟩,⟨(R u85 (R u65 Z873 65) 85),Z2201,Z3762,(R u85 (R u65 Z873 65) 85)⟩,⟨(R u120 Z1215 120),(R Z2485 u128 128),(R Z3954 u51 51),(R u120 Z1215 120)⟩⟩,⟨⟨(R u42 Z463 42),Z1544,(R Z3102 u116 116),(R (R Z4151 u51 51) u60 60)⟩,⟨(R Z694 u46 46),(R u101 Z1934 101),Z3505,(R Z694 u46 46)⟩,⟨Z1036,(R u101 Z2317 101),Z3868,Z1036⟩,⟨(R u121 Z1271 121),(R u37 (R u21 Z2716 21) 37),(R Z4003 u51 51),(R u121 Z1271 121)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1431,(R u120 Z2841 120),(R Z4033 u20 20)⟩,⟨Z516,(R (R Z1605 u79 79) u91 91),(R Z3205 u128 128),Z516⟩,⟨(R u15 Z785 15),(R u120 Z2045 120),Z3614,(R u15 Z785 15)⟩,⟨(R u85 Z1104 85),Z2394,(R Z3915 u60 60),(R u85 Z1104 85)⟩⟩,⟨⟨Z173,(R u85 Z1490 85),(R u121 Z2931 121),Z4074⟩,⟨(R (R Z588 u28 28) u44 44),(R u37 (R u1 Z1677 1) 37),(R Z3262 u128 128),(R (R Z588 u28 28) u44 44)⟩,⟨Z818,(R (R (R (R u42 Z2140 42) u44 44) u46 46) u58 58),Z3712,Z818⟩,⟨(R u85 Z1157 85),(R (R (R Z2456 u44 44) u46 46) u64 64),(R Z3937 u60 60),(R u85 Z1157 85)⟩⟩,⟨⟨Z397,Z1529,(R u121 Z2979 121),Z4102⟩,⟨(R u15 Z619 15),(R u37 (R Z1888 u5 5) 37),Z3433,(R u15 Z619 15)⟩,⟨(R u50 Z903 50),Z2219,Z3820,(R u50 Z903 50)⟩,⟨(R u120 Z1221 120),(R u52 (R u50 Z2542 50) 52),(R Z3982 u20 20),(R u120 Z1221 120)⟩⟩,⟨⟨(R u42 Z474 42),Z1553,(R u57 Z3106 57),(R Z4157 u60 60)⟩,⟨Z720,Z1958,Z3522,Z720⟩,⟨(R Z1040 u116 116),Z2358,Z3876,(R Z1040 u116 116)⟩,⟨(R (R Z1310 u28 28) u58 58),(R u101 (R u85 Z2745 85) 101),(R Z4012 u60 60),(R (R Z1310 u28 28) u58 58)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1335,(R u120 Z2793 120),(R Z4017 u20 20)⟩,⟨Z488,(R u15 Z1561 15),(R u121 Z3138 121),Z4167⟩,⟨(R u15 Z747 15),(R u101 Z1986 101),Z3563,(R u15 Z747 15)⟩,⟨(R u85 Z1062 85),Z2371,Z3882,(R u85 Z1062 85)⟩⟩,⟨⟨(R u65 Z116 65),Z1436,(R (R u120 (R Z2906 u116 116) 120) u128 128),Z4041⟩,⟨(R u27 Z522 27),(R (R Z1632 u28 28) u64 64),Z3211,(R u27 Z522 27)⟩,⟨Z790,(R u120 Z2057 120),Z3620,Z790⟩,⟨(R u85 Z1111 85),Z2409,Z3921,(R u85 Z1111 85)⟩⟩,⟨⟨(R Z190 u100 100),Z1504,(R u121 Z2936 121),Z4085⟩,⟨Z597,Z1765,Z3322,Z597⟩,⟨(R Z824 u79 79),Z2188,Z3719,(R Z824 u79 79)⟩,⟨(R u85 Z1171 85),Z2462,(R Z3943 u20 20),(R u85 Z1171 85)⟩⟩,⟨⟨(R u65 Z437 65),Z1537,(R u121 Z3037 121),Z4132⟩,⟨Z654,(R u101 Z1895 101),Z3445,Z654⟩,⟨Z936,Z2256,Z3833,Z936⟩,⟨(R u120 Z1227 120),Z2639,Z3989,(R u120 Z1227 120)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1339,(R Z2804 u114 114),(R Z4024 u20 20)⟩,⟨Z499,(R u27 Z1571 27),(R (R (R Z3179 u46 46) u58 58) u64 64),Z499⟩,⟨(R u15 Z778 15),(R u101 Z1998 101),Z3570,(R u15 Z778 15)⟩,⟨(R u85 Z1069 85),Z2385,Z3895,(R u85 Z1069 85)⟩⟩,⟨⟨(R u65 Z129 65),Z1440,(R (R u120 (R Z2910 u116 116) 120) u128 128),Z4048⟩,⟨(R u27 (R u15 Z531 15) 27),(R Z1654 u128 128),(R (R Z3236 u59 59) u64 64),(R u27 (R u15 Z531 15) 27)⟩,⟨Z795,(R u57 (R u42 Z2070 42) 57),Z3665,Z795⟩,⟨(R u21 Z1131 21),Z2416,Z3926,(R u21 Z1131 21)⟩⟩,⟨⟨(R Z298 u69 69),Z1513,(R u121 Z2940 121),Z4091⟩,⟨Z612,Z1809,Z3331,Z612⟩,⟨(R u21 (R u1 Z849 1) 21),(R (R Z2195 u44 44) u59 59),Z3758,(R u21 (R u1 Z849 1) 21)⟩,⟨(R (R Z1204 u20 20) u56 56),Z2474,Z3948,(R (R Z1204 u20 20) u56 56)⟩⟩,⟨⟨Z455,Z1541,(R (R Z3099 u116 116) u128 128),Z4139⟩,⟨(R Z669 u69 69),Z1905,Z3465,(R Z669 u69 69)⟩,⟨(R Z983 u91 91),(R (R Z2273 u100 100) u106 106),Z3854,(R Z983 u91 91)⟩,⟨(R u57 (R u27 Z1248 27) 57),(R Z2644 u116 116),Z3998,(R u57 (R u27 Z1248 27) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R u27 Z1364 27) u28 28) u59 59),(R u120 Z2838 120),(R Z4029 u20 20)⟩,⟨Z512,(R (R Z1600 u79 79) u91 91),(R (R (R Z3184 u46 46) u58 58) u64 64),Z512⟩,⟨(R u15 Z782 15),(R u36 Z2016 36),Z3578,(R u15 Z782 15)⟩,⟨(R u21 Z1079 21),Z2390,Z3904,(R u21 Z1079 21)⟩⟩,⟨⟨(R u36 Z156 36),(R u85 Z1475 85),(R u57 Z2928 57),Z4069⟩,⟨(R (R Z559 u79 79) u91 91),(R Z1658 u128 128),(R Z3259 u128 128),(R (R Z559 u79 79) u91 91)⟩,⟨Z815,(R u121 Z2106 121),Z3707,Z815⟩,⟨(R u21 Z1144 21),(R Z2432 u79 79),(R Z3933 u51 51),(R u21 Z1144 21)⟩⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z1519,(R u121 Z2945 121),Z4099⟩,⟨Z616,(R u52 (R u36 Z1824 36) 52),Z3341,Z616⟩,⟨(R u85 (R u65 Z875 65) 85),Z2214,Z3763,(R u85 (R u65 Z875 65) 85)⟩,⟨Z1216,(R Z2486 u128 128),(R Z3958 u60 60),Z1216⟩⟩,⟨⟨Z471,Z1545,(R (R Z3103 u116 116) u128 128),(R Z4152 u51 51)⟩,⟨Z700,(R u101 Z1935 101),Z3517,Z700⟩,⟨(R Z1037 u116 116),(R u101 Z2320 101),Z3873,(R Z1037 u116 116)⟩,⟨(R u121 Z1280 121),(R u37 (R u21 Z2720 21) 37),(R Z4004 u51 51),(R u121 Z1280 121)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1432,(R u120 Z2842 120),Z4035⟩,⟨(R u27 (R u15 Z518 15) 27),Z1606,(R Z3206 u128 128),(R u27 (R u15 Z518 15) 27)⟩,⟨(R u15 Z786 15),Z2046,Z3615,(R u15 Z786 15)⟩,⟨(R u85 Z1106 85),(R u15 Z2395 15),Z3916,(R u85 Z1106 85)⟩⟩,⟨⟨Z175,(R u85 Z1493 85),(R u121 Z2932 121),(R Z4076 u60 60)⟩,⟨(R (R Z589 u28 28) u44 44),(R u37 (R u1 Z1678 1) 37),Z3263,(R (R Z589 u28 28) u44 44)⟩,⟨Z819,(R (R (R u42 (R Z2141 u34 34) 42) u44 44) u58 58),Z3713,Z819⟩,⟨(R u85 Z1159 85),(R (R Z2457 u44 44) u46 46),Z3938,(R u85 Z1159 85)⟩⟩,⟨⟨Z400,Z1530,(R u121 Z3026 121),Z4124⟩,⟨(R u15 Z621 15),(R u101 Z1889 101),Z3434,(R u15 Z621 15)⟩,⟨Z920,Z2220,Z3821,Z920⟩,⟨Z1222,(R u52 (R u50 Z2545 50) 52),Z3983,Z1222⟩⟩,⟨⟨(R u42 Z475 42),(R u27 Z1554 27),(R u57 Z3112 57),Z4159⟩,⟨Z721,(R u37 Z1960 37),Z3524,Z721⟩,⟨(R Z1041 u116 116),Z2359,Z3878,(R Z1041 u116 116)⟩,⟨(R (R Z1311 u28 28) u58 58),(R u101 (R u85 Z2746 85) 101),Z4013,(R (R Z1311 u28 28) u58 58)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1336,(R u120 Z2794 120),(R Z4019 u20 20)⟩,⟨Z491,Z1562,(R u121 Z3143 121),Z491⟩,⟨(R u15 Z749 15),(R u101 Z1987 101),Z3564,(R u15 Z749 15)⟩,⟨(R u85 Z1064 85),Z2375,Z3883,(R u85 Z1064 85)⟩⟩,⟨⟨(R u65 Z117 65),Z1437,(R (R u120 (R Z2907 u116 116) 120) u128 128),(R Z4043 u51 51)⟩,⟨(R u15 Z525 15),Z1638,(R (R Z3232 u59 59) u64 64),(R u15 Z525 15)⟩,⟨Z792,(R Z2059 u100 100),Z3654,Z792⟩,⟨(R u85 Z1112 85),Z2411,(R Z3922 u20 20),(R u85 Z1112 85)⟩⟩,⟨⟨Z284,Z1507,(R u121 Z2937 121),Z4086⟩,⟨Z600,(R u36 Z1770 36),Z3325,Z600⟩,⟨(R u21 (R u1 Z836 1) 21),(R (R Z2191 u44 44) u59 59),Z3722,(R u21 (R u1 Z836 1) 21)⟩,⟨Z1182,Z2466,Z3944,Z1182⟩⟩,⟨⟨(R u65 Z443 65),Z1538,(R u121 Z3039 121),(R Z4134 u51 51)⟩,⟨(R (R Z665 u69 69) u79 79),(R u101 Z1896 101),Z3454,(R (R Z665 u69 69) u79 79)⟩,⟨(R (R Z959 u20 20) u51 51),Z2259,Z3835,(R (R Z959 u20 20) u51 51)⟩,⟨(R u120 Z1228 120),(R Z2641 u116 116),Z3991,(R u120 Z1228 120)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1340,Z2806,(R Z4025 u20 20)⟩,⟨Z502,(R u27 (R u15 Z1572 15) 27),(R (R Z3180 u58 58) u64 64),Z502⟩,⟨(R u15 Z779 15),(R u101 Z2000 101),Z3572,(R u15 Z779 15)⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u15 Z2386 15),Z3896,(R u85 (R Z1075 u69 69) 85)⟩⟩,⟨⟨(R u65 Z130 65),(R Z1441 u91 91),(R (R u120 (R Z2911 u116 116) 120) u128 128),Z4049⟩,⟨(R u27 Z532 27),(R Z1655 u128 128),(R Z3237 u59 59),(R u27 Z532 27)⟩,⟨Z796,(R u57 Z2076 57),Z3668,Z796⟩,⟨(R u21 Z1133 21),Z2420,Z3927,(R u21 Z1133 21)⟩⟩,⟨⟨(R u15 Z305 15),Z1515,(R u121 Z2941 121),Z4092⟩,⟨Z613,Z1811,Z3333,Z613⟩,⟨(R u85 (R u65 Z862 65) 85),(R Z2196 u59 59),Z3759,(R u85 (R u65 Z862 65) 85)⟩,⟨(R (R Z1205 u20 20) u56 56),(R Z2482 u128 128),Z3951,(R (R Z1205 u20 20) u56 56)⟩⟩,⟨⟨Z459,Z1542,(R (R Z3100 u116 116) u128 128),Z4140⟩,⟨(R (R Z670 u69 69) u79 79),(R (R Z1931 u34 34) u46 46),Z3467,(R (R Z670 u69 69) u79 79)⟩,⟨Z1020,(R u101 Z2304 101),Z3861,Z1020⟩,⟨(R u57 (R u27 Z1251 27) 57),(R Z2645 u116 116),Z3999,(R u57 (R u27 Z1251 27) 57)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R (R u27 Z1365 27) u28 28) u59 59),(R u120 Z2839 120),(R (R Z4031 u20 20) u60 60)⟩,⟨(R u15 Z513 15),(R (R Z1602 u79 79) u91 91),Z3192,(R u15 Z513 15)⟩,⟨(R u15 Z783 15),(R u36 Z2022 36),Z3579,(R u15 Z783 15)⟩,⟨(R u21 Z1085 21),(R u15 Z2391 15),Z3908,(R u21 Z1085 21)⟩⟩,⟨⟨(R u36 Z159 36),(R u85 Z1481 85),(R (R (R u57 Z2929 57) u58 58) u59 59),Z4070⟩,⟨(R (R Z564 u79 79) u91 91),Z1659,(R Z3260 u128 128),(R (R Z564 u79 79) u91 91)⟩,⟨Z816,(R u121 Z2109 121),Z3708,Z816⟩,⟨(R u21 Z1145 21),(R Z2434 u79 79),Z3934,(R u21 Z1145 21)⟩⟩,⟨⟨Z353,Z1525,(R u121 Z2973 121),Z4100⟩,⟨Z617,(R u52 (R u36 Z1828 36) 52),Z3395,Z617⟩,⟨Z883,Z2217,Z3764,Z883⟩,⟨(R u120 Z1217 120),(R Z2487 u128 128),Z3960,(R u120 Z1217 120)⟩⟩,⟨⟨(R u42 Z472 42),Z1546,(R (R Z3104 u116 116) u128 128),(R Z4153 u51 51)⟩,⟨Z701,(R u101 Z1939 101),Z3519,Z701⟩,⟨(R Z1038 u116 116),(R u101 Z2322 101),Z3874,(R Z1038 u116 116)⟩,⟨(R Z1282 u91 91),(R u101 (R u85 Z2736 85) 101),Z4008,(R Z1282 u91 91)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z1433,Z2849,Z4036⟩,⟨(R u15 Z519 15),(R (R Z1628 u28 28) u64 64),(R Z3207 u128 128),(R u15 Z519 15)⟩,⟨(R u15 Z787 15),(R u120 Z2047 120),Z3616,(R u15 Z787 15)⟩,⟨(R u85 Z1107 85),(R u15 Z2398 15),Z3917,(R u85 Z1107 85)⟩⟩,⟨⟨Z181,Z1496,(R u121 Z2933 121),Z4077⟩,⟨(R (R Z590 u28 28) u44 44),(R u101 (R u65 Z1698 65) 101),Z3319,(R (R Z590 u28 28) u44 44)⟩,⟨Z820,(R (R (R u42 (R Z2142 u34 34) 42) u46 46) u58 58),Z3715,Z820⟩,⟨(R u85 Z1166 85),(R (R (R Z2458 u44 44) u46 46) u64 64),Z3939,(R u85 Z1166 85)⟩⟩,⟨⟨Z404,Z1532,(R u121 Z3027 121),(R Z4126 u51 51)⟩,⟨(R Z643 u5 5),(R u101 Z1890 101),Z3436,(R Z643 u5 5)⟩,⟨Z923,Z2221,Z3823,Z923⟩,⟨(R u120 Z1223 120),(R u52 (R u50 Z2554 50) 52),Z3984,(R u120 Z1223 120)⟩⟩,⟨⟨(R u42 Z477 42),(R u15 Z1556 15),(R u57 Z3117 57),Z4161⟩,⟨Z722,(R u37 Z1970 37),Z3525,Z722⟩,⟨(R u21 Z1050 21),Z2365,Z3879,(R u21 Z1050 21)⟩,⟨(R (R Z1312 u28 28) u58 58),Z2753,Z4014,(R (R Z1312 u28 28) u58 58)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1337,(R u120 Z2795 120),(R Z4020 u20 20)⟩,⟨Z496,(R u15 Z1563 15),(R u121 Z3144 121),Z496⟩,⟨(R u15 Z750 15),(R u101 Z1995 101),Z3566,(R u15 Z750 15)⟩,⟨(R u85 Z1066 85),(R Z2377 u106 106),Z3885,(R u85 Z1066 85)⟩⟩,⟨⟨(R u65 Z118 65),Z1438,(R u120 (R Z2908 u116 116) 120),Z4045⟩,⟨(R u27 Z528 27),Z1644,(R (R Z3233 u59 59) u64 64),(R u27 Z528 27)⟩,⟨Z793,Z2064,Z3656,Z793⟩,⟨Z1129,Z2413,Z3923,Z1129⟩⟩,⟨⟨Z287,Z1511,(R u121 Z2938 121),(R Z4089 u51 51)⟩,⟨Z604,(R u36 Z1774 36),Z3327,Z604⟩,⟨(R u21 (R u1 Z842 1) 21),(R (R Z2193 u44 44) u59 59),Z3724,(R u21 (R u1 Z842 1) 21)⟩,⟨Z1190,Z2468,Z3946,Z1190⟩⟩,⟨⟨(R u65 Z449 65),Z1539,Z3088,Z4136⟩,⟨(R (R Z666 u69 69) u79 79),(R u101 Z1898 101),Z3458,(R (R Z666 u69 69) u79 79)⟩,⟨Z969,Z2268,Z3837,Z969⟩,⟨Z1235,(R Z2642 u116 116),Z3992,Z1235⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R u27 Z1362 27) u28 28),(R (R Z2829 u51 51) u56 56),(R (R Z4027 u20 20) u51 51)⟩,⟨(R Z507 u106 106),Z1583,(R (R (R Z3181 u46 46) u58 58) u64 64),(R Z507 u106 106)⟩,⟨(R u15 Z780 15),Z2009,Z3574,(R u15 Z780 15)⟩,⟨Z1076,Z2388,(R Z3900 u20 20),Z1076⟩⟩,⟨⟨Z141,(R u21 Z1449 21),(R u57 Z2924 57),Z4065⟩,⟨Z542,(R Z1656 u128 128),Z3251,Z542⟩,⟨Z797,(R u57 Z2080 57),Z3670,Z797⟩,⟨(R u21 Z1140 21),Z2425,Z3930,(R u21 Z1140 21)⟩⟩,⟨⟨(R u15 Z308 15),Z1516,(R u121 Z2943 121),(R Z4097 u60 60)⟩,⟨Z614,(R Z1813 u100 100),Z3337,Z614⟩,⟨(R u85 (R u65 Z868 65) 85),Z2198,Z3760,(R u85 (R u65 Z868 65) 85)⟩,⟨Z1213,(R Z2484 u128 128),Z3952,Z1213⟩⟩,⟨⟨Z462,Z1543,(R Z3101 u128 128),(R Z4149 u51 51)⟩,⟨Z671,(R u101 Z1933 101),Z3500,Z671⟩,⟨Z1029,(R u101 Z2311 101),Z3866,Z1029⟩,⟨(R u121 Z1268 121),(R u37 (R u21 Z2710 21) 37),Z4000,(R u121 Z1268 121)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R u27 Z1366 27) u28 28) u59 59),(R u120 Z2840 120),(R Z4032 u20 20)⟩,⟨(R u27 Z515 27),(R (R Z1604 u79 79) u91 91),Z3204,(R u27 Z515 27)⟩,⟨(R u15 Z784 15),(R u36 Z2029 36),Z3602,(R u15 Z784 15)⟩,⟨(R u85 Z1103 85),(R u15 Z2392 15),Z3909,(R u85 Z1103 85)⟩⟩,⟨⟨Z172,(R u85 Z1487 85),(R u121 Z2930 121),(R Z4072 u51 51)⟩,⟨Z565,(R u37 (R u1 Z1672 1) 37),(R Z3261 u128 128),Z565⟩,⟨Z817,(R (R (R (R u42 (R Z2138 u34 34) 42) u44 44) u46 46) u58 58),Z3710,Z817⟩,⟨(R u85 Z1156 85),Z2435,Z3935,(R u85 Z1156 85)⟩⟩,⟨⟨Z378,Z1527,(R u121 Z2976 121),Z4101⟩,⟨Z618,(R (R u36 (R Z1840 u34 34) 36) u44 44),Z3432,Z618⟩,⟨(R u50 Z901 50),Z2218,Z3780,(R u50 Z901 50)⟩,⟨Z1219,(R Z2537 u114 114),(R Z3981 u20 20),Z1219⟩⟩,⟨⟨Z473,Z1551,Z3105,(R Z4156 u60 60)⟩,⟨Z707,(R u101 Z1941 101),Z3521,Z707⟩,⟨(R Z1039 u116 116),Z2325,Z3875,(R Z1039 u116 116)⟩,⟨Z1288,(R u101 (R u85 Z2742 85) 101),(R Z4011 u60 60),Z1288⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z1434,Z2850,Z4037⟩,⟨(R u27 Z520 27),(R (R Z1629 u28 28) u64 64),(R Z3208 u128 128),(R u27 Z520 27)⟩,⟨Z788,(R u120 Z2051 120),Z3618,Z788⟩,⟨(R u85 Z1108 85),(R u15 Z2401 15),Z3918,(R u85 Z1108 85)⟩⟩,⟨⟨Z184,Z1500,(R u121 Z2934 121),Z4078⟩,⟨(R (R Z591 u28 28) u44 44),(R u101 (R u65 Z1703 65) 101),Z3320,(R (R Z591 u28 28) u44 44)⟩,⟨Z822,(R (R (R (R u42 (R Z2143 u34 34) 42) u44 44) u46 46) u58 58),Z3716,Z822⟩,⟨(R u85 Z1169 85),(R (R Z2460 u44 44) u64 64),Z3941,(R u85 Z1169 85)⟩⟩,⟨⟨Z405,Z1533,(R u121 Z3028 121),(R Z4130 u60 60)⟩,⟨Z650,(R u101 Z1891 101),Z3437,Z650⟩,⟨(R Z932 u114 114),Z2222,Z3825,(R Z932 u114 114)⟩,⟨Z1225,(R (R u50 (R Z2566 u34 34) 50) u58 58),Z3987,Z1225⟩⟩,⟨⟨(R u42 Z478 42),(R u27 (R u15 Z1559 15) 27),(R u121 Z3132 121),(R Z4165 u60 60)⟩,⟨(R u15 Z734 15),(R u37 Z1972 37),Z3545,(R u15 Z734 15)⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2369,Z3880,(R u21 (R Z1059 u5 5) 21)⟩,⟨(R Z1313 u58 58),(R u50 Z2770 50),Z4015,(R Z1313 u58 58)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
