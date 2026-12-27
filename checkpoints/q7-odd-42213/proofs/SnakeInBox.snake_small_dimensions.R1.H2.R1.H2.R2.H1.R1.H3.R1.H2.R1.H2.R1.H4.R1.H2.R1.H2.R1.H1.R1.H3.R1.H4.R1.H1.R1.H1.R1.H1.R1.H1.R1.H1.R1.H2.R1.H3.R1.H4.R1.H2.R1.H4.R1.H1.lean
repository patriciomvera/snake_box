import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1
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
private def s2715479 : Store4 := (node (node (node (node (node (lf 57349) (lf 7315365933) (lf 1008921229322190992) (lf 9482770506747171569856)) (node (lf 92368641532036) (lf 846777897163456660) (lf 69825498701915) (lf 3244363)) (node (lf 1794203) (lf 17114341567) (lf 131407143297191) (lf 14362001443)) (node (lf 125906229469349) (lf 647245) (lf 1153052362329948336) (lf 15302418532))) (node (node (lf 1089541) (lf 4228243471) (lf 51682885648406) (lf 3293461)) (node (lf 1187857) (lf 1116998273120764072) (lf 15101321423) (lf 3211615)) (node (lf 14966595735) (lf 106115557171377) (lf 8121032745) (lf 17046683683)) (node (lf 10846892702916925472774) (lf 1679437) (lf 2072757) (lf 1736811))) (node (node (lf 2617319431) (lf 35737416572945) (lf 1794139) (lf 3326247)) (node (lf 84672462880915) (lf 35738221977645) (lf 436900847076114464) (lf 3309935)) (node (lf 1297089473536073744) (lf 6778626117) (lf 1958123) (lf 105565196386356)) (node (lf 468400752277356552) (lf 5436465223) (lf 68727664902236) (lf 15772418144))) (node (node (lf 7305658333200028598407) (lf 11879653521) (lf 139103322218715) (lf 3178813)) (node (lf 14429642899) (lf 12685058221) (lf 59930162520101) (lf 15771762704)) (node (lf 1351843) (lf 98531217821735768159698950) (lf 13503516619794991923246) (lf 117660629778496)) (node (lf 876591) (lf 8781650092566125265038) (lf 1153061708313116862) (lf 16644923512)))) (node (node (node (lf 286739) (lf 12684992677) (lf 121510599237829) (lf 3227907)) (node (lf 112709673787525) (lf 104465954029718) (lf 69825364451415) (lf 3178833)) (node (lf 12684845197) (lf 1564847) (lf 1071984270166769830) (lf 15301640227)) (node (lf 125905692565637) (lf 647235) (lf 1007699) (lf 1925187))) (node (node (lf 4630683653) (lf 12819226791) (lf 122060287959238) (lf 3293463)) (node (lf 114908697043081) (lf 8254890043) (lf 17114587355) (lf 3342687)) (node (lf 14966546575) (lf 9445602264933595545760) (lf 15638257833) (lf 11274838056)) (node (lf 15503532199) (lf 6241755205) (lf 2039929) (lf 17047388286))) (node (node (lf 4764917767) (lf 11879702697) (lf 6376087635) (lf 3260715)) (node (lf 1243022085866012676) (lf 11658630518499585720364) (lf 141302345490641) (lf 3219847)) (node (lf 12953329809) (lf 125908377247941) (lf 13429720636300764741676) (lf 117659824472116)) (node (lf 101716168319113) (lf 7449731143) (lf 1153060608667254972) (lf 126459138850916))) (node (node (lf 73735) (lf 3557187603) (lf 123709890928845) (lf 3211583)) (node (lf 14429642887) (lf 69823350956091) (lf 468429893160960036) (lf 11274616867)) (node (lf 24741763391493) (lf 1035945575865442498) (lf 16040911023) (lf 12885778496)) (node (lf 1532077) (lf 53331750412305) (lf 17249067257) (lf 17047576702)))) (node (node (node (lf 1204357) (lf 15906218125) (lf 14564368533) (lf 3318163)) (node (lf 918828891648401540) (lf 12752044182) (lf 12913288357382577635406) (lf 3227987)) (node (lf 990879889287708812) (lf 35738356260913) (lf 7047274597) (lf 876579)) (node (lf 8412490009117514285188) (lf 12175328519692063703106) (lf 679987) (lf 16912449603))) (node (node (lf 13221568645) (lf 16040452239) (lf 122060220711062) (lf 3195173)) (node (lf 7674638256168252850316) (lf 12819341499) (lf 17114587343) (lf 3195245)) (node (lf 999903581619568782) (lf 1597507) (lf 16712016041) (lf 123156577386536)) (node (lf 15503515783) (lf 14832771277) (lf 8389615675) (lf 14362173526))) (node (node (lf 11208302727) (lf 106114751766697) (lf 14967070875) (lf 3211569)) (node (lf 14295408773) (lf 139101174472891) (lf 9445746397716005191840) (lf 105562780467216)) (node (lf 15100813457) (lf 1630279) (lf 15906676909) (lf 12080472116)) (node (lf 8560118009301034123428) (lf 4058707078566841466894) (lf 69826438225983) (lf 138553766936676))) (node (node (lf 2751602697) (lf 33538661834773) (lf 15101305037) (lf 3350935)) (node (lf 2214764553) (lf 12953575611) (lf 61029808365639) (lf 12885426211)) (node (lf 55528088969221) (lf 4765294601) (lf 131407143362735) (lf 139650862661696)) (node (lf 1532067) (lf 12396644407632502292496) (lf 17249050873) (lf 1532067)))) (node (node (node (lf 1597575) (lf 4228259887) (lf 52232641470535) (lf 3178773)) (node (lf 13892722831) (lf 12953526441) (lf 123710025162959) (lf 3244381)) (node (lf 990895282853150860) (lf 35738289143856) (lf 7047274537) (lf 16643981347)) (node (lf 25841275035655) (lf 1794255) (lf 2040021) (lf 14363033686))) (node (node (lf 13221798021) (lf 26941189333009) (lf 136904298930389) (lf 3211559)) (node (lf 1543675923) (lf 1548349) (lf 53332690051105) (lf 3162479)) (node (lf 4362346513) (lf 811075) (lf 909419) (lf 15771959336)) (node (lf 216195324652584968) (lf 14832738445) (lf 68727732019293) (lf 139652339056726))) (node (node (lf 13355835527) (lf 12953460909) (lf 68725987057741) (lf 3326257)) (node (lf 5838659591) (lf 12953559221) (lf 6913040483) (lf 117657408552976)) (node (lf 303139) (lf 5839052807) (lf 9298226494919463764140) (lf 139650057355316)) (node (lf 8560118009301034107016) (lf 16040714439) (lf 69826371108926) (lf 136354877866086))) (node (node (lf 92918464454791) (lf 32988906012692) (lf 16980353229) (lf 3342661)) (node (lf 2147647496) (lf 1581247) (lf 495453140528414790) (lf 1335363)) (node (lf 99517413531813) (lf 43985163288584) (lf 17248886961) (lf 14362894422)) (node (lf 4094042157) (lf 15101206733) (lf 17249018081) (lf 4094042157))))) (node (node (node (node (lf 155653) (lf 11879686309) (lf 6107619411) (lf 3162371)) (node (lf 1207006484530044932) (lf 12819308695) (lf 53332690001999) (lf 3260747)) (node (lf 14698373275) (lf 1564859) (lf 130857454854342) (lf 14362632278)) (node (lf 125905424130181) (lf 630851) (lf 1153052362061512880) (lf 15435874371))) (node (node (lf 1409359877) (lf 7449600047) (lf 47834259308566) (lf 3162391)) (node (lf 44533509529617) (lf 1531963) (lf 17114603743) (lf 3244383)) (node (lf 14966595727) (lf 141300197728441) (lf 15638257893) (lf 17046986878)) (node (lf 10847144907794593103878) (lf 5436448837) (lf 1876181) (lf 1925332))) (node (node (lf 4764803079) (lf 11215841098488869093392) (lf 6376104027) (lf 3162411)) (node (lf 1220629) (lf 68723839311925) (lf 53332622934048) (lf 3342703)) (node (lf 1319057) (lf 5167947781) (lf 1941613) (lf 12080144436)) (node (lf 101716705222823) (lf 6376005711) (lf 68727664902204) (lf 136354475212896))) (node (node (lf 1122313) (lf 12953460881) (lf 15101305051) (lf 3277117)) (node (lf 1237127) (lf 16980091053) (lf 59930162274341) (lf 136349106503696)) (node (lf 1368227) (lf 127008023109831) (lf 13503584176538449985582) (lf 123158187999296)) (node (lf 876603) (lf 1712209) (lf 140203706269886) (lf 16912449643)))) (node (node (node (lf 548883) (lf 11611185293) (lf 14832836821) (lf 3252619)) (node (lf 11611021453) (lf 12752191654) (lf 69825364418639) (lf 3244369)) (node (lf 14832328845) (lf 17114325167) (lf 130857387475110) (lf 15302156388)) (node (lf 125906229436549) (lf 745551) (lf 1007667) (lf 1597547))) (node (node (lf 4630814725) (lf 11745419407) (lf 999917878962077846) (lf 3195163)) (node (lf 6493974569610265067656) (lf 4228341811) (lf 140202699579599) (lf 3162467)) (node (lf 855771900466610318) (lf 9445602264933595480224) (lf 136904835915945) (lf 13087604776)) (node (lf 127004935774343) (lf 7315497029) (lf 1153058409375531192) (lf 123159664394326))) (node (node (lf 4765048839) (lf 106114751783057) (lf 6376087579) (lf 3309867)) (node (lf 12147925139) (lf 11658900736126696767532) (lf 141302345441489) (lf 10939924496)) (node (lf 15100813457) (lf 117111747289221) (lf 13429788191944845393964) (lf 123157382692916)) (node (lf 128105521225897) (lf 5302181903) (lf 2089087) (lf 15301697636))) (node (node (lf 2751537159) (lf 11289668610479358230546) (lf 139103322218709) (lf 3277119)) (node (lf 2214780949) (lf 69823350956079) (lf 486445941139210276) (lf 11275624488)) (node (lf 55528357437477) (lf 963883583311200390) (lf 17114718415) (lf 15772155968)) (node (lf 1925293) (lf 6510223437) (lf 17249067233) (lf 138555109113976)))) (node (node (node (lf 1335429) (lf 8707709976289488437388) (lf 14832804037) (lf 3326211)) (node (lf 9731956871) (lf 12953526453) (lf 123710025195735) (lf 3277139)) (node (lf 990895282853200020) (lf 35738356260897) (lf 57731273498665) (lf 1925155)) (node (lf 8412526037914533249156) (lf 1695949) (lf 67076786634802) (lf 16913031292))) (node (node (lf 11074117765) (lf 8781505959783715618958) (lf 123709622509781) (lf 3227941)) (node (lf 7674638256168252850312) (lf 12685107355) (lf 9371954918371161194702) (lf 3244397)) (node (lf 999903581619536014) (lf 565315) (lf 1117020816129425576) (lf 125355600674856)) (node (lf 8486285992611741450374) (lf 15906513101) (lf 8523833435) (lf 15772336214))) (node (node (lf 13355786375) (lf 97318390276241) (lf 122060556427418) (lf 3244337)) (node (lf 14295670933) (lf 12685107381) (lf 9445746397716005126304) (lf 9664225296)) (node (lf 15101075617) (lf 5839118407) (lf 16980484301) (lf 15772057652)) (node (lf 8560081976655523119240) (lf 14027448519) (lf 69827176546398) (lf 139653278580836))) (node (node (lf 139273) (lf 29140480991253) (lf 16980386013) (lf 3178821)) (node (lf 2147663892) (lf 12953575611) (lf 61029808365607) (lf 12886237248)) (node (lf 55528894341157) (lf 5436399625) (lf 9372022478413690945710) (lf 1736771)) (node (lf 1053944579064430754) (lf 15101206735) (lf 17249050849) (lf 1053944579064430754)))) (node (node (node (lf 1335443) (lf 7449485359) (lf 47834326425623) (lf 3195157)) (node (lf 11745222791) (lf 16711688377) (lf 140202833862871) (lf 3277149)) (node (lf 10805797007) (lf 35738289143840) (lf 8121032805) (lf 16644333688)) (node (lf 56628003282983) (lf 1925327) (lf 2039989) (lf 15034122336))) (node (node (lf 7231862348606289805445) (lf 35737416622097) (lf 136354006221012) (lf 3227943)) (node (lf 3422724115) (lf 35738222026805) (lf 53332689952801) (lf 3211631)) (node (lf 6509830161) (lf 1614019) (lf 876643) (lf 136350717116456)) (node (lf 468400752277372964) (lf 15906480269) (lf 68727732019261) (lf 125359358771296))) (node (node (lf 11208417415) (lf 11879686289) (lf 1567305453124927564) (lf 3227955)) (node (lf 1252047976952643590) (lf 12953559213) (lf 106993846205060452603936802) (lf 123154966773776)) (node (lf 319523) (lf 6912794631) (lf 1957999) (lf 12885450816)) (node (lf 483373) (lf 13893165199) (lf 140754603065566) (lf 138553901154406))) (node (node (lf 92918464454789) (lf 29140413874196) (lf 9298167940976811344076) (lf 3227975)) (node (lf 155037179535378) (lf 17114341567) (lf 495453140528414758) (lf 1597603)) (node (lf 95119098552453) (lf 57179302821896) (lf 1153052362330144976) (lf 15033172035)) (node (lf 7315267629) (lf 123709085556881) (lf 17249018049) (lf 7315267629))))) (node (node (node (node (lf 286727) (lf 12685025453) (lf 5839151123) (lf 3187075)) (node (lf 9731940485) (lf 12416508055) (lf 69825498701911) (lf 3293515)) (node (lf 14698373275) (lf 17114325179) (lf 130857454854310) (lf 15033172003)) (node (lf 99517413499013) (lf 745549) (lf 1153051262549885104) (lf 15436636262))) (node (node (lf 4630585349) (lf 11879702695) (lf 51682885550102) (lf 3227927)) (node (lf 2951623176328392572936) (lf 4228358203) (lf 140202699612375) (lf 3293535)) (node (lf 10403111055) (lf 7121298999747529801888) (lf 128108608659625) (lf 98967321215016)) (node (lf 11745435815) (lf 6241787981) (lf 1876149) (lf 16644735096))) (node (node (lf 1543626759) (lf 11215908654132681342992) (lf 6241869907) (lf 3195179)) (node (lf 3556941843) (lf 68723839311917) (lf 53332622835744) (lf 3252619)) (node (lf 1581217) (lf 6778560517) (lf 68726792429645) (lf 13087703092)) (node (lf 128104984289447) (lf 7449747535) (lf 68727664771132) (lf 138553498501216))) (node (node (lf 1140924423) (lf 7084346957107568115856) (lf 14832853205) (lf 3326269)) (node (lf 14429642887) (lf 9298023808194401697964) (lf 486445941139456068) (lf 138548129792016)) (node (lf 1351717) (lf 118211393151111) (lf 17114718439) (lf 125357211287616)) (node (lf 10994736881380318609442) (lf 6510223439) (lf 17249067261) (lf 16913358972)))) (node (node (node (lf 9518817198302440767492) (lf 15906218149) (lf 14564368581) (lf 3260675)) (node (lf 13758505101) (lf 12752191638) (lf 12913153249393756520526) (lf 3293521)) (node (lf 12684796045) (lf 2089151) (lf 1908841) (lf 15435874339)) (node (lf 6641602578041397330052) (lf 876623) (lf 811091) (lf 16643981379))) (node (node (lf 10000343173) (lf 16040452263) (lf 122060287959190) (lf 3326241)) (node (lf 7674566190327676371080) (lf 8254906427) (lf 14967038159) (lf 3309923)) (node (lf 999887088542466190) (lf 9445602264933327044768) (lf 16712016101) (lf 14228455464)) (node (lf 11745419399) (lf 7315628109) (lf 8523849851) (lf 125358687682646))) (node (node (lf 2582715319200744800263) (lf 12953460911) (lf 14967087323) (lf 3326251)) (node (lf 14295408787) (lf 106115557187765) (lf 9445746397716005191888) (lf 92368640737296)) (node (lf 15101075617) (lf 1026932878448541828) (lf 16980484325) (lf 125356405981236)) (node (lf 128105521160329) (lf 7449862223) (lf 69827243663455) (lf 15772450916))) (node (node (lf 2751537157) (lf 1482805) (lf 15101305045) (lf 3309887)) (node (lf 1543675913) (lf 1432179870104240174) (lf 1062977070777794724) (lf 12080021539)) (node (lf 29139809902597) (lf 1035941177349128326) (lf 17114718383) (lf 136352327729216)) (node (lf 1433763) (lf 53331750395921) (lf 17249067201) (lf 139654620758136)))) (node (node (node (lf 1597573) (lf 1433647) (lf 990910679573102740) (lf 3350935)) (node (lf 96216999387271) (lf 12416622761) (lf 140202833862875) (lf 3178845)) (node (lf 990895282853200012) (lf 35738356162593) (lf 8121032807) (lf 1335403)) (node (lf 8412526040113556504708) (lf 1794253) (lf 2072825) (lf 17046683715))) (node (node (lf 13221601413) (lf 1450033) (lf 136903762043093) (lf 3309861)) (node (lf 7674638256168252833928) (lf 12819325083) (lf 1843297) (lf 3309933)) (node (lf 999903581216882830) (lf 581699) (lf 1925227) (lf 126455112319016)) (node (lf 1384489) (lf 14832738501) (lf 8523833403) (lf 136353804124246))) (node (node (lf 10134610055) (lf 11879686313) (lf 1810525) (lf 3260721)) (node (lf 1237015) (lf 16980091067) (lf 9445746397715736690848) (lf 13087408144)) (node (lf 123708011454609) (lf 6912860231) (lf 16980484269) (lf 136351522422836)) (node (lf 8560118005452542083208) (lf 14966989007) (lf 69827176546366) (lf 15435915366))) (node (node (lf 2751602697) (lf 33538661720085) (lf 14832804045) (lf 3227973)) (node (lf 1476558856) (lf 140200686117051) (lf 56631493189671) (lf 548899)) (node (lf 55528894275589) (lf 5436383241) (lf 17248919785) (lf 1736899)) (node (lf 1417261) (lf 123709085573265) (lf 17249050817) (lf 1417261)))) (node (node (node (lf 1597587) (lf 4228243495) (lf 52232641372183) (lf 3227925)) (node (lf 13892968591) (lf 16711622825) (lf 15101321431) (lf 3293533)) (node (lf 14966595739) (lf 35738289045536) (lf 66527500738601) (lf 16912449571)) (node (lf 56627600613383) (lf 1925339) (lf 2072805) (lf 15302557796))) (node (node (lf 1105927) (lf 35737416605737) (lf 136354476007638) (lf 3260711)) (node (lf 5570207763) (lf 68723839311931) (lf 53332555735073) (lf 3244399)) (node (lf 6510092321) (lf 1630403) (lf 1007723) (lf 138549740404776)) (node (lf 468396903785332744) (lf 8707854109071898083468) (lf 68727731888189) (lf 126458870415456))) (node (node (lf 13355901063) (lf 106114751733905) (lf 1567320846287716428) (lf 3277107)) (node (lf 1237139) (lf 139101174472877) (lf 1876069) (lf 125353990062096)) (node (lf 417827) (lf 56630687948871) (lf 69826438291535) (lf 13087801408)) (node (lf 876589) (lf 16040845519) (lf 140754603065534) (lf 139653412798566))) (node (node (lf 92368171745412) (lf 32988905898004) (lf 1826911) (lf 3162443)) (node (lf 1269907) (lf 12953575599) (lf 468430992672604198) (lf 1736739)) (node (lf 125905692598437) (lf 57179973926920) (lf 1153052362330144944) (lf 15033983072)) (node (lf 4094009381) (lf 14027432081) (lf 141303956119745) (lf 4094009381))))) (node (node (node (node (lf 548871) (lf 15906250925) (lf 12470404365078690807826) (lf 3195139)) (node (lf 95117487743109) (lf 12819161239) (lf 69825498701903) (lf 3342667)) (node (lf 10403094669) (lf 17114325179) (lf 127558852591782) (lf 15033720928)) (node (lf 125906229502117) (lf 876621) (lf 1007715) (lf 876611))) (node (node (lf 2483200005) (lf 12819243183) (lf 119311441649815) (lf 3277079)) (node (lf 97316510998665) (lf 4094124083) (lf 14967070935) (lf 3318163)) (node (lf 12819062927) (lf 9445602264933595545776) (lf 16712016103) (lf 105564391079976)) (node (lf 11342766215) (lf 7315529805) (lf 1745077) (lf 16913170556))) (node (node (lf 2617434119) (lf 106114751783081) (lf 8255152219) (lf 3244331)) (node (lf 3556941829) (lf 68723570810925) (lf 53332488618016) (lf 3187075)) (node (lf 1843361) (lf 11953940561512599404548) (lf 68726792429613) (lf 14228553780)) (node (lf 128105521160359) (lf 6375989319) (lf 68726725247036) (lf 139653010145376))) (node (node (lf 2751537159) (lf 3959857203) (lf 16980353243) (lf 3162431)) (node (lf 1761431) (lf 1564735) (lf 486445941139456036) (lf 139647641436176)) (node (lf 29140078370853) (lf 127008023044231) (lf 16040911055) (lf 126456722931776)) (node (lf 1433773) (lf 5436465169) (lf 141304359002305) (lf 17046683755)))) (node (node (node (lf 1106053) (lf 15906349229) (lf 119311307415701) (lf 3293443)) (node (lf 13758472325) (lf 12349390998) (lf 12913288357932669026382) (lf 3162451)) (node (lf 846764701211852940) (lf 1581121) (lf 66527500755045) (lf 15436374118)) (node (lf 8412526040113757855906) (lf 876635) (lf 811059) (lf 16644595832))) (node (node (lf 11074084997) (lf 16040583343) (lf 118761685827734) (lf 3178789)) (node (lf 7674638247921714299016) (lf 4501284810151336230938) (lf 17114587351) (lf 3178861)) (node (lf 999903581619568790) (lf 9445602263833815416992) (lf 15638241449) (lf 117659019165736)) (node (lf 15503581351) (lf 14027432133) (lf 8389615707) (lf 126458199326806))) (node (node (lf 10134560903) (lf 11879702673) (lf 14832853147) (lf 3178801)) (node (lf 12147925125) (lf 12953559227) (lf 8302034753247350751392) (lf 98965710602256)) (node (lf 12953329809) (lf 1026937276495052932) (lf 15906676941) (lf 126455917625396)) (node (lf 6789194545579406164104) (lf 7449731087) (lf 69827243663423) (lf 136354743648356))) (node (node (lf 73733) (lf 33538661834789) (lf 139103322218701) (lf 3326271)) (node (lf 2214780937) (lf 1432213954964701230) (lf 1892455) (lf 12080930868)) (node (lf 55528894308389) (lf 5436399685) (lf 16040714415) (lf 138551351017536)) (node (lf 1925295) (lf 6510223377) (lf 141304358772929) (lf 139654889193596)))) (node (node (node (lf 1335431) (lf 3288719399) (lf 1761367) (lf 3260685)) (node (lf 11745239183) (lf 16711622837) (lf 15101321435) (lf 3195229)) (node (lf 990895282450497676) (lf 35738221944865) (lf 66527500754985) (lf 1925283)) (node (lf 1368103) (lf 1925325) (lf 2040037) (lf 17047249022))) (node (node (lf 11074183301) (lf 35737416622121) (lf 136904298930391) (lf 3162407)) (node (lf 1204243) (lf 104466222637210) (lf 53332690051153) (lf 3342701)) (node (lf 1318945) (lf 680003) (lf 893035) (lf 11275165736)) (node (lf 26940786647049) (lf 13758931085) (lf 2072701) (lf 138552827412566))) (node (node (lf 11208351879) (lf 106114751766673) (lf 68725987057755) (lf 3309873)) (node (lf 5838659603) (lf 106115557138605) (lf 9445746396616225063072) (lf 14228258832)) (node (lf 1335331) (lf 6912925767) (lf 15906480301) (lf 138550545711156)) (node (lf 8560118009301034123400) (lf 14966972615) (lf 69827176415294) (lf 15772467302))) (node (node (lf 335881) (lf 32988906012708) (lf 16980353237) (lf 3293509)) (node (lf 2147663880) (lf 12953575599) (lf 61029808136231) (lf 1597475)) (node (lf 88255274378863047984037892) (lf 57179973926980) (lf 17248886993) (lf 14362001475)) (node (lf 3288703013) (lf 14027448465) (lf 141304224555201) (lf 3288703013)))) (node (node (node (lf 873787397950718084) (lf 7449468967) (lf 51682885648454) (lf 3277077)) (node (lf 927837190414786694) (lf 106115288703145) (lf 140202833862863) (lf 3342685)) (node (lf 12819112087) (lf 35738154827808) (lf 7047258153) (lf 16912769148)) (node (lf 56628003266567) (lf 1053962173398220994) (lf 2072789) (lf 15436775526))) (node (node (lf 1543577607) (lf 35737416605713) (lf 136354476007636) (lf 3309863)) (node (lf 5570224147) (lf 68723570860085) (lf 53332622934096) (lf 3285391)) (node (lf 53330676293649) (lf 1613893) (lf 1941739) (lf 139649252048936)) (node (lf 468400752277372936) (lf 1695823) (lf 68726792364093) (lf 15033262176))) (node (node (lf 13356032135) (lf 12953460905) (lf 123709890978005) (lf 3309875)) (node (lf 14429642899) (lf 16980123837) (lf 59930162520133) (lf 126453501706256)) (node (lf 811043) (lf 56630687883271) (lf 69826438291503) (lf 14228652096)) (node (lf 483375) (lf 14966972559) (lf 140754602934462) (lf 16643981419))) (node (node (lf 92368641532038) (lf 12685090997) (lf 53332690034775) (lf 3195211)) (node (lf 1532059) (lf 140200686117039) (lf 495453140528185382) (lf 1736867)) (node (lf 99517145063557) (lf 57179973910536) (lf 1071986469257216176) (lf 15301640259)) (node (lf 7315234853) (lf 15101206673) (lf 17248821441) (lf 7315234853))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xa023f8c357083d 0x616067818505c2 0x1fce067817f0501 0x43a3fac5ad0bad) (w 0x7ca3fbc2090416 0x175a17ac2f505fe 0xd5c21242ff8b12 0x1fee22c84c28ff3)) (q (w 0xe7a3fec07301ed 0x10823ffc4a1092e 0x32c08748018b22 0x1afc31e480381fa) (w 0x1e9c2a6879c8c7b 0x1f140a6876e900b 0xbcc17e81f2900f 0x202e26c84f89013))) (q (q (w 0x20363e1814d0ed9 0xa22407c6c90cfd 0xc341464811861a 0x205624e842c9027) (w 0x107c40bc5890ba5 0x18ae364862a9033 0x9440f9481b8d42 0x1846308862884a3)) (q (w 0x1654314c59f0f49 0x17242cf8804903b 0x20862cf8746903f 0x1a9c34248238b42) (w 0x20960f283910c96 0x2062413c1a7051d 0xa021e5c3cb079e 0xb9c14643cf82f2)))) (q (q (q (w 0x79430a864c9033 0xbe40d382888c9b 0x20ae2c784e89053 0x7a312c6c50c49) (w 0x17223c7c71b0f1e 0x131223cc4790aa6 0x694144482d890a 0xc1618281f2905f)) (q (w 0x175a418c5430b91 0x192c0f248338b66 0x20d6080812c8c97 0xa3a41bc3d90ae5) (w 0x16b42e2483982c6 0x12ca41ec2c31077 0x4ac1eb883f88a2 0x162c2e248418266))) (q (q (w 0x2116242841e9087 0x211e1c8880f0d75 0x1b1430448498ac2 0x170a425c00d0c8e) (w 0x161c273484d8a86 0x4042338452909f 0xb5417181f290a3 0x214e0b784e885ab)) (q (w 0x130a309c6150c25 0x155c1cf4615827a 0xcf42c1857d07a6 0x160c103857a90ab) (w 0x215e0a180b2840f 0x81e2bd82070ab1 0x202242cc2c3063d 0x216e197832d05b6))))) (q (q (q (q (w 0xb3c194485d828a 0x6f242fc1f31012 0x5bc03b88618a3e 0x1702432c72d10c7) (w 0x182400648678b5a 0xbe414646098c16 0x21a61f1857a8c17 0x1562435c13d01f1)) (q (w 0x15662be85830766 0x21b603b851f06f5 0x3da437c0ff025d 0x1934361487180e2) (w 0x21d61d585c090e7 0x6fa43bc3e30afd 0x3fc08a487980ee 0x212e42581e490f7))) (q (q (w 0x9e243ec3ef098d 0x191c0f2487f8b16 0x22062c384e48c8f 0x3e2441c07706f5) (w 0x1a041c84885826e 0x221e16681f28d03 0xb4e17082d303e5 0x12a4444c10108a5)) (q (w 0x22360a180b49117 0x1b32447c08b0425 0x32448c07700e6 0xc92301c6050c06) (w 0xae4192460585f2 0x225617d85dc9127 0x178a44bc0d50849 0x226e23e8899861a)))) (q (q (q (w 0xe7a44ec4a90bc5 0xcf41b5489f8202 0x1584174887286d7 0x21ce2e985d70446) (w 0x462430c16f10c1 0x1dc07b48a18286 0x229624284c29147 0x1e72453c0c701f1)) (q (w 0x2132454c59710c2 0x1dc454484d8586 0x22a62cd8747032e 0x22a645481a90e59) (w 0xdaa455c0fd0225 0x22c05848ad80be 0x22c64218278915f 0x1312459c25b0161))) (q (q (w 0x1dc07c48b587de 0x22a62cc88a8916f 0x22e639784850e7d 0x33445dc0fd0181) (w 0x22fe0d48726917b 0xc7a460c1010225 0x203c35048c38482 0x1246248880f8722)) (q (w 0x27a159c2b305c9 0xb5c44348c58456 0x231e2cc87a8910f 0x4cc09783db113d) (w 0x10523ffc33d0ffe 0x163c273489f867e 0x15f2465c27b1193 0x13e21d9c5830766)))))) (q (q (q (q (q (w 0xcb2466c4230b1a 0x22c08c48cf849a 0x234e24c842891a3 0x10a246ac1530659) (w 0x126c2ef48d78926 0xb6c0f948d985f6 0x128c2ef42cf859e 0x17402f828e91b7)) (q (w 0x15742af882491bb 0x23862c684fc91bf 0x217a471c5270b55 0x217e42d8259049a) (w 0x2022472c24d110d 0x239e194832f04b2 0x1352474c49d09a9 0x135a475c3f30932))) (q (q (w 0x35414748ed88e2 0x17e447148ef832e 0xcbc12b880891c7 0x25c11948f18652) (w 0x23d60d7828a91e7 0xa2a47bc0ff056d 0x10cc21648f985f6 0xb4017828091f7)) (q (w 0x23662f788d891fb 0x108a47fc0ff0225 0x14c283490186ae 0x24162b285da9207) (w 0x141a309c6130019 0x14414749078a46 0xcb417b88869213 0x25c099490b865e)))) (q (q (q (w 0xc161858304921b 0x13ea185c5430b01 0x126c216490f89b2 0x244e2f9876e9223) (w 0x13f248ac3ff0169 0x24661ab891789b2 0x233a48dc2fb0519 0xb7416881f305ee)) (q (w 0xb7416881f2919f 0x24762d685d485bb 0x239648588e511cd 0x646019820b0321) (w 0x64202bc0571189 0x15042b9419182c2 0xda619e83688ae7 0xd321b6c33d06d9))) (q (q (w 0xcec1a7434d8676 0x6ce0b181b2869f 0x64a0c6c1610319 0x5840ca419382c2) (w 0x63e0b0818e832b 0x246a41bc541106d 0x14dc2a548c58526 0x152629b85488a97)) (q (w 0x68a0d0c15b0341 0x57413541a382b6 0x101e19b840684d7 0xd821a3c333068d) (w 0x14e42b14361866a 0x158629c85608ac7 0x5da26dc53b09b5 0x38c414417782b2))))) (q (q (q (q (w 0x242e28889189053 0x215240fc5b7103d 0x51c3ff485583d6 0xf2e24583ca8fff) (w 0x3246fc53911bd 0x181c006460f8c1e 0x36306800c8c0f 0x792306c64303c9)) (q (w 0x19240f246438c8a 0x191632d826a83cb 0x9aa324c65d04d5 0x19f41c8426b8cbe) (w 0x197633f83908cb7 0xe4232fc6830721 0x1a1c1c8467d8d0a 0x19fe34884068723))) (q (q (w 0x101a341c693080d 0x1ab426d44078d1e 0x136e35584da8d0b 0x188a333c6c70ccd) (w 0x1b1c31b46238d8e 0x1a1e36386b88c6f 0x196a306c6c70c19 0x1b1c203465b8d8e)) (q (w 0x136e36384da880f 0x18c230dc6c90c35 0x1b2434b46318d92 0x1a4636486b08d1f) (w 0x190a303c6c90c0d 0x1b2432e46438d92 0x1876362861c8cbb 0x18ea319c6c50c65)))) (q (q (q (w 0x1b1433a463b8d8a 0x19ee362867a8ceb 0x19fa322c6c50c89 0x1afc30b467f8d8a) (w 0x195635f86548c2f 0x792006c6bf0019 0x1afc32f41e58d7e 0x188635386208cbf)) (q (w 0x1a3233bc6a70ced 0x1a9c34e468d8d4e 0x1a5e35386a48d27 0x19f2307c6a70c1d) (w 0x19c4337467d8d4e 0x190633886408cdf 0x18b2332c6710cc9 0x19c432c462d8ce2))) (q (q (w 0xcee19d801e8cb3 0x7a338c6f7003d 0xcc400f469d8f16 0xcf619e801e8663) (w 0x7a352c72b003d 0x1dd400f46a78f02 0x1ab63ae801e8d57 0x7a358c793003d)) (q (w 0x1de400f46b98f2e 0x1b163c2801e8d7f 0x7a363c77d003d 0x1b5400f46c98e8a) (w 0x7600e839e803f 0xe7a36ac6fb073d 0x641cf4015802a 0xe7e38b86d48033))))))) (q (q (q (q (q (q (w 0x1a72338c1570ce1 0x1be4198469d8e2a 0x1b5614c88288663 0x136a342c15f0d09) (w 0x1bac35244db82be 0x1a9e38586a68d4b 0x1ab2355c6ff0d55 0x1c7c35846ad8de6)) (q (w 0x1ae639186b88d63 0x1b1235fc7030d7d 0x1c1c36346c58e1e 0x1b2637786c88d8f) (w 0x232a00fc6cb003d 0x20ac13b46cb82de 0x99c42546f782de 0x9e40b686fb84d2))) (q (q (w 0x743c7471584fa 0x1c5e3f080150032 0x62395c1a90a0d 0x20923a2c495093e) (w 0x13a429b81fb0756 0xd5c3a7475d89ce 0x10141ac86088eeb 0x1f4a3bcc421084a)) (q (w 0x146c3ce477d8a36 0x127c1f984cc8f03 0x1e2e28d874c8f0b 0x17723c9c51b0fa1) (w 0x6a428247978aca 0xcb2465c5651053 0xb74125891985ee 0x161c2e048f191e2)))) (q (q (q (w 0x674425491b89ce 0x39c146484b8336 0x95c12581f2923f 0x20ce240883284af) (w 0x1aaa2e7c5cf0b25 0x174426249218196 0x56c0ac81ba9247 0x21462538850924b)) (q (w 0x32c07e80df0181 0x36c0068626924f 0xa4c073860a9253 0x137e26f85928c17) (w 0x1b42495c3010bbd 0x129c38b492d8286 0x21405a492f895a 0x5400c86b89263))) (q (q (w 0xc0419549338fd2 0x24de1498324926b 0x24e6049808b0155 0x1d9249dc2930519) (w 0xbe449b493d8c16 0x57c2738708927f 0x3a435c494182b2 0x14f42e187e29287)) (q (w 0x198416449458a6e 0x2ac092810e8cc3 0xedc01a834c928f 0x252629e85c0806b) (w 0x1e3a4a5c5b10b89 0x17524a6c0df01ca 0x16024a7c2190436 0x78412249518ab6))))) (q (q (q (q (w 0x11c0de41dd83ba 0x177a4a9c06701ee 0x255e2f28955861a 0x25662f681451269) (w 0x1d7a4adc35106f9 0x17b449a495d8b4e 0x914306864e926b 0x1a2632d868892bf)) (q (w 0x258630186190191 0x6bc479c30911e5 0x25962f285da92c7 0x21b24b3c02901f1) (w 0x139a4b4c3350666 0x17942ef496b8a76 0x25be322864692db 0x17b449549718556))) (q (q (w 0x16842d387a692e7 0x91432c839092eb 0x253c0fc85370a8a 0x20ec24084870b82) (w 0xb6449b49778b5a 0xa9c2c9493785f2 0x1bd43c3833912be 0x25dc4a781f9066e)) (q (w 0x10c24bbc5ad1076 0xdf41a8897981ce 0x5c40de497b80ee 0x252629b894892fb) (w 0x25fe23e84bb12f5 0x3dc002800901b5 0x25dc15e8077104a 0x189c41d81f9129e)))) (q (q (q (w 0x131c1e189490cbe 0x16b42e085450902 0x191c3228592800b 0xcdc37a800b0672) (w 0x25244bb8005057a 0x20ec0fc85ad129e 0x36c00080c8800b 0x197c30c862712ef)) (q (w 0x1dca313c0b90cb6 0x3dc31389818b4e 0x9b4002807101f2 0x120426383c31292) (w 0x162d685c10a8a 0x189e0ad81590379 0x151c4c1c1f90b8d 0x189e03b8626930b))) (q (q (w 0x25da4c3c2bd1295 0x1dc07c80f70172 0x193c30d86231313 0x186e4c282450ca2) (w 0x138c494804910d9 0x3dc0de80b902e2 0x16bc2e0807701f2 0x12461e189490922)) (q (w 0x221c311c1491269 0x1e243ad86d30f2a 0x124626384910df2 0x15141d188810b81) (w 0x85410b84908df3 0x1be411a826d0c36 0x195a248c97f098e 0x189c248461b8cee)))))) (q (q (q (q (q (w 0x188430889888923 0x189c4c389490c96 0x26141368491046e 0x13842c9449192fe) (w 0x141f784908c43 0x164ba897f098e 0x2572248c0e70859 0x195e09e8137126e)) (q (w 0x1611a80050986 0x243a49ac04909f9 0x139a49bc21b042e 0xf3427c497f89b2) (w 0x1b44b34985878e 0x24d6023893492cf 0x13aa4c4c4d909c9 0x11724c5c3a9075a))) (q (q (w 0x17524c6c65f0d36 0x2f4203498f85da 0x39c1484407888a 0x14f429c85d29323) (w 0xba42da85d69327 0x17942fa8770932b 0x1dbc2f687ee932f 0xeb42724997932e)) (q (w 0x266e2b285e09333 0x24d234cc69908b9 0x1dc1be499d89b2 0x18fc30880da933f) (w 0x268627484d90346 0x3e405c896112ce 0x13141e285d29347 0x14dc4b549a5890e)))) (q (q (q (w 0x151c0fc85c292d7 0x26a6174831a934f 0xdfa4d5c5a70df9 0x8d432b49ad89c6) (w 0x2961f780a4935f 0x170a310c5b90c41 0xf941be48819102 0x2940ee865b1363)) (q (w 0x11430b86550106 0x258430c861f0092 0x3dc07c80b90192 0x115c22c826d135e) (w 0x6dc0fb89691356 0x169c3d0404582e2 0xdf41f2865b0107 0x3244b086190092))) (q (q (w 0x4f407b80f90172 0x9b40db8171008a 0x25a44d5845708b2 0x29605c8960808b) (w 0x6f20dbc0390675 0xc03689671342 0x185e05288b683bb 0x26ac4b4826d03ba)) (q (w 0x4f4451813d12a6 0x144ba8045046e 0x26ac136861683bb 0x91431d86528c2f) (w 0x85c26c81fb0346 0x259c0de84e909d6 0x6f230bc61700da 0x185c03882391346))))) (q (q (q (q (w 0x254c45189ab04da 0xdfa30bc2350cae 0x213c4d3461987de 0x77430b461f8a8e) (w 0x144ba8969008a 0x142d3879c800b 0x11601381bc800b 0x5400e80190d4d)) (q (w 0x185e0fd898283bb 0x1ea2329c5650bc5 0x1b40e046558b4e 0x11c052465782e2) (w 0x24940df80f701f2 0x249623e87f4909f 0x195c4b48077109d 0x2572427c00504da))) (q (q (w 0x5840db4953827a 0x257617c8990836f 0x259e03b81bf032e 0x254a4b4c6bd0ac1) (w 0x213e002884f12ce 0x176a4a9c5b50ba9 0xfdc05849678ad6 0xd8c1f049758132)) (q (w 0x12b404c83f70ace 0x26860cb82909307 0xb9c07b81bf01aa 0x1409e831d00ee) (w 0x1522002c84f0eca 0x15824d1c67d0d6a 0xc3c49e49af8d86 0x16290884f000a)))) (q (q (q (w 0x1600285a70f31 0x192a427c2bd1351 0xc7249ec237047a 0x6bc28249a985d6) (w 0xc142ef49b38ad2 0x5400c86be936b 0x2ca4dbc7b3003a 0x169c3d249b9829e)) (q (w 0x19ac1774005800a 0x26f603b837e9377 0x6f24dfc43f0859 0x265441249c1832e) (w 0x17b417a85de9387 0x96417a85dc938b 0xd141bd42f58bda 0x272626c84e8938f))) (q (q (w 0x17024a8c54312a1 0x52419549cb874e 0xd4421549cd84c6 0x274604280b0939f) (w 0x274e24384810cf9 0x275624384810d01 0x13124ebc8330d01 0x8dc0df49d987ca)) (q (w 0x1fa400e893293b7 0x277625787a89267 0x178a409c0e71025 0xfb426349df87b2) (w 0x96412681f287db 0x27064e0828e84b3 0x27862a085db0fd1 0x3544f1c3510861)))))))) (q (q (q (q (q (q (q (w 0x279e13186e093cb 0x1702002c59b0009 0x11f426249e98b5e 0x27b62d685d293d7) (w 0x27be12780970161 0x2aa47ac30911e9 0x1cc30c49f18126 0x27ce1e384c48c33)) (q (w 0x3da4fac3e506ee 0xb1418f49f780d2 0x27ee49b831c93f3 0x27f61a0854509c9) (w 0x74a4ffc4af0bc5 0xd541bb4a0182ca 0x28164c284c49407 0x13e2503c6770d69))) (q (q (w 0x2814504c3c50782 0x24c04286ac940b 0x158a505c0b3016a 0xccc1bb4a0d8d76) (w 0x15942bf4a0f866a 0x8fc18f4a118a52 0x284e2528428847f 0x232a50ac0df0d4d)) (q (w 0x22a428248cb8a52 0x286616185c2942f 0x239a50dc13b1169 0x159417a48cf919e) (w 0x240e028890285eb 0x6ca50ec5550b91 0x140602f822d0a02 0x4aa467c5f5119d)))) (q (q (q (w 0xf5c1b64a1f812e 0x1cd2510c42f085a 0x23843f84a238a2a 0x354144819711c3) (w 0x14543fa87f905ce 0x38c3524a2586ae 0x65c4854a2781ba 0x28ae02d81b29453)) (q (w 0x1de406b80d90c25 0xf42516c6810722 0x8940d943cb8796 0x11ae23585c887a3) (w 0x10ba478c15511e1 0x11fc2614a2f81d2 0xc7a519c4571463 0x1b4a30bc2c50c2e))) (q (q (w 0xf8c1ff837900e6 0x164a1bcc333066a 0x17f42684a358b5a 0x28de2fc84cc8bfb) (w 0x15343bf851b09c9 0x28e619c83330a86 0xef251dc3ff09a5 0x14742744a3d87fa)) (q (w 0xcdc19a8844947f 0xcdc19a84229483 0x15ac24f85e09487 0x291e290837a948b) (w 0x28fa524c333066a 0x28fe19c833302de 0x2922525c2df0b91 0x29363948a4980ee))))) (q (q (q (q (w 0x1782527c4a30bc1 0x1e42528c56b0962 0x16ee2dd8a538b3e 0x295619c833310a5) (w 0x10b252bc07301f1 0x10dc40a4a59886a 0x2906520877a902b 0x13e252dc2410639)) (q (w 0x54c2694a5d8ab6 0x2986072891094bf 0x298e214805d0859 0x2996031826103a5) (w 0x135a533c0e50861 0x51c2684a6987f2 0x29b62b28a1694d7 0x156c36982610b05))) (q (q (w 0xddc27c83e307de 0x160e19c8333066a 0x241e1b381ab120d 0x3e2537c4a309a5) (w 0x126c2664a7180e2 0x29d625084d494e7 0xdea53bc49308a5 0x28d253cc333066a)) (q (w 0x133a51ac339066e 0x118c2294a7b828e 0x29fe161827694fb 0xff4540c08d0169) (w 0x2a162978a4c9507 0x10a2543c1b50a65 0x143c2724a8986da 0xa42545c3390666)))) (q (q (q (w 0x87c2b14a8d85ce 0x2a462ad8898951f 0x176a549c1a9051d 0x18ec0d145db8936) (w 0x82e105818c952b 0x6a43c1851509f9 0x2a5e19c8335032e 0x1dca54cc51509f1)) (q (w 0x14a40e94a9b8b46 0x164a54ec1a9046a 0x2a7418f826f0b76 0x139403180ef02ca) (w 0xcd428d837b09d2 0x1dcc19c8333066e 0xcdc2118a3f0e52 0xab418d44e5866a))) (q (q (w 0x99c13c859301d6 0x68431c86430576 0x13e4274821f02e6 0x13943c1850f122e) (w 0x108c54d877f147e 0x1e1c37a8337066a 0x1ddc19c8333000e 0x173444c8794855b)) (q (w 0x25ba272c55b08fa 0x1bd44b8831b054e 0xc72153c00b0f0e 0x18f40d0823d151a) (w 0x1c15381db0c92 0x2e10f81970016 0x164c00580ef06f5 0xcd427c84fd09ca)))))) (q (q (q (q (q (w 0x35419c8333066e 0xcd4211841f0a2a 0x2e1568777066e 0x2932153c30d0521) (w 0xab43a1828f052a 0x6a452642ad81aa 0x108c0058783055a 0x2e3bb8337066a)) (q (w 0x1b4c27482611401 0x146c53c806300e6 0x14a40d485a30efe 0x292439483390666) (w 0x152c2db8600855b 0x13a42a181ff0b02 0xe0c19c83331516 0x28e430043838b52))) (q (q (w 0x1dfc54285830afe 0x1b0c2b185cb0706 0x68431c86410d22 0x9842ad821f07c6) (w 0x1b4c27c84fd141e 0x1e0c28a8a7900e6 0x1dec5248729055a 0x1c1c483350866)) (q (w 0x2c18785a90672 0x65c153400b8ee6 0xccc27442ad89fa 0x18c53c43838672) (w 0x59414c825f039e 0x1ca428d8a970706 0x1dfc4c08743147e 0x2e005875b1536)))) (q (q (q (w 0x1aaa1c1c2c30635 0x1e8c00c8015003a 0xc1e18388f689cb 0x96c12781f305a6) (w 0x11c404681108b07 0x94612382508b77 0xb542b482490af9 0x110c1c845cd8b92)) (q (w 0x87c0d04649875a 0x1312369c4f909fa 0x17224b7c37d01de 0x29da4c0c2df0bea) (w 0xc142ee4a0188c2 0x9c3098648941f 0x9dc2e282790b86 0x1bee37d82789473))) (q (q (w 0x10c251fc2c70b89 0x27e04f836307be 0x1ec0bd825303a5 0x29de292872a949b) (w 0xb1c13b81ff0b8d 0x5640ae8a7e950b 0xd5c27e4a8b8dda 0x2a5e09e88a2951b)) (q (w 0x2a360af815b1519 0x209a54dc4551075 0x1a1c2b1482781d2 0x2a762cf86fc8d0f) (w 0x108254fc54309cd 0x743384817902e 0xdda338c0150032 0x197c3414aa18756))))) (q (q (q (q (w 0x16b424285d29547 0x2a9e1b784be954b 0x2aa628283d906d5 0x1c4c0ab814510bd) (w 0x26ac54541578bf6 0x2a2c0ab86f09517 0x11d4232867082af 0x240c1b546718e26)) (q (w 0x97c28281d70ace 0x1c2437481a914ee 0x145428d85210e1a 0x2aa439547138a1a) (w 0x97c0eb89031557 0x159c2824aad8352 0x1c342948aac955f 0x1c4c3138a8d0dd2))) (q (q (w 0x1c6454586f1082e 0x1484313415782ae 0x1ba4389c7190c4f 0x1bc40ab82990536) (w 0x19c444f41579516 0x2a3615c89588ce3 0x9ea418c2b91061 0x26ac376815902ba)) (q (w 0x227e061889e955b 0x1172558c3d509ad 0x121430a4ab3874a 0xf042c488448c2b) (w 0x2a7438e4ab5934a 0x29b20abc157153b 0x4f418f4a6d8a4e 0x2ae6545871c956f)))) (q (q (q (w 0x11e255dc5990df9 0x2a2c54e4abd85be 0xd62d18034953b 0x1bc412f8299065d) (w 0x2aec3894abf953a 0x1ba40a28abe8e27 0xae454e86f10e26 0x26ac376815904ee)) (q (w 0x109c1474a9d82ba 0x1c0414c8a770352 0x1c2255fc60102ae 0x1bf428d8ac18b46) (w 0x2afa561cabb0e32 0x1c042198a9d1576 0x19fc4ea4abf82ae 0x1c4437a80090902))) (q (q (w 0x156c43b4ac582ae 0x16fc56285d3097e 0x1c244a089fd0a86 0x56413b8529157e) (w 0x180412f8ac30e0a 0x55c38086fd0866 0x57438e85ad0b26 0x1bb431386e902be)) (q (w 0x1c643908a9d1356 0x16fc55348779576 0x27f44bf84e9158a 0xdfa4a0c15f02b2) (w 0x131c56280f10756 0x150c2bf83e3097e 0x2a8a553c5ad0b82 0x14bc553845908ae))))))) (q (q (q (q (q (q (w 0xf242ad89410e12 0x21dc38684fd09f6 0x18042d6825f0b26 0x57c004815b0e3a) (w 0x9ec13b87110dea 0x10cc382815902ba 0x2a7431386e90dfa 0x55c38089ab0dda)) (q (w 0x2aec38c87211586 0x1bc2004c6fd0b3e 0x242f685e51572 0x17b43784009953a) (w 0x2a72313c71d1516 0x19c427446f18bea 0x57c0ac851b155e 0x2b040048abb0e32))) (q (q (w 0x250456046718352 0x19c4386851509fa 0x30c37e859304ee 0x56c2ff8705155a) (w 0x2a740af815902ba 0x26ac3768abb0e32 0x17fc38246718b5a 0x167c338871c8deb)) (q (w 0x250427e46718dfa 0x1c34384859304ee 0x5740ad85290a5e 0x26ac376815f02b2) (w 0x1bc438e85ad0a1a 0x5663388a9d0dea 0x10b42cf849d0c01 0x1bf42e58009153a)))) (q (q (q (w 0x39c0ab87011576 0x260ac81570e02 0x2439085e51539 0x243908a9d0c4e) (w 0x2438986e88013 0x55e19c86848013 0x1e5a0acc33909b5 0x17d455e415b8bca)) (q (w 0x57e2f5878482bb 0x243a26dc50f122d 0x143c4ce46278a1e 0x188e13186228ce3) (w 0x19222ddc1510b75 0x143c4bf46498a6e 0x1ba614988e48d0b 0x187a376c5f711e1))) (q (q (w 0x50c505461f83ee 0x173629485cc8de3 0x1fe03f800f0101 0x1f22040c3a50df1) (w 0x214a37ac5170a3a 0xb1c4af46f989b2 0x288a37ec009057e 0x5d413d47018a42)) (q (w 0x67403381bc8e0b 0x1c362f58a3a8e13 0x3d2388c3e306f9 0x35c211471380ee) (w 0x1c761ab8719880a 0x13e2390c43b09a1 0x214e26c878586ae 0x6820eec7cd03b9))))) (q (q (q (q (w 0x35c21048778082 0x23c628e873e91cb 0x1a8632e86a1091d 0x182487c7950fce) (w 0xda6118856f06d2 0x10c22b7cab109a1 0x11c426949178936 0xa64144494187f2)) (q (w 0xc0446d499d85f2 0x1a0e224868291b7 0x8fa4d5c2c50b89 0x12242e9423f8272) (w 0x122c4124a0b8b66 0x52511c0090912 0x130a51dc3fb07ea 0x21ca545c4c5074a))) (q (q (w 0x2446f48738012 0x1c56004871491bf 0x1d72425c0091095 0x24301475d8012) (w 0x36004800c8c07 0x184a303c0090c0d 0x2430446138012 0x183e004860e8c13)) (q (w 0x1932325c0090c95 0x24323464d8012 0x1836004860c8c8f 0x792321c0090c85) (w 0x243bc41e58012 0x24a600489288ef3 0x20924e1c0091385 0x244b848258012)))) (q (q (q (w 0x24f6004893c92e3 0x25824afc00912bd 0x2405249618012 0x28b60048a2c814b) (w 0x28e237dc0090df5 0xf9441240098012 0x2acc32f869a9473 0x1a6e307864a8cbf)) (q (w 0xd642b086090d79 0x2a763f888450792 0x14960d485250a09 0x18d2553c3ef0dc9) (w 0x682556c1770c1e 0x1b1a557c6470c76 0x1f0400e80150032 0x2ace30983909563))) (q (q (w 0x47608b811d0231 0x209255cc16f04f5 0x171c2d885af0a8a 0xbc0e84abb8b8a) (w 0x83c08c4abd83ae 0x1a5422d42118422 0x9c5564abf8cb6 0x107a556c27704f2)) (q (w 0x26ea560c48b06a6 0x11fc34049bb83ca 0x86c2b04ac38906 0x2b1e12f8738958b) (w 0x2b1a564c1970a15 0x148c2824ac78a42 0x2b360b781c09597 0x131a4f3c07113cd)))))) (q (q (q (q (q (w 0x168c3d14acf8276 0x2252569c7cd15a3 0x1ce256ac5ed0a82 0x11ac3d149e793ce) (w 0xa4c3a9446b8a7e 0x279c0e08ad782de 0x2b4c39c8513046a 0xa2c515828c95b3)) (q (w 0x24ec515828a95b7 0x13bc17c81ef1457 0x8d44f381c095bb 0x1ce4569816f0a26) (w 0x97c56c8add0ea6 0x6fc0cb828a93cf 0x2b660aa84d695a7 0x285c4f385270fad))) (q (q (w 0x2b764f387d70a82 0x1ce4039825d0dc1 0x1f84563899f06fa 0x140c3eb4adf95ba) (w 0x2b7a570c54113ce 0xd442a0853f10d2 0x2b7e43c873890d3 0x2b8e28281970352)) (q (w 0x2b8a434c86915c1 0x19344d74ae18a82 0xa441a88896935f 0x2b4a571c50b112f) (w 0x77403b81c115ae 0xbe411a87390a46 0xe6c1ce89e70fae 0x97c434850d072e)))) (q (q (q (w 0x2b4e2cf87e490d3 0x1412434c57910d1 0x1ce403b81bf032e 0x150411a8ac704be) (w 0x279c3eb8add0fc2 0x150450b486990d2 0x2b1e2d387a293cf 0x1ce411a852115c1)) (q (w 0x226a4f3c9e70fc2 0x10cc3d1489b8a82 0x2b76563875295af 0x8d403b81c102de) (w 0x148c3e6850d0e72 0x11b426949e793ce 0x20a62a0882895c3 0xdaa572c13d0639))) (q (q (w 0x14a44144ae7886e 0x1b824f3c9e715d3 0x21a43b582610272 0xb0c5694aeb863e) (w 0x178a576c7a315a7 0x2642577c5410936 0x2bb45754af185ce 0x2b74434876b046a)) (q (w 0x7f410084e695d7 0x176e2a085da95db 0x1e8a579c2ff0fe1 0x2bde3f08af58b32) (w 0x2be613382691095 0x1f341f884d91411 0xe8c30484ed0d16 0x6740b2802b067e))))) (q (q (q (q (w 0x267c0df81c106f6 0x1e2429f80770e3a 0x279c3eb8357046a 0x279c3eb85170d17) (w 0x2bec56b87b295f7 0x298c5444ad78f82 0x279c1cd849d15f7 0x2bf434587b295fb)) (q (w 0x2b5c4f387d70a2e 0x28457a87e10f82 0x7bc0f5886904ca 0x24a2345caeb0e72) (w 0x3e40ce80b9004e 0x1dc0df81c101ee 0x8d420b8517027a 0x2bac39c868b0f12))) (q (q (w 0x21a43b58af50fc2 0x28b256bc9e70fae 0x2a2c07c81c1004e 0x174c2ae813d00ee) (w 0x12143f885890806 0x145c3458ad70f66 0x1e2429a8af50fc2 0x1f5c434876b046a)) (q (w 0x1a2e575873913ce 0xb9c56bc0d50521 0x1dc18e80f715fb 0x2bac39c8235027a) (w 0x15ea57fc8690ed6 0x14fc2a083ff0bd6 0x23861ab88e09603 0x1fa45808aff0f81)))) (q (q (q (w 0x7ac57582650d16 0x293a132c86903de 0x2b32345c54105ce 0x8d45664aeb80ee) (w 0x1dc29687cd0a1a 0x1d4a296c2650e72 0x994298852d0b36 0x2b3603b81c08a5b)) (q (w 0x1f020e5c1cb0541 0xb0c3f2813d08d6 0xb9c18e83190572 0x1d4c11a81cb0516) (w 0x21a43b5852d158e 0x28ba0e5c2650af2 0x24420d9c1b300be 0x72c5778433050e))) (q (q (w 0xa1e2d3875284cb 0x1f0409e831f15a6 0x21a43b5823504ca 0x65c44d88e084cb) (w 0x279c3eb85150396 0x1f32132c2650f66 0x65c485846b8b46 0x14b64f387d70396)) (q (w 0x69c1b6849d0851 0x72c21981b30736 0x14b43d981ef13ce 0x15ec2cf86008367) (w 0x15040e282610802 0x72c29f839b072e 0x99443481b30b52 0x1f5c11a851515be))))))))) (q (q (q (q (q (q (q (q (w 0x6ce0e5819713ce 0x7162b1864d0d85 0x1e8a0e5c05f06d9 0x170a0d9caf70366) (w 0x5940ec42658b5a 0x1b4c307863e83b3 0x15e622b88de8a5b 0x2352434c16f04ed)) (q (w 0x16343c248d58366 0x16443f849e78fe2 0x5c41a284e8945f 0x2b7e02c836c95a7) (w 0x1eca577c02912c1 0x1cc2ed837d06ae 0xe6c1cb86e10802 0x218414345db87c6))) (q (q (w 0x1e8c1a8850b032e 0x1f3439c8077133e 0x15f428685230a52 0x14fc2a0858107c6) (w 0x10ac3d94af78366 0x53c17c832c95ff 0x16041cd84010532 0xe5c0d9853f0a82)) (q (w 0x2b4656885329603 0x15f43b58af51602 0x2c060d9853f0a82 0x235421482e71249) (w 0x1e8c2cf84330fca 0xd5c3d98ad10532 0x1b84039837d06a2 0x2bdc3eb8b0107fe)))) (q (q (q (w 0x15f42c0850d07c6 0x1fa40d9853f0a82 0x235657a876b15aa 0x27543408457097d) (w 0x256a492c7890a6a 0x140c2908af780ee 0x1f842a088290e72 0x12145124b0195ea)) (q (w 0x1824062827c944b 0x762581c34509c6 0x7661bf84e900c6 0xa2c46f81970c4d) (w 0x764271827704ce 0x6cc3c484d90a8e 0x11ac57a87e10a2a 0x170c22b84590f46))) (q (q (w 0x53c19282b91076 0x6cc14c8ac70ea6 0x2c043eb82f90b5a 0x249437e8b0283b3) (w 0xd0434281c10336 0x1e2429a816f10c2 0xd541ad807706fe 0x1dac56a87e9133e)) (q (w 0x11ae57a87e10a2a 0x21401b83230231 0x168c0c68adb08f6 0x53c23587cd09da) (w 0xe740f781eb0ea6 0xdfc19f82f90142 0x10040ec873900ee 0x1f5c28a83970736))))) (q (q (q (q (w 0x6cc2bf83e31602 0x2bd43f0853f0a82 0x17d43f28ad50fd2 0x7ae3b585ff0f82) (w 0x7640f582931455 0xf8c2008b0105f2 0xe5c0f785410afe 0x1fa40d9853f0736)) (q (w 0x1f942ff87c115aa 0x164a0ecc76b0bea 0x31413480f5017e 0x7ae1bf83450c12) (w 0x9a40a7889304f1 0x1cc30486e1018a 0xd5449281eb00de 0x16b40d9878906b6))) (q (q (w 0x1fa43eb84d913fa 0x1b4c31d892483df 0xdf427c80690aba 0x1f5c26c89fd03de) (w 0x19fa0f7c7e905f2 0xaac13c8593018a 0x1fd42e9868111be 0x170c25b84570a8e)) (q (w 0x53c19282b91076 0x7bc1f283ef0dc2 0x14d417c8299144a 0x6d42d681b30f12) (w 0x1f843eb84d913fa 0x2b7428687e915ea 0x1f94294852f0f9a 0x17fc3e08ad50bea)))) (q (q (q (w 0xc8e0628ab283df 0xe5e57a84ef15a1 0x99c13b439b83de 0x11ae37e895f073b) (w 0x2754024867b06c1 0x269407b8341090a 0x4ec30c8a1b133e 0x253c30f846b07de)) (q (w 0x148c3e6816f0382 0x14d43a9839b0fae 0x1f9428685ad0f12 0x1f0456a87e90bea) (w 0x7bc39c80770bfe 0x766563876b03b2 0x7be243855d0ba5 0x178a0ecc1d911a9))) (q (q (w 0x1504161831b05ce 0x131423e828706c3 0x12d418785b70c02 0xa1e57a813d0f46) (w 0xa1a1cdc0290149 0x14fc2a0857f07c6 0x90a143c1d90366 0x197423e86511436)) (q (w 0x281455d845706c2 0x1f3426c861f13fa 0x1e2429a81b50a5e 0xc7c18d82190a2a) (w 0x4f457a87e10586 0x11f41b0446b83b2 0x27fa1b0c13d098a 0xd1a23dc2e70a82)))))) (q (q (q (q (q (w 0x3641bd86130cf2 0xfac23d87b306ae 0x3dc07c80b906c2 0x14cc03b84dd114e) (w 0xb0c18d846b0e72 0x1454277813d0f12 0x2b7457a87e103b2 0x16dc25a8601050e)) (q (w 0xa1e57a81d9061e 0x15fc28183e315ed 0x14840d9853f0a82 0x26ea1b0caf50fc2) (w 0x85c13b823d04ce 0x21840b7831f0636 0x11ae03b85350586 0x2b8c0cb897d12c1))) (q (q (w 0x1406c830d1136 0x148c3e6846b0ea6 0x3dc07c80b906c2 0x2ba439c852100ee) (w 0x18042e582870fae 0x1e242a084b5027a 0x1f840ec85b7061e 0xd5c57f428795ea)) (q (w 0x1f8428a837d06a2 0x20a43eb436195ea 0x4e407b80d506c2 0x132c1ff86e100e6) (w 0x15042bf83e30992 0x7aa1b0c1b30a7e 0x90c03980f70ce2 0x253c32386430ca2)))) (q (q (q (w 0x1e2429a884f063e 0xb0c2e1854709b2 0x7ae2d68af50fc2 0x11ae24e8433099d) (w 0x1bc03480f10df5 0xd5c429837d0abe 0x7ac09b846b0f66 0x20ec22a87890a6a)) (q (w 0x1e8c2d685c30a8e 0x19c4307447b8586 0x9a403980f7114e 0x1114346859307e2) (w 0xc7c4a788250c96 0x13643c48535109e 0x1f8416185c30a8e 0x1fc2264c5ad15ea))) (q (q (w 0x2afc3d98443088a 0x2824264813708d6 0x20ec22a87a308f6 0x1f043c485350586) (w 0x1a6a23dc4d913fa 0x11b423544c98c3e 0x100c244841e8997 0x11ec56e453386ae)) (q (w 0x14a429787d70f9a 0x6d41b0850d0aee 0xd863e085eb0fd2 0xbac01380b90d35) (w 0x3dc07c82c50096 0x21e418e81c1109e 0x1b841208139063e 0x14d41f183ff133e))))) (q (q (q (q (w 0x2bd43f085210f12 0x1834357447b80ee 0x19ee13489288aef 0x15fa33fcabf1075) (w 0x1fa439c847b072e 0x15040d981d90f82 0x183c49e43978a7e 0x2184453831f008e)) (q (w 0x2e43c485350586 0x1bf603b80f901ee 0x1d4e0b5823d0381 0x1f3442786fd15b9) (w 0x11ec2bf87d70a46 0x1bf629f85410366 0x11ac3fa8a230f65 0x1e8c1338315129e))) (q (q (w 0x9dc0e0898b08aa 0x14d4161816f1076 0x1dc3a985ad0f12 0x4dc57a87e10a42) (w 0x148c3e686fd15ba 0x15040d9857f0fae 0x11ae3e0847b0a7e 0x11aa344c68907e1)) (q (w 0x1fa41b08739072e 0x76414387c10bd6 0xd8606e88bc850f 0x4e43e083ff0dc1) (w 0x1a2c18e4397827a 0x11ec37087e90482 0x15042c0839707fe 0x1a02235c1b30a7e)))) (q (q (q (w 0x131422b8459078e 0x182423587c1098e 0x3e402480b90052 0x267c03b837f01ee) (w 0x15f428687890a6a 0x15042c0839707c6 0x2b72235c1b30a7e 0x176c3f481eb83d6)) (q (w 0x14341cb83e307fe 0x14bc3e685290fae 0x15f42c0846b0e72 0x11ee29f85410366) (w 0x131423e81eb13c1 0x1f5c3e6847b0f82 0x11ac39c85290a5e 0x160428683e3072e))) (q (q (w 0x14fc2a082870afa 0x131a0d9c1d90366 0x7661f5837f0752 0x6cc3f2859f0f45) (w 0xd044cc84c68367 0x181c32841eb87d6 0xa1e121806f00d2 0x17021cbc2e912a5)) (q (w 0x184a235c5af0886 0x170a23dc0d701b2 0xa3229ac5b1057e 0x1741b5453f852a) (w 0xe0e09e83828a83 0x18222edc2990659 0xba4325468b86b2 0xbe42ed46e185d6))))))) (q (q (q (q (q (q (w 0x17dc2398a4a8bb7 0x1ce62c384fa8dfb 0xe421f6c45907d9 0x88c27d476b88fe) (w 0x4fc52d4789843a 0x19c06c80f48f47 0x1f0601581c08f67 0x11ec309835f0845)) (q (w 0x111e22385928f9b 0x107c3ebc3c913d9 0x128c38647e18916 0xc342f585e08e1b) (w 0x1fa62b287e58946 0x170a414c30d02b5 0x85c0d148938a8e 0x70244dc1bd0382))) (q (q (w 0x12c0de48d580e2 0x249606c80670846 0x1c824bec30d0ca5 0x262e0a985f708e6) (w 0x226a4ccc5b10b85 0x28643b449e18c82 0x198a4ffc5370a7a 0x1b3a0f2c2cb03ca)) (q (w 0x17bc46d42cb8e1a 0x9ae307826a8cc7 0x255246dc13d098d 0x5cc13e4a2b8bce) (w 0x153437e4a4b8582 0x296e33782ec8a9b 0x2662449c2c51125 0x2a543234abb857a)))) (q (q (q (w 0x2b1e1548592952b 0x141a3e0c0250f81 0x58c0f94ad18362 0xa3414782f105ee) (w 0x8c02242f78366 0x14f429d8592808b 0x2b6e31c889a95ab 0x2b7629b88670fc5)) (q (w 0x2b8e0b382c104f9 0x702574c5b30721 0x24c0304af583f6 0x16d415285d695ef) (w 0x148c2b2850295ff 0x55e33e81568a47 0x29ba1cec2bf0739 0x99c49e4a6f8bde))) (q (q (w 0x17cc2fa87629603 0x82e019820a9607 0x1522582c1630515 0x15945654b078756) (w 0xd64035837a9597 0x7ce0d981f29613 0x2172404c1b31011 0x6cc2ac485d8366)) (q (w 0xb560d982d48ab3 0x221a169c1b305a5 0x6cc16748878366 0x1ffe0d987fe859f) (w 0x216a103c1b3040d 0x6cc473485b8366 0x1ba60d986e891cf 0xb72182c1b30609))))) (q (q (q (q (w 0x6cc00a42dd8366 0x95e0d98256802b 0x7200cc1b30031 0x6cc3a2401d8366) (w 0x27160d989c48e8b 0xbd212cc1b304b1 0x6cc46742f58366 0x217e0d9885e919f)) (q (w 0x1bb24dac1b31369 0x6cc50746ed8366 0x9460d98250941f 0x160a2e6c1b30b99) (w 0x6cc51d45838366 0x17fc16c88e68367 0x2c2e00a86c89477 0x2472586c0e30511))) (q (q (w 0x1982587c21f043a 0x137c43346618c1a 0x2c462c585c289bf 0x1ac2589c2190c95) (w 0x5144964b15803a 0x176e12f85da925b 0x2c5e00e80191615 0x123a58cc03f06f9)) (q (w 0xc921c0c381070a 0x1a92247c80904a2 0x94258dc015003a 0xca6197832905e2) (w 0xb4416e82511231 0x24d436942518652 0x24662c5827685a3 0x2c5600a80191629)))) (q (q (q (w 0x2c7615d82c10c95 0x171258fc1a90521 0x2a3c26d4b219232 0xb0441244db9016) (w 0x2c9604b80aa9647 0x3da593c4430d41 0x3fc0f9406580ca 0xb5408c81130116)) (q (w 0xc2418181f29653 0x2cb626c86d29657 0x17ac2ef4b2f8c72 0x2c6a598c30d0946) (w 0x6a41454b1b8032 0x2cd634586809667 0x44c247c0ff091d 0xee412e8090966f))) (q (q (w 0x202459b810f064a 0x7dc18f43b9891e 0x2ce61118560966f 0x9da4cec1631339) (w 0x2b1418c4b3b83fe 0xfcc2694ac58baa 0x217a59fc5f3167b 0x21bc0f9485f8bfe)) (q (w 0x17fc489486f9656 0x2d064a783189227 0x176a42fc14710bd 0x201e25a88071226) (w 0x9ec13c81fd02ed 0xe961d283769687 0x1f525a2c2590655 0x14e40cb81a909f6)))))) (q (q (q (q (q (w 0x3541534b478a76 0x216c12382ce9693 0x3743c742478652 0x2cac1464b4b81c6) (w 0x14ac5548506969b 0x2d3e10086609553 0x20244174b518446 0x1fcc1e783b8905f)) (q (w 0x118c38b43b985b2 0xc1e18381f2879f 0x1c5a09fc13f10f9 0x128459f47f38942) (w 0x2d4e09d86e290fb 0x2b0a49cc0791271 0x94c49c4b558c12 0x2d5e09d86e69273))) (q (q (w 0x80c554800f0329 0x720eac1d503ae 0x1c5a5acc46308e2 0x4e43fe4b5b8202) (w 0x4dc09c82ca96bb 0x54c12342cb8eb2 0xf3e23883ce96bf 0xb3c16d856d0ab1)) (q (w 0x2d86039837c8ab3 0x2d025b1c0730d9d 0x1a407a4b4185d6 0x18243514b6581b2) (w 0x2aa60d48aa88d47 0x2d9e06e80e30d61 0xa422bbc5770a91 0xa645af4b698612)))) (q (q (q (w 0x2dae0718aa896bf 0x6a4554890303a9 0x29aa0eac52b053a 0x404088452b8946) (w 0x7562cb81d49207 0x5da403c30f100d 0x2aa613c827b0582 0x142a5adcb5b025d)) (q (w 0xae408c450b86d6 0x2dbe595829096db 0x2dc615281fd03c9 0x2a4a5b9c3ef06f9) (w 0x5141944b75853a 0x13640b784e68653 0x29c609d8a7096ef 0x1fda438c13b10e1))) (q (q (w 0x20c43654b7981fa 0x23dc12c483184fa 0xd441bd4b7b8656 0x2dfe04d81f296fb) (w 0x1f4a5c0c2dd0655 0x147439248f191e2 0xbe45824b838e9a 0x2e1e2ce8764970b)) (q (w 0x14543b34b898a3a 0x2e36370831c9717 0x40c2294b8f927a 0x2dde2898b769723) (w 0x283a4bfc51312fd 0x283e16a82e30ada 0x237a5c9c26904f5 0x2e562eb85d305d2))))) (q (q (q (q (w 0x4ca5cbc19710c1 0xfa42624b999656 0x1c409c80f887d3 0x19e03380f69737) (w 0x20925cec13d116d 0x6bc5b44b9f84ce 0x1ae03581be96d3 0x27404d82310a15)) (q (w 0x8c614a8a928137 0x1c32285c5130df1 0x51c26546f98296 0xc1e16983068997) (w 0x942123c299048d 0x179450742518532 0xee614f83b88e1b 0xda204dc22b0135))) (q (q (w 0x514247422b8ad2 0x123e2f6855886d3 0x214a2acc99310e5 0x50c49c48538a22) (w 0xee60a283b890e7 0x123a115c22d0455 0x4e452b422d85be 0x1fce24b87f2891f)) (q (w 0x29dc54983d90a81 0x243443745258a4a 0x404097490d9656 0x283e0b6827a9273) (w 0x134a53bc14709a5 0x2c2a5d0c1470fe6 0x127c24a8745003a 0x1ccc28787348e8b)))) (q (q (q (w 0x146c39946f58dea 0xc4c43f4b0b8a42 0x2e8e290873e90ff 0x2e963e9850f0fb9) (w 0x141a3e4c5150f91 0x1ae25d3c84506a2 0x14543a74ba981c6 0x1c2c287870e9757)) (q (w 0x1f2628d87c8975b 0x1c8c5d7c5650a09 0xaec5564bb182c6 0x5bc4184aad83b6) (w 0x2ece2cc86aa9063 0x292c13e81750df5 0x2ed606c84209497 0x10525dbc6e10635))) (q (q (w 0x20a43d44bb9806e 0x12144ca8b8e9777 0x1dcc3d08bbb0c1e 0x2ef62cf872c971f) (w 0x20c45c34bbf916e 0x1d7c3a08b8908ee 0x23dc12b4b87827a 0xbe436b82df0656)) (q (w 0x2e1c2cf8b898dfe 0x2efc5de813b026e 0x2b8c5c74b87903a 0x1b43d987470ebe) (w 0x167c07980d701f2 0x2e3e5c385f5177a 0x4f45dfc59f0ebd 0x2e1e5c78b870bea)))))))) (q (q (q (q (q (q (q (w 0x1b2a4d4c2371351 0x1e742a18b8f8a3a 0x11cc171859d0b92 0x167c41c879b169a) (w 0x1e6a171c5a90542 0x5b444d4bc18be6 0x2f062cf8bc09787 0x207406a8b8705c6)) (q (w 0xb52171c7131042 0x20e45a64bc591ea 0x2140688118969b 0x4940d980ac978f) (w 0xb8c5de41b38202 0x2f2604c813285c7 0x11bc2724bcb8942 0x16743ce4bcd88c2))) (q (q (w 0x1d1c37e8543171e 0x2ca5c7c79b0e5a 0x2f3e04c813307aa 0x2e1c171859f171d) (w 0x89c0f942e3903a 0x2e3e5b58b74970f 0x2c8a555c1a91555 0xbfc13c89a505d6)) (q (w 0x2a2c2c885890806 0xcdc2428ba7132a 0x2c8e2428993174e 0xb9c2ad88970a11) (w 0x2e9c2c482ff0ba6 0x2d243d44897890a 0x1d7c09e8b2301e6 0x6a42cf88230f36)))) (q (q (q (w 0x125c3904b2385c6 0x17342a98b4989ca 0x51c5e686ff0be6 0x141439583d90b9b) (w 0x16a420b8b230b3e 0x1cae17181a9103a 0x6ce04281470365 0x5d438283451055)) (q (w 0x20ae1d7834c8e0b 0x1cae17185290e55 0xa6407980d51525 0x2e142fa8251026e) (w 0xb8e171872b0532 0x225a395c02509d1 0x9e2591c1a90a52 0x3343644b8584ce))) (q (q (w 0x22ae06688aa974f 0x2cde1608b3704f9 0x17325e6c2410381 0x17360a3841710fa) (w 0x21f45a48bc508f1 0x11cc0a385cd0542 0x105c2cf879b0dfe 0x2d260d488968b9b)) (q (w 0x23da5e2c13d0635 0x17242aa81f31656 0x2c8c15088f505aa 0x1bfc09e84c308aa) (w 0x1734242859f0ebe 0xdf41a08b348aab 0x3b452145c986fe 0xcd419b841e8b9b))))) (q (q (q (q (w 0x1de41e48968866f 0x1e6a47ac425102e 0x5bc44d49698b3e 0x15565e08554966b) (w 0x282c41982eb1539 0x12141f28a2d0806 0x4f42628a8b1783 0x167c3b987a10ebe)) (q (w 0x3140638555090a 0x181c56d455585c6 0x2f4609b80f695b7 0xeec272843b0add) (w 0x262c089811908a2 0xb7c23981530dfa 0x1bfc14c83288adf 0x175c1118a9c8653))) (q (q (w 0x139c2c3858d0ba6 0x150c402816f0a3a 0x201624287730b6e 0x130c09b813b1711) (w 0x1cb4402898108aa 0x15bc3cd84850652 0x30c20b859f05be 0x155417180c5018e)) (q (w 0x3c41bf42e3903a 0x15be33983468653 0xb8e2aa85f505c5 0x19a2aac3a306f5) (w 0x3644fb406781b2 0x108411182fe900b 0x208a17fc8f5102e 0x11dc44442e385c6)))) (q (q (q (w 0xb8e2ca82e288ef 0xc7c18d82e91279 0x23d63868478902f 0xb8e171859f1775) (w 0x12244c0c4030841 0x27de0a18b289317 0x21a254ec0930159 0x1052464c16f1192)) (q (w 0x227c13e4b298186 0x107a44fc16f0dee 0x20fc0994b898b1a 0x2eee04b8bcf0256) (w 0x2f3e0b7851f0381 0x2f4e12f829f064d 0xa2a5eac0730dc5 0x85c4af4bd79452))) (q (q (w 0x2f6e0398b7297b3 0x24125eec3f91635 0x147c5694bdf892a 0x1094477890a97c3) (w 0xc0452848ef86ae 0x29d61f98a7497c7 0x183a5f2c0590265 0x9a4014893d124a)) (q (w 0x1bdc13e859104ce 0x14740b7896b10d2 0x2f3603a8bcc97cf 0x1d4a5f4c4d91409) (w 0xd5c4414beb80da 0x93e12781f29107 0x214a5f6c1b10515 0x1b423d4bef8ab6)))))) (q (q (q (q (q (w 0x2fce03688a697e3 0x1f9a55acab50989 0x121455a4bf59326 0x2ce659c85d2956b) (w 0x179e3b485e70fcd 0xd5c2c682d10849 0x2c0413b4bf78fe2 0x1f9c0ad87d49603)) (q (w 0x14e442987d482b7 0x197410f8a0c97f3 0x28365fc88531216 0xdf41bb8025068d) (w 0x31c062861297f3 0x1d6406983b897f7 0x13e21dcc7230ee2 0x27da20cc58d0832))) (q (q (w 0x5d43954bfd881e 0x229c307472b914e 0x28ae515876897ff 0x106620c8a8f09f9) (w 0x1d92547c0dd1751 0x2a2c4c64ba98a36 0x1c9a601c4c31803 0x52c2694c05829a)) (q (w 0x30260718290980f 0x10924e3c06f138d 0x2392605c0d906be 0x1c7429648e5880a) (w 0x99c556452d86ae 0xade17882b6955b 0x22b628188ad0a09 0x1c2a604c1b11811)))) (q (q (q (w 0x18343274c0d8a36 0xfac1be4c0f8486 0x2b4e5698bc09823 0x3da5e0c26d05c5) (w 0x21540f94c13827a 0xbec2f6879690ab 0x28640418750982b 0x14f429b815b0fc6)) (q (w 0x20e3f3830d0ed2 0x56e3e5816f12d5 0x1f9c3ea8c150105 0x25ae2cc87a08107) (w 0x305e3f388130f61 0x5bc3b482990e6d 0x1a142d387511432 0x24a260cc53d0a6e))) (q (q (w 0x164c07a8c1b817e 0x14f4137827502da 0x9be03b87870a76 0x1e8460c85a30f95) (w 0x305c4b587df0fc6 0x1a3c22e47878106 0xa840da81a10c72 0xe3c1c381e10b42)) (q (w 0x1f2a22ec30f0b6e 0xdbc4c4868f8b3a 0x14dc22e84c71833 0x145427c835b09f6) (w 0x11763ef853b0a72 0x9bc22a8685103d 0x11f43a887370986 0x179c51582930532))))) (q (q (q (q (w 0x14dc15c845d0ed2 0x145427c835b0f0e 0x25ac3ef853b0a72 0x9be0418c170fce) (w 0x1d4439b88c90d1d 0x14dc3b482930532 0x11f460c84c488bb 0x117418d82e712da)) (q (w 0x14dc28a84f904de 0x1f7c3c3853b0a72 0x305c04187e712d6 0x4f42578a2a84df) (w 0x1ec43f3878704de 0x13e41a8891684df 0x14e421b87df0a2a 0x13e222ec7bf0a76))) (q (q (w 0x117448845e78a2e 0x10cc214445d8f7e 0x9bc073845c8d1f 0x20e04187e70f62) (w 0x297a137c59f0f41 0x54c2fe445d8bfe 0x166c16187508bfb 0x11542fe8769128a)) (q (w 0x17f63f184371292 0x6fa3c3c0e711f5 0x65c03b85210622 0x24ec14887370ed2) (w 0x1aa2188c2e70a7e 0xe3424682ed0cde 0x7861c781e103c6 0xe3629e85371432)))) (q (q (q (w 0xe343a880e70621 0x14dc48e85c313da 0x20c3d885390a7a 0x1ec42fe87df0fc6) (w 0xa841464311896a 0xe3618785a9036a 0x6a45a385150fa9 0xe3439b853f8522)) (q (w 0x17545fa82e703c2 0x14e429e85a101ce 0x1ec404184b50b96 0x16543ef41e18622) (w 0x1ec424e831103c2 0xc46173891e83c3 0xe3629d85391531 0x14f42ea82e70a7d))) (q (q (w 0x2b7229dc0e70a72 0x2fd44cf84b704de 0x1cdc4f185210b96 0x2fd423e80e70a76) (w 0x1ec40f087bf0b96 0x29643d041e18106 0x1f7c4c9847d01ce 0x20e3d8808303c2)) (q (w 0x78650483c31711 0x176a29dc25b03e5 0x23741b5453d8bfe 0x141c1478567084e) (w 0x1184535453f8a0a 0x17f6531836c8bb7 0x3dc3b4c9e506f9 0x51c4288720903f))))))) (q (q (q (q (q (q (w 0x11de23b84610b52 0x9e401f806f0cf5 0x2e0201fc0f301f2 0xa4233dc09704ae) (w 0x39c099867b00ae 0x28041cc810505f2 0x1c6a082c4930bee 0x176c21b810508ee)) (q (w 0x4160a685f70926 0x1b5a24ac4951255 0x167c35545db80e6 0x6c00980170cf7) (w 0x232624b84768e43 0x1bd439680c30d95 0x114417182510226 0x11dc3cc86ff0f3a))) (q (q (w 0x150c3a3859d103a 0xb7c37e81530b3e 0x17dc23085a1020a 0x1a142a186fc820b) (w 0xa6c467447782de 0x1e743cf84770f4a 0x208417182510e5a 0x167c2fb854d0b42)) (q (w 0x2702128c721029a 0x5bc36b80710a3a 0x1e64073879d0e5a 0x9442cf881d1046) (w 0x126459f44778dda 0x54c08c83bb09ca 0x20c406182df0dfa 0x15363ce851d0bee)))) (q (q (q (w 0x1dc43082170381 0x11cc2a646cb82de 0x1e6439687470f4a 0x1c8423b829b0b3e) (w 0x167408282510b42 0x17dc3908b5e820b 0x18c07a4105820a 0x5860b18161039e)) (q (w 0x73e1e9801906d9 0x222a128c3f9162d 0x38419d447788ca 0x8c079454d81d2) (w 0x8f44fc402381ee 0x288a2fbc13d0b43 0x191a376c2c5057a 0x2b2a37ac617130e))) (q (q (w 0xe4202fc52300be 0x185454586fd88ae 0xbbc2d689a5090a 0x4f432686430cd2) (w 0x10402184fc85df 0x10a2020c67101ee 0x18042c24831867a 0x9ea445c5291422)) (q (w 0x29b43cf48cf818e 0xc345f785dc91bb 0x23763ce88dd0bd2 0x13141f584d915a5) (w 0x1dc07b80d70a22 0xa74396813d090a 0x12143d0877311de 0xa6c17c8bd691df))))) (q (q (q (q (w 0x1ea43ce88ef0ebe 0x2e5c14548ef91ba 0x166c3a3829b05f2 0x2c045c6491780ee) (w 0x20b422b83e50cfa 0xb0c2fb87fb0986 0x5bc48b875f027a 0x1e9c3a381d50e5a)) (q (w 0x1e843b985950b36 0x23bc3cf8485082e 0x75646e87a90f3a 0x16122fbc1391185) (w 0x90436b83ff109a 0x16b40b781c1046a 0xb8c3d385270bf2 0x2e5c29f47fb8e8e))) (q (q (w 0x1d7c14d852711c6 0x1ea42cd87470ff6 0x7543cd807711ba 0x217a3fdc79d0a3e) (w 0x7543cd86ff0536 0x150c5f78580905b 0x90436b83ff16ee 0x5bc2fc81c1046a)) (q (w 0x1aaa426c51f00ee 0x2cac07180dd030a 0x28a437f828b051e 0x1d7c4268747052e) (w 0x1e743fd879f105a 0x14f20eac1d50f36 0x9545954297829a 0x242c0cb828b157a)))) (q (q (q (w 0x14f63cf829d0dfe 0x38c35547fb8a62 0x754396879d0ff6 0x7543968417171e) (w 0x69c29e86aa8ff7 0x14c614e8531051e 0x14c229eca29051d 0x1cb43ce87fb16ea)) (q (w 0x37429e453183aa 0x754396879d053a 0x105c5c745318a62 0x14f4298879e8a7b) (w 0x2c5a0eac1d50e5a 0x6ea298c4ab094a 0x5ae0b5897f03f6 0x6ee2018443083d))) (q (q (w 0x2afa1d2c3a90749 0x203c246453d875a 0x203e5048a028ff7 0xdf2416c3c71049) (w 0xdb4347484d8a2a 0x23761e9836c9187 0x27a2477c3530849 0x16f413c491788ae)) (q (w 0xb9c1c145bd8b16 0x24ae24d88fa923f 0x134249dc3b109a1 0x124c461496b88be) (w 0x39c15348c38732 0x25b6247801e854f 0x183c20184891769 0x1a4c06380c508b6)))))) (q (q (q (q (q (w 0x3544ce86ea9383 0x24324cec0f3116e 0x11ac20f49e581ce 0xe6c07c49e98806) (w 0xffc56c439b81ee 0x16c47c49f98bfe 0x181a02dc293118a 0x1e244fd4a01818a)) (q (w 0x210c43449fb89b2 0xfd41fd89329087 0x1bc034852c9407 0xee609e83b89413) (w 0x131a508c5990fd9 0x1b9a514c3eb08b2 0x28443d448a19142 0x28ae01c8bb89423))) (q (q (w 0x1092441c5191105 0x3345bc4a598906 0x2a3a52fc8730d72 0x37c4a14a6b957a) (w 0x2a6606686b89287 0x1ea255ec0d30eb1 0x278c1bd4acb8b46 0x984566873e93c7)) (q (w 0x11c07b4ad3846a 0x119400a4ad980d2 0xd8c4694add88ea 0x11a422f801491a7) (w 0x105c0024b019456 0x2d7e0028192968f 0x2d7a5bac9c90fb9 0x2d7e565873f082e)))) (q (q (q (w 0x11341eb84751265 0x1136515842f085a 0x2ba515ca3d1265 0x129c51583df07aa) (w 0x28ae23e8a1b0dce 0xf6c499811b08a5 0xef437380af016a 0xd444cf83e307de)) (q (w 0x11342058a2b0862 0x2d1c0c78203041a 0x1cfc5af802f0072 0x2b2c07388f10322) (w 0x10b208dc7a91422 0x6462198b010932 0x1f1c0c885a70325 0x1ea456580e70236))) (q (q (w 0x1f745d289c88237 0x654104811c8323 0x169c20983b7085a 0xe44a18039069a) (w 0x2bc09180b48327 0x82430c88a08247 0x5945ba8231032a 0x250c01c833f0fa6)) (q (w 0x1df41a687c7076e 0xe40c984330812 0x6460c887d28327 0x64421783671531) (w 0x103c01c833f02ca 0x2844565811b0326 0xe601c89430f52 0x33414c88270d71))))) (q (q (q (q (w 0x30c13e82c30ee2 0x46c0b28037157a 0x87c0e241938f52 0x1f7426c84fd1016) (w 0xefc3f3835106c6 0x7142568428838b 0xafc23a84651266 0x246c3ac85471642)) (q (w 0x64c20a84550b4e 0x1f4c01c877d02ca 0xe63d48a111596 0x1fba0c9c46914d1) (w 0x1ea401c81c58b3e 0x9dc16181c48073 0x39c549420d8ee2 0x152a209c2990817))) (q (q (w 0x1ad423e84c108ae 0x183c30484310d02 0x2dc1a8836f06aa 0x65c35c81f509fa) (w 0x104147882705ee 0x136414c87950fce 0x11361a283410d0a 0x9b43738a5f0329)) (q (w 0x113409b83b90276 0xee63be87d302ca 0xa641dc817b05ed 0x104c3ee819101ce) (w 0xbde21987c702ca 0x131436986410c91 0x28141ba8371098e 0x3dc05c89288773)))) (q (q (q (w 0x1041a283b901f2 0x1f740c884d90d0a 0x64609e87d30f2a 0xdc41b789eb103d) (w 0x2b4c2cf888a86df 0xdf41f183ef0dce 0x1a621b8c7c70b52 0x9f413482c30c12)) (q (w 0x3b41188759041a 0x6d40c8879501aa 0xd141a08165082e 0x1314263844300d2) (w 0x1f4c3b8813d06ea 0x2b2c08d82f70efa 0xe421987c71422 0x2c4c18f43b98f52))) (q (q (w 0xe0c2a3860f04ce 0x1fbc062820d0586 0x3cc2d3859f0eb2 0x150c1b880690772) (w 0x6d40c887950fce 0xdbc1a28165082e 0x1f4c17b8771027a 0x1df401c84330f8e)) (q (w 0x1ea45088acb0236 0x5fc4a1823086df 0x139c1b784e88463 0x8c43ac820d0b1e) (w 0x59417b87710322 0x10cc3e381b5082e 0x46c3be87d30072 0xe63d48a111596)))))))))) (q (q (q (q (w 0x46e10081fb063d 0x60e54781831745 0xa640d4825f14d5 0x14340c188f1174a) (w 0x1b9c49689468307 0x64606a80f700e2 0x1f1c05588710dcd 0x464087846d024a)) (q (w 0x63c1018191026e 0x2cca0c8c0d50e7e 0x1c8c0be82991012 0x1b9c12b8232841b) (w 0x7cc43881af0ae2 0x3fc09287c71266 0x43c236847508ca 0x202406a81450232))) (q (q (w 0x5ec0c842318e46 0x8540f981898312 0x183c087864b01fe 0x1c8c0108033006e) (w 0x3cc09b87950fce 0x9f4163826704d2 0x1644211804300c6 0x5942cf87ef04f6)) (q (w 0x1ee43ac80d501ea 0x6220c8c30f151e 0x1f720c4c033005e 0xda2118c2310e12) (w 0x1824118873f0532 0x6240f982150c8e 0x3fc59082c7057e 0x51408c810f08aa)))) (q (q (q (w 0x3140638a8f0066 0x1c8c0c181910186 0x1fbc0b287950fce 0xce3ac830f0b3e) (w 0x2ccc3ee835f0a59 0x843ca81b50532 0x60e0b282770b1e 0x62659086490b85)) (q (w 0x60c39f89250c26 0x9a44008423078e 0x1e5413b858b0b22 0x1ee42cf87ef02ca) (w 0x202415c875901aa 0x284432a80330412 0xe401087230f52 0x9a43e687dc8307))) (q (q (w 0x108c1e381891366 0x162c2c88801059e 0x840c1850d04ee 0x1fbc0b287950e46) (w 0x1d6406a87b90b3e 0xe432a80330572 0x6220c1c7a91422 0x31c21187cd078e)) (q (w 0x162c2c882691002 0x8343ee827704fa 0x8240c18195031a 0x19543ac80330572) (w 0x1fbc0b2879501aa 0x1ea401c87b90b3e 0x339422 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1026920227353051177),(4,170161456337575601869779096912309474443270),(5,14563614787),(6,1805979735667294212),(10,119860593524869),(12,119860593524871),(14,119860593524883),(15,657604719426961424),(17,2147663877),(25,1144020419298386046),(26,14295801997),(28,139652406485118),(31,3173137251242355195924),(32,36573843430036157654892551),(34,468396903785209861),(43,113260906021007),(45,140200686035079),(47,140203236565127),(50,17593662578695),(51,47831507533831),(53,468400752277372935),(63,11275468937),(64,563007134804615245),(65,876630),(77,127007955738767),(79,69823398966405338145874054),(82,2435204417556077133828),(130,16980385985),(141,59927746158624),(142,1004423675800354956),(145,8228184702363708260488),(159,53332488495121),(171,262474119626695511910847709250),(172,213861857525859),(173,1026879545892315177),(174,16980222145),(175,1148541614803321039),(176,6789194545579203674132),(181,3837386693621563334694),(187,10773348923201055662084),(194,101167217877125),(198,810742502202318980),(199,1026919682631073957),(201,9445746394417000456352),(208,1324083581899038726),(209,1324114368627269638),(217,8301732974134400450693),(219,108312969494662),(221,51133398310982),(226,139652271947900),(229,126457663250599),(231,1035947775090065607),(234,136904500215895),(236,468427692728123400),(238,1026940575633997924),(240,3837386685927398170694),(242,37480611406061045989883948),(245,3837377684776531107872),(247,572024229798355023),(249,102266259734690),(259,77380550686333686760734924),(261,98967322140813),(264,1067474069577007252),(277,8818507533770757832839),(278,77077581316609641717039266),(287,35738154803217),(291,1153027618821652640),(295,837766849014022289),(296,8302016732800855998516),(299,869296994543485073),(300,106115355779234),(306,69827377856572),(309,19949416080169151068422148),(311,2072683),(323,163422896224259110650398244873),(331,15101075625),(339,17114521766),(342,9408515074717494558790),(345,9298023808193998979227),(347,106115490078874),(357,68010194731432529801674785),(359,106115557081250),(360,88859885128367218314510359),(361,103915996954786),(362,139100905914530),(366,1139516821281816738),(369,139103724535895),(375,20771337609743961784390301584445521964),(378,1148544911525945506),(383,38387158331941711203450884),(386,140200551743650),(387,1148517422460141730),(389,1153052360450637933),(392,14429913151),(401,2150158270771006118239077111218180),(404,468418346275315733),(408,80273342496835),(411,6308945987),(413,887298196832829572),(414,896305396087570564),(419,1459221259950268420),(422,125358017388676),(423,125358554259588),(432,1745043),(437,117661570228358),(438,126457663250566),(444,15101206595),(448,1576329145255452749),(449,563003284097843253),(454,66527634972742),(456,15053020595190753755202),(459,69826370871355),(461,2545947948336774447110),(462,68723436593188),(463,119860593524899),(466,57180846399558),(473,1153052362061488304),(485,38387453479846891496267846),(487,1117016417478754424),(488,1035925232349929606),(500,436900846203306001),(502,563003284902903825),(515,1751951388109856789),(517,127008022921385),(524,60814736648292622923026492487753121862),(547,441403896880578610),(558,1013431976714698945),(565,68726725271643),(571,17114554581),(572,140754468577468),(573,1842020080779714564),(583,4362240017),(584,14899937495),(586,1153061707440677057),(612,170158797841034064484128716721079984373764),(613,123709488275664),(621,906210194384796718875747663942),(623,314474553411810015116620505138),(626,119860996194508),(640,131404995559591),(645,463926291520200745),(657,140203236565190),(658,1040457422366769321),(661,1153061707440685272),(664,9408843898519966613556),(665,69825901322327),(666,68726724976693),(669,837766849148240017),(670,32947139726638968994381890),(671,1044962121707094182),(672,117661570228375),(676,1639370194458083372),(678,968382232652865668),(682,468418896635412488),(684,38387896237737305700835372),(688,1648378493358686254),(689,1648386740299874350),(695,1747451636101980164),(697,1144045712428351662),(699,32947139744644019507281964),(700,21104030009139818081447655068085469228),(705,1148517422661386385),(720,562985690569449504),(733,1013422626436186257),(734,563017579627978772),(740,144297005587169337887797071298041693143044),(742,47833252274185),(743,4685972948162437439538),(749,14228258825),(755,4464607518428148318249),(763,35738154770449),(766,8486502191785355886791),(769,1751936540138848260),(770,869298094524989600),(771,1769950938648330244),(772,1787965337157812228),(773,14429986997),(774,1751958533056086060),(775,1823994134176776196),(776,3318039),(777,1842008532686258180),(778,572010485164728385),(779,563000535318634528),(780,57181114761233),(781,2662705),(782,3252501),(783,563007134804353069),(784,37782953708079925550268453),(785,140200686092433),(786,3252503),(787,544996034964398118),(788,16980574328),(789,3219739),(790,3350817),(792,3219749),(793,3252517),(795,3186983),(797,3252519),(798,3285287),(800,3350823),(801,1769972931565568044),(802,1787960941393371154),(803,1783483730447679532),(804,15053034108739421585474),(805,1819512527466643500),(806,1842030525603495980),(809,140203236507838),(811,468429889805295621),(812,3350833),(813,14352044320389790793794),(814,14499618272979467206722),(815,307041169708493862060008505410),(816,32038895677780574549164076),(817,17114603713),(818,3350845),(819,3187007),(823,3350847),(824,544992186538844167),(826,3252549),(827,3318085),(829,139098019905668),(830,14942340130748496445506),(831,2576175536713659888926703575646268),(832,14610298737421724516418),(833,1801492083522560018),(834,544994935452770340),(835,1751969531729395758),(836,262472305868950137102397882384),(837,14647106646730057334788),(838,3318097),(839,1013431976379195590),(840,3219821),(841,3318109),(843,3318111),(845,262463237744553761983627837444),(846,80273342496875),(848,311992929976338370547801489474),(849,1580799754298769412),(850,756685010740740136),(851,1026900988382969956),(853,116558031536260),(854,864771401797632064),(856,1134987379439861884),(860,1143994578694602878),(863,963850593599782998),(866,1035908187637710950),(867,1008886589873487968),(868,810728206269186100),(869,468429890140889129),(873,88859885128367218314510342),(874,12953395335),(880,14905541226988472623148),(884,1153027619626959008),(886,21104029996757999467943174895263260718),(888,62871226962398830050476096),(890,119688268305298858082418720),(891,3837377668281373466665),(892,140202833838225),(893,2150098844208105591415719610859524),(894,1010196854899879905402200621122),(896,126455112474729),(898,468429890140667909),(900,468430988847120391),(902,140204712632482),(904,114905944997896),(905,2751643668),(906,2150098844208105591415721020260358),(907,1117012568181407864),(908,5839044627),(910,6912925715),(912,2072739),(917,3837377684773577949189),(924,554003234286264358),(930,9408852910117267865652),(937,3837377666631099293704),(942,17282012711237326575327518455906025508),(948,8191322699826899116040),(949,1010191112170186332089059213378),(954,1035926876180766772),(956,14647138180723541983236),(958,1144039658134380649),(960,125358553636969),(962,495453140528414807),(963,123709958054101),(964,468430992672546863),(965,1026919679208005684),(967,1116972980930379896),(969,1135032458745421929),(971,140754603008190),(977,436884902143926289),(985,47831507435527),(992,468412297619251205),(996,126459139006569),(998,123616465476733269268643844),(1003,572025878461669447),(1008,572025877991931983),(1010,17114710241),(1012,17114652897),(1016,56631157776466),(1017,1117016417612955768),(1018,69827377741886),(1019,779213455983067284),(1020,56631157776406),(1021,262472306053458114634320543810),(1022,2147663889),(1023,1013422079700615318),(1024,51682885394454),(1025,846776246486589580),(1026,5838733319),(1027,1135030814108885116),(1028,106115691282594),(1029,495453140528439366),(1030,1116981226327769152),(1031,468430992672677956),(1032,140200081932438),(1033,17114521784),(1034,136904298913942),(1035,122106193731489567527477280),(1036,12349259839),(1037,2875675),(1038,2072696),(1039,8191322699826899189768),(1040,16980017204),(1041,2072628),(1042,262470492037476332793191841836),(1044,17114833127),(1045,125358352932996),(1046,2150170653798176453410861072367660),(1047,58337459986449486927118486),(1048,67103352950414751847989380),(1049,69825498669118),(1050,999919524538138766),(1051,1144045712428294318),(1052,12349366422),(1053,69827377725500),(1054,572025878327337013),(1055,9371954918370892693659),(1056,628941247698974383220416757902),(1057,4612140932571314167849),(1058,572010484829143110),(1059,13540387581146570522690),(1060,274854729019115366590001463342),(1061,2150190453584585897409895756611588),(1062,544992185129943048),(1063,572025876515348512),(1064,16980336855),(1065,60480052568151),(1066,5192886188119268683924570050511010),(1067,936845489248256136),(1068,562985691106377760),(1069,9445602261634255175840),(1070,1153027619828400290),(1071,123708011643042),(1072,454892702174330888),(1073,55528894308390),(1074,954855486757707814),(1075,69827377856604),(1076,454896551270432809),(1077,53330676187144),(1078,55530035380265),(1079,8191138089631076319382),(1080,53329065590801),(1081,95119098388615),(1082,563017029805252677),(1083,1324083581899038729),(1084,57177826205734),(1085,990895284665188492),(1086,1139534415548506272),(1087,4538191810746502094868),(1088,4612172464368527114300),(1089,56630687858729),(1090,10804690952),(1091,869298644079460514),(1092,14899970267),(1093,5111781309714853257396911036825769),(1094,936845489248239752),(1095,8707709976289488437393),(1096,11275468809),(1097,563017030409134125),(1098,140754603065537),(1099,8560329672983143260247),(1100,17114710238),(1101,88859885123832280323784710),(1102,140203706245310),(1103,544758907138607916221928480809),(1105,2751725590),(1106,572010485164728352),(1107,29139205685253),(1108,16711999655),(1109,990909028627644563),(1110,1071984270166900942),(1111,7674638263316085088398),(1112,563000534983155732),(1113,7674624745369370738828),(1114,53332622442513),(1115,2751725588),(1116,9371909852130196578344),(1117,10067542163),(1118,14295416979),(1119,1040437078246555688),(1120,990912327162527892),(1121,8486515704233505497222),(1122,140200686035094),(1123,17047691390),(1124,1153060607929049209),(1125,17114652841),(1126,4058752127208035762198),(1127,29140413874181),(1128,8117414164280642797713),(1129,1040455223477985487),(1130,468400752277356561),(1131,1013430327178879174),(1132,140202833797313),(1133,53332488618049),(1134,126457864577158),(1135,314470321470415540720478142508),(1136,468430992404308006),(1137,1121523315909525688),(1138,6308945939),(1139,9445602263833815302304),(1140,9445746394417134698656),(1141,9445746394417134690464),(1142,9445746394416664912032),(1143,51682885623830),(1145,1071953480082833553),(1146,1153061709319610530),(1147,12752224443),(1148,140200686059686),(1149,1013431976379195542),(1150,846777897163235461),(1151,990895284665188500),(1152,56630687973398),(1153,990912325283381388),(1154,140754603008222),(1155,1040457422433755271),(1156,101165137207431),(1157,56631627538470),(1158,8191129076934129139857),(1159,76771438557433324471173196),(1160,1148541614534877334),(1161,141302344679488),(1162,8301827554674377588872),(1163,68726725288027),(1164,67623992074276),(1166,69827377872958),(1167,860256254814593077),(1168,954862636805177476),(1169,4685972947612547407904),(1170,3837314625581896466439),(1171,14429888659),(1172,3173137230899041058820),(1173,1148541614467752086),(1174,10805051408),(1175,1117015317564457080),(1176,7674638256168252801157),(1177,1144034165945630846),(1178,468430992672219143),(1179,468430992873758767),(1180,999919526551486614),(1181,77379554490087315038904480),(1182,14905446628855839596585),(1183,869298094323663008),(1184,1153045214564819104),(1186,16912310332),(1188,8389484636),(1189,68725651243067),(1190,1117010915222388856),(1191,69827176046639),(1192,1153035865628205165),(1193,69826370846779),(1194,17181958366),(1195,17114833118),(1196,140200686092464),(1197,109408386940936),(1198,14429986982),(1199,32038895664264827462058000),(1200,2435204416456364179460),(1201,1071983716719779985),(1202,140204713033950),(1203,140754602934479),(1204,16980377696),(1205,77379554490088964776173728),(1206,5387097861545668386836),(1207,3837359668177857462295),(1208,32038858743756181790359570),(1209,17114579137),(1210,932341890627543180),(1211,84030527453283572114432018),(1212,14899929286),(1213,999917321756213289),(1214,17114652894),(1215,486445391383175204),(1216,51683154124822),(1217,127008023109777),(1218,468430992672809039),(1219,68725651284027),(1220,486445941273698372),(1221,69825095983126),(1222,37480611536681379444654146),(1223,96114288681857373589422126),(1224,14429962406),(1225,8523702366),(1226,69825297129531),(1227,141295700901952),(1228,68726724984891),(1229,1153061707843354814),(1230,106113811087380),(1231,57179973926953),(1232,12751912999),(1233,269902968788186869195566759980),(1234,572024229395554336),(1235,563017030409003053),(1236,571992889958408224),(1237,563017029805154349),(1238,4021858637960634998792),(1239,33551602663459632861003820),(1240,468427692862652424),(1242,1153061707238965410),(1243,981902380337037398),(1244,7674714826158011170952),(1245,4649056922773817245740),(1246,57179973910569),(1247,9150593988936689418390),(1248,8214690355266556165292224770646037),(1249,21103644601263457654040081686669410348),(1250,1148539963723579554),(1251,57181383213061),(1252,468430992873914404),(1253,563017029805285453),(1254,1153027620231151761),(1255,999917878961684551),(1256,7674638256168252850309),(1257,122408425186410819356295234),(1258,119688342092277903713206338),(1259,980486898419940577872737484862),(1260,53332622827552),(1261,3837215527148640845832),(1262,122609976639614),(1263,1148539964663324862),(1264,123616502437752869096587270),(1265,8191322725117277536264),(1266,8191322737215798509713),(1267,495453140528382039),(1268,563009333156831302),(1270,69827377872990),(1271,936844940499099788),(1272,6493974569610130817159),(1273,436893149622231072),(1274,468427692862636064),(1275,9335043388883439091857),(1276,1013430876934512785),(1277,3837386693622905561120),(1278,563007134804754509),(1279,105561505751093),(1280,14499438108649581494276),(1281,9371959419221404950654),(1282,3837386691975785865248),(1283,2990405),(1284,31435871780660139377623049),(1285,69826371084375),(1286,4665266200863350616088533407465538),(1287,238718270792957957),(1288,17046683768),(1289,1148538315999994054),(1290,8412683654553561759844),(1291,136905171468519),(1292,563017030878896181),(1293,6510329873),(1294,1153060607593250989),(1295,7010550965915685666961),(1296,1035946675980648582),(1297,2576128491667288936085707345477676),(1298,55615273738284145050394711),(1299,92369111253032),(1300,68725986926624),(1302,262471701406067351385574752260),(1303,56631157776435),(1304,436899747497435168),(1305,563003285842878496),(1306,69827377520690),(1307,9187491980684071469264),(1308,2150175605558518084890695901233196),(1309,8301904129064598519968),(1310,8707854107422026244236),(1311,563017029805056045),(1312,123153825849411),(1313,5839020054),(1314,1153061707440578750),(1315,544974042382540808),(1316,8120721449),(1317,2150185501824687082370019671310342),(1318,8560068465856640852101),(1319,1153061708313141438),(1320,140754602811582),(1321,14295203907),(1322,468429891080462377),(1323,2147647505),(1324,436896997912920086),(1325,1842007436194955310),(1326,1076417492459208774),(1328,1148541614534877319),(1329,122060287959175),(1330,8560050449808729710601),(1331,122060220711047),(1334,17114800359),(1335,9408852908468268966048),(1336,53329065574417),(1337,77380661308244735987212496),(1338,1153045214162182304),(1339,1153045214564942032),(1340,6979870728),(1341,1013431976714764496),(1342,123709958086810),(1343,562985691106394148),(1344,7674768869354546274440),(1345,923334691372802184),(1346,563000534513369133),(1347,1117020816129425449),(1348,8486502191785355886726),(1349,53332622811168),(1350,140200685994045),(1351,139648111247486),(1352,17114579055),(1354,32040297616812779986280454),(1355,53330676359190),(1357,121504558719036),(1358,7674566190327542120583),(1359,1067410293070250020),(1360,490949539357368390),(1361,262470492332655769768214151186),(1362,572025879535558743),(1363,1134986279256858705),(1364,722987208486467894123423760388),(1365,1044962121505644678),(1366,247607957531442167461206704134),(1367,32038674249289998237229062),(1368,1008926177124515936),(1369,262470492037476332790507159556),(1370,572010484829118496),(1371,53330676514864),(1372,454892702778335252),(1373,68726725025851),(1375,32040076413534073967444034),(1376,69824827506767),(1377,119687567288493311217205314),(1378,906210496653136089734894305340),(1379,441397847553171506),(1380,130857387474983),(1382,57177826205732),(1383,53332488618001),(1384,127558852591751),(1386,7181320242),(1387,12752044055),(1388,2617507847),(1389,2109623158496576760461501847879684),(1390,121510330744965),(1391,126457663250575),(1392,9445746397715535364256),(1393,292763115857453076),(1394,53330676531248),(1395,9187491977934352736390),(1396,123315119627687931564097602),(1397,468429890140897321),(1398,468429893160902701),(1399,2545947948336036331526),(1400,14429765695),(1401,572013783833829438),(1402,4021858607171692167176),(1403,7305658333200229924999),(1404,2150190453584401461496005454520324),(1405,1035949974583173326),(1406,11140587543),(1407,69825297096763),(1409,141304223498304),(1410,12752191651),(1411,1639370194458026028),(1412,468422194566078471),(1413,125355600846953),(1414,104465954029703),(1415,69827377356839),(1416,68726724984883),(1418,1135026966690889852),(1419,981897982156111924),(1420,468418346409451527),(1421,981897982156013608),(1422,14905446628856040955950),(1423,127006345076886),(1424,563000534983155748),(1425,1040424431178752087),(1426,6494042131851214160008),(1427,311992929976338372197068931138),(1428,990910679573102613),(1429,12819202210),(1430,88859885128368867581952006),(1431,118478567708927282362253318),(1432,2089185),(1434,727940178934704265738150019078),(1435,292763115857379348),(1436,110621398517228527652814911),(1437,490925348289396781),(1438,9445746397716005118112),(1439,9335065933273747808416),(1440,572024227247915055),(1441,88255274419400942389723140),(1442,77378373754336014845100192),(1444,8560329674632410701911),(1445,136349576364152),(1446,12349440150),(1447,32947139582506186584784942),(1448,274855635860936928313903366196),(1449,1116971880478941217),(1450,2150175607069896720337864199553028),(1451,1143993478645817377),(1452,123709890871443),(1453,614085362469514625425823940728),(1454,4362256401),(1456,57179973926929),(1457,98965710602249),(1458,5838635015),(1459,138548599619708),(1460,15503581334),(1461,1121523315170943127),(1462,990879888884990013),(1463,94569141387414),(1464,37480611406062145702838309),(1465,468427692258238472),(1469,9445602264933595365536),(1470,109408386842632),(1471,837764099563708551),(1473,8412526037911579992116),(1474,32989308690452),(1475,860289795288826018),(1477,1035933475532513344),(1480,122060556427451),(1481,29139474219027),(1482,2576168108166656024956687278940204),(1484,8191129076934129139854),(1485,35736879530001),(1486,53330676359188),(1487,2150158270771006118239079124811820),(1488,77380403053827703516528760),(1491,7859123705255805616180),(1492,1026926276277772352),(1493,1035926878462746676),(1494,1035953269560516713),(1495,140203303690406),(1496,127558852305022),(1497,136898996650116),(1499,122106193731489567527501856),(1501,42207532655818064223487422742362464392),(1502,16979918888),(1503,16980115520),(1504,139103723774005),(1505,727940178934488086356751859717),(1506,53330676531260),(1507,8117526762517664243845),(1508,8191286718314249896081),(1509,8301967182756507205777),(1510,468410098126192657),(1511,454892702644117512),(1512,10804707336),(1513,9445602264933595521193),(1514,136349106503689),(1516,32038895664264827327799312),(1517,57181114777617),(1518,8302016732800855900200),(1519,1153061707843379419),(1520,55531914207237),(1521,140754602811585),(1522,8191250689517230932103),(1523,2454421652226359607716025924460585),(1524,3837386693625053306912),(1525,3837377666631099293701),(1526,127006345199751),(1528,15089828501748629823497),(1529,29139809861637),(1531,10847153946333620658216),(1532,11953958589105986699334),(1533,1842008535035191302),(1534,626464158805327526727714619537),(1535,122406174444907307244519430),(1536,2515281263461055165612601259868192),(1537,307041169856085833995996643360),(1538,1013402285940146216),(1539,9445746397716005126289),(1540,15503704199),(1541,56631157776391),(1542,125355265302633),(1543,32038674262801896899411984),(1544,468427692728434696),(1545,53330676203528),(1546,17114652865),(1549,3173213815732541898756)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2715479,get4 s2715479 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2715479 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa6412f81450c09 0x82441782ce8307 0x60e39182990306 0x62610485a3031d) (w 0xf5426180ad16ad 0x7cc04e813308fa 0x11d43e3893301fe 0x464227845508da)) (q (w 0x6340178037021e 0x27610587231012 0x229c23d876b0985 0x1c4438813b07da) (w 0x24cc1df89750dce 0x115423684750f8e 0x1f9c3fb8119089e 0x167c3f781450f2a))) (q (q (w 0x17fc195418d8406 0x1cfc53887c705f2 0xf5450184b28323 0x4cc09580b108a2) (w 0x64437382f90126 0x30c01b80cd0d72 0x51404e8203031a 0x60c39f820b0312)) (q (w 0xcc2d387b90eb2 0x2d2019c0390f52 0x169c3ac40378292 0x3640328242813b) (w 0x192c321860f0ca2 0x19618f831b0432 0x108c1e38443121d 0x60e09e80eb1002)))) (q (q (q (w 0x9f459080c700ca 0x274161826904ce 0x1fbc0b287950fce 0x16443b887b90b3e) (w 0xb0c5f38acc8313 0xcc3b8809d0a3a 0x1ee43d4859f0fde 0x1e540b28a110072)) (q (w 0x1fbc2a385450312 0xcc01c87a90b3e 0x6360b28acc8313 0x27bc5e5808d1265) (w 0xffc1848a8f0882 0x4dc3e381f308b6 0xc6c5e281870316 0x261c15e82ab0eb2))) (q (q (w 0x183434982a304ce 0x1c8c2a486af0d6a 0x1ea42cf87ef0fce 0x6243e980330ee2) (w 0xeac1d389bc830f 0x90411b86e7030e 0x14840198771031a 0x8f456641879422)) (q (w 0x59429081870317 0x61e50880330ee2 0x26ea0c1c5910305 0x46c18f831b0432) (w 0x9f459083ad0306 0x6043ac82c304ce 0x6243e981870e7e 0x167c3f781650fce))))) (q (q (q (q (w 0x1dc401c87b90f52 0x286404e40398066 0x167c3f7858b0072 0xe601987710f52) (w 0x59401c8a7f0139 0x1dc43d4859f0fde 0x148456640338066 0x44415981188073)) (q (w 0x6061d18346813b 0x2bda0c1c3f3146d 0x24c4208bbb044a 0x7e40fb827c830f) (w 0xfec1fa8b168313 0x6462cf8756831b 0x20c20cac3fd13dd 0x80e21680e501be))) (q (q (w 0x1b22104c3f304a1 0x2132105c0e901c2 0xffc3ba86cf00ea 0x134a03ac74f07c6) (w 0x9342b9420d9536 0xb3c19542258af6 0x94625789728463 0x1d52112c2250b09)) (q (w 0x40458b42b38536 0x239c12682ce85ef 0x1bbc42e81450613 0xace15987550bf6) (w 0x1d621afc2510eb1 0xbc41484369895e 0xdbe2328b1685e3 0x1e2a1b8c13b01f1)))) (q (q (q (w 0x17f450943ab8b46 0x1bc03486088773 0x39c0a2812e87eb 0x148c02f836a87f7) (w 0x104e231820880bf 0x1d02211c35116c1 0x17b4482444d91b6 0xfdc56786ce889f)) (q (w 0x104c3a5845507c6 0xdbe1d8874706de 0x24121d8c2b9178d 0x12b458b44138a62) (w 0x23c1de4451894e 0x12ce0ae874088a7 0x12ae2b584ab12c9 0xdda260cb390bad))) (q (q (w 0x121c1f285d30792 0x13a610484cc8793 0x12fa296c14313c9 0x27b2298c48707ca) (w 0x20ec15285c116a2 0x24c22a5c5ad0fea 0xdbc268457180f6 0x2f4551457b89aa)) (q (w 0x17b42b940bd8892 0x18622fec57f0b0a 0x1cc01e87430736 0x16402a84308c0b) (w 0x19561b3842e80ab 0x1e2c29089070e49 0x4f42a546939756 0x2c5c22888348a97)))))) (q (q (q (q (q (w 0x1b3c0a480b307fa 0x22c40446999436 0x1bbc0a480ab0266 0x1dac5ed86ce8ed7) (w 0x14c02c835108fa 0x1a4c12f869900ba 0x174029805906ca 0x98c4dc46998e82)) (q (w 0xdf41f183ef0d9e 0x1d0434c872500ee 0x14c02c83510d26 0x1a66070828e8d27) (w 0x105419f8b7d085d 0x1e2e0688ba68ed7 0x2c5a3fbc47508a1 0x984392482788d2))) (q (q (w 0x18c03b8123105f 0x1864367820b0ed6 0xcfc1d783b70696 0x11441d5874b082a) (w 0x16643aa87f7093a 0x1e242ea41238922 0x152e2a584c28923 0x2bfc41282c505d9)) (q (w 0x16b42eb89ed0446 0x1b82336c67d0cda 0x1a4c2e1813d0236 0x115c33e878b0cda) (w 0x10bc23e85d70a96 0x48c3a88743085a 0x1d543a585ad0742 0x19543c5442f8b32)))) (q (q (q (w 0x16b421781ef0e9e 0x10be0c8874b0246 0x123c367818d0995 0x48c1ca842f0186) (w 0x19562ff8192831b 0x10bc0c6874102a6 0x634072878a831b 0x1194444418d8246)) (q (w 0xd94349cb17085f 0x1e2c22880e50856 0xea091c18d0246 0x22c3c586c902f6) (w 0x14b407388bd10e6 0x1194481418d8dde 0x2b41e989788ed7 0x18c3b58b170132))) (q (q (w 0x1fde03986cf0286 0x3f4364836512f1 0x82c0a18099025a 0x1a4c03986cf010a) (w 0xbdc09647f78fee 0x25e4072809306ca 0x1b3c0a187f70f16 0x1da407a47f780e6)) (q (w 0x10d43aa83ab0fee 0x18c05647698246 0x35410580f5010a 0x27bc29d40ad8286) (w 0x1b24105c08513a2 0x10c407e80ff06ca 0x1bbc04c80ad025a 0x1b3c1f186930286))))) (q (q (q (q (w 0x10cc3a5876907de 0x29345b740ad8246 0x1b241b681a90a52 0x14ee37780930132) (w 0x1ff2349c1f90639 0x109c4bc47698276 0x26417b44278246 0x2c217bc133025e)) (q (w 0x43c08c812706de 0x202412b808b05b6 0x4f43a082f705e6 0x2f12179c6ef026e) (w 0x1d04204808b16da 0xb9c17c818d0a5a 0x228c39286ef05ee 0x1b3c17980f700c6))) (q (q (w 0x1d2c06184270ed2 0x50c05681230866 0x10cc3a587690d9e 0x1241cd418d8246) (w 0xbce1f7861906fa 0xbdc1f282e713ad 0x3241be861d0286 0x1d443a180010092)) (q (w 0x278a17bc0b901da 0xbcc36782f70736 0x63407680eb03b2 0xeac3a180ad084e) (w 0x10d43aa84330e96 0x150c51e40ad8246 0x167c3ab85ad0b86 0x3f415c86c90696)))) (q (q (q (w 0x11d40a181110232 0x2b41b3878b011a 0x50c1fe8a9c831b 0xe4c0c6836d00a6) (w 0x2b64bc80ad011a 0x4ec03983ef103d 0x1d2c1d580ad0d9e 0x48c21a87550866)) (q (w 0x20cc3fa865e815b 0xbce4f782ce831b 0x1bbc3c5808d023a 0x24c05842f78292) (w 0x23417bc2f706df 0x197a204c2630292 0x9940c84427858a 0x270c213831f03f6))) (q (q (w 0xf940c682eb097a 0x2b423e84510742 0x1d4409184330e96 0xef20c6c7410e86) (w 0x2342a989ef17fa 0x1bbc22b87570286 0x10240c6442788aa 0x286c3678455084e)) (q (w 0xf8c056845108fa 0x63609184330e96 0x152c09e84b30ead 0x1d2c3a8818d0986) (w 0x114423e81230866 0x98c17b418d815a 0x21ea17bc08d07fa 0x95e1258257059e))))))) (q (q (q (q (q (q (w 0x4f422a82f70e81 0x63426284bf026e 0x11f450d86cf08a2 0x48c219874b015a) (w 0x108a091c35f015b 0x13340aa86cf07c6 0x126c2f7868f0af6 0xeac05687590866)) (q (w 0x17b44cd418d8566 0xbde05683688567 0x1d6421985eb09d1 0xd7e17b8455015a) (w 0x164436882f015d 0x1b3c533835100a6 0x16643aa83ab0c32 0x8a4282436985ee))) (q (q (w 0x155c2ba82b503e6 0x1c9208bc3bd022e 0xeec367888b0f46 0xae411a8117011a) (w 0x194c1738bc5063a 0x10341b68565120a 0x2b43ac842d0862 0x6443c585b70726)) (q (w 0x1bbc22a82f70b32 0xe541af874b027a 0x223208bc1230e82 0x1c94031808d04c2) (w 0x1da445180f70d9e 0x1d2c09e811701aa 0x48c3a0839506be 0xff45b1881e822f)))) (q (q (q (w 0x1d2c09e811707c6 0x48c3a0839506be 0xbdc2cc87550756 0x98402a80ae822f) (w 0xe6c03180770e4a 0x1b3c04683fd06d2 0x10cc3a5813d0c0a 0x1d3408b803d14c6)) (q (w 0xeac3a087430b46 0x48c17b85990eaa 0xd9423b8b1680ab 0x299c02a80ad0eb2) (w 0x50c04e40af85ee 0x1b24042803b02f6 0x18c0348961016e 0x8c07b86cf0e4a))) (q (q (w 0x35407987691146 0x1d043a5813d0e86 0x2c5c1ec8898822f 0x103408b843108ee) (w 0x15405687590822 0x16dc22a82f70246 0x50c2b84117815e 0xddc39283e304c2)) (q (w 0x1864367835110da 0x1054214833f069a 0x154057878b022e 0x16643aa83ab0e96) (w 0x2be26e845505ee 0x2bc08bc5a30e99 0x230a057c59f0eae 0xd7c2f58a630826))))) (q (q (q (q (w 0x2b43ac80af0866 0x209a02ac2f700aa 0x6360c680af88be 0x136449b80410d35) (w 0xad60638a008323 0x2e1a0f0c3c103c1 0xe2158c2b1040a 0x1aec11e860702d2)) (q (w 0x2c241a984c10ab2 0x5a603b852106f6 0x3fc14880570255 0xbde44880f480af) (w 0x138c5838a070301 0x28321afc02b03fe 0x1634168436989de 0x277a1cdc425083e))) (q (q (w 0xef21d5c36b07ae 0x3da044c34b0112 0xeee06b88e50972 0xef63c8859f0ee5) (w 0x2b421e0c077148d 0x221426943d786ce 0x2092204c3e306ea 0xf342eb440d88d6)) (q (w 0x1524357865b123a 0xf3422188488823 0xc642eb85d50436 0x28641d685b7128a) (w 0x104e161883b0b5a 0x108e22f84691635 0x171c10c83a71049 0x185c4c3831f0636)))) (q (q (q (w 0x10a61528b4e884f 0x170c56283ad108d 0x171422185ad1076 0x24743fa83cd0b5a) (w 0x11462d386ee886b 0xb0c22844b38706 0x13361ff8c0688a3 0x128c00f83ff15c1)) (q (w 0x1c1c09b81390bd6 0x1bfc22884b30636 0x5c37987210e3e 0x1376173801b0026) (w 0x130c26284571471 0x29742f144e99516 0xd141bb45538b0e 0x14e433e83c50a92))) (q (q (w 0x219c1d38aa08aaf 0x2c6430443a7874a 0x10144128557078a 0x27b4212841f0806) (w 0x19343238a230d6e 0x88c4f645578c96 0x1c5a2bac7f50ae3 0x2f8a2f1c45f08d2)) (q (w 0x12743c346058bda 0x1a6e0a58bca8cbf 0xfea383c105100d 0x14dc21443fb85f2) (w 0x1c8629c89ae8853 0x5aa3c3c1431219 0xd4c52c416b8a26 0x95e0a782568a27)))))) (q (q (q (q (q (w 0x2e4a3bcc3370ef1 0x1dc504478b818a 0x1bd64a486f48f47 0x19b2020c50f0081) (w 0x2524213466d9326 0x6462878190884f 0x148a3fbc5150fb5 0x40c15b47fd86a2)) (q (w 0x125c53b4103859e 0x17ac5ef42b788c6 0x209e162823e900f 0x11ec1358ad50721) (w 0xf82417c0d901ae 0x55c2c9483187e6 0x148439e415795aa 0xe4424484c0906b))) (q (q (w 0x1712420cae90d86 0xa2a423c5af0886 0x452426c2931012 0x24ec47448718116) (w 0x167c3cf4873893a 0x60e24c818290f7 0x19f21e3c3c70fad 0xbfc36084030686)) (q (w 0xcce19984c10842 0xd0e1e283c313d9 0x13fa24ccbbd0e79 0xdea3ebc21d0446) (w 0x25aa442c37d0302 0x11a458a4889892e 0x16643d3488b88be 0x22860808a7c911b)))) (q (q (q (w 0xbfa45ec13b0dc9 0x6a429f48c38ff2 0x177e25485de91b7 0x1032473c50f1311) (w 0xd7c3ab85c7057a 0x6f411e823712ca 0xf0403b887903b2 0xf0c21883510a02)) (q (w 0x1d6422684c308fa 0x65c3a380ad00aa 0x6d429087430ea2 0x20443aa813d061e) (w 0x35418781b50542 0x16643a380ad0eb2 0x2fc407c440d8e8e 0x2bb4132444d81e6))) (q (q (w 0x12142ba45018a8e 0x136446f84908b8f 0x10662c684189023 0x14542ad89a109fd) (w 0xd5c186890101aa 0x11f444c84850eb2 0x3042474c4850eb2 0x1aec35e865d07ea)) (q (w 0x120c23f88e90832 0x14543a18751090a 0x152a20cc71d06ae 0xe6c2b188b7097a) (w 0xdec31d86c10052 0x87c340867d145a 0x13e40f083eb0f46 0x23842c6840312de))))) (q (q (q (q (w 0x1d4420c87f1084a 0x1d5c1ab85150e86 0x19b433f439b9042 0x1d0c3a883a70aba) (w 0x13e420188210eae 0x106628a858d06ae 0x19741fa855506f9 0x152e2b186bb0d7a)) (q (w 0x1a4303863910ed 0x203c1be899f004a 0x1d4420c854b078a 0x87c20284030e86) (w 0x16341ab84fd09f2 0x1d142bd40258a2a 0x10820c9c5eb0326 0x16242d785b1105e))) (q (q (w 0x64c06a8bd0878b 0x2b421987591222 0x1594429874e8327 0x64c3a487e50ab6) (w 0x10863ac841980ee 0x242c4e385011095 0x1d3c3ba84d90e3a 0x13e628f87430ea2)) (q (w 0x21041c280810b91 0x2041bf45018c26 0x2afc26f40818682 0x101407a84890176) (w 0xd14280847b11ca 0x16b44cf89bd06b2 0x147c03b80811082 0x4e42a382c88177)))) (q (q (q (w 0x2afc34488671076 0x11ec07b82ff0912 0x1d4404088410cca 0x269c32642c98e86) (w 0x2ec1648657129e 0x16b427c84ef1082 0x12d43a187510842 0x1d1c0c987490102)) (q (w 0x1d62164c51f00ee 0xf9c1a186cf0df2 0xefc1a980af06fa 0x1d1c0c987490592) (w 0x26c2164c0770a3e 0x11f4472434586a6 0x4f43a08961089e 0x1dc3a188a301ea))) (q (q (w 0x245c270889a86ff 0x28b41e2863f0b26 0x1d0c3a8860f04d6 0x1d2c1a280810736) (w 0x9ae28f80770592 0x147c0b88ac90379 0x107420d826a878b 0xd641e2837f01ae)) (q (w 0x1d3c2b2807706a2 0x9ae164874b0736 0x1b3c3ac80af0df1 0xf941f383430e96) (w 0x107c2018681077e 0x20843ab87430ea2 0x1d2c24484208593 0xb241e18ac30d02)))))))) (q (q (q (q (q (q (q (w 0xdf43a387430ea2 0x147c436834100ee 0x182406487b28593 0x1c644e382c90c3a) (w 0x1052064c51f0e86 0x96c12742c98696 0xdfe0a388ec849f 0x3da1f3c5990e8d)) (q (w 0x2014309440587ea 0x108624189d88837 0x115c336811b04c9 0x1fd42618a8b05de) (w 0x4f442785c7134a 0x1302177c4850b5a 0x19f436084850b5a 0x13bc3a18751134a))) (q (q (w 0x1d5c22c84570b5a 0x1b04260444f85c6 0x113c26144df8cfa 0x10a42e2444f890a) (w 0x1c92214c5ad10ce 0x18f407781a30372 0x19ac212803d0daa 0xf1c36481f903fa)) (q (w 0x19b45e3866105da 0x1d0c3a882b9054a 0xd843fa81370e82 0x7ec0d181b8807b) (w 0x19ac321863d03fe 0x2e0a0d1c2ed0cd2 0xf9c3aa81bf0b46 0x147444d41b98e4a)))) (q (q (q (w 0x181c31b854902e2 0x7f6328864f0d22 0x65c44b850d06f9 0x76c0fe82450372) (w 0x109406c80ef0346 0x99425e88e5078e 0x115c22c8747007a 0x171c3fa842908aa)) (q (w 0x13bc242813b0d9e 0x1d443a182ef089e 0xf9c3aa82e30eae 0x11644248b230e4a) (w 0x171c3fa842908ae 0x1d4424282ef154a 0xb8c3ab84ef0e86 0x14844cf403d8eb2))) (q (q (w 0xf9c3aa872501df 0xb9c21280d5163e 0x1d5c3fa83c70686 0x2aaa0d1c48b05c6) (w 0x156c2ea82e71812 0x6a429484170a0a 0x6e617187570b5a 0x160442484410411)) (q (w 0x96441d8543075a 0xbb415182a51332 0x27b4361855b0cde 0x1d4437784c10aea) (w 0x17fc18785ad0e86 0xf8c05d811683fb 0x1d1c27787430ea2 0x2ee39282e30eae))))) (q (q (q (q (w 0x134c23e81fd0fe9 0x13bc2ff814d0176 0x45e17187570e96 0x7d419980d51699) (w 0x13bc472855902d2 0x29401483c082d3 0x22dc03380f7083a 0x1dc1f387550e86)) (q (w 0x7f604588b28053 0xcce0718093169a 0x20ec227c53d04c9 0xccc36483b109f3) (w 0xd8401481390d9e 0x2ec0b48489028e 0x1d1c2d687430ea2 0xa8417187570e4a))) (q (q (w 0x68c0dc81170e82 0x11b41f387550e96 0x1d6401e874b0e8e 0xf623e89788053) (w 0xa43a480ad0e8d 0xffc26740298eb2 0x45e1a186888177 0x1c820b4c83f0255)) (q (w 0x68e298883b15fe 0x22da0dcc8cb0051 0x1d2c09e83bb12c2 0xd641e289870832) (w 0x1dc064835104d6 0x1d5c2b287470e86 0x1d241f387551042 0x3260dc87250052)))) (q (q (q (w 0x3243a085ed0bb9 0x1252064c0290aca 0x168c3a341b98bde 0x228a064c0c90e9a) (w 0x48c3a0813d081a 0x64e03b81930e96 0xa425786530051 0xa6014830d0192)) (q (w 0xe9c5118abf1355 0x122c1758bab0eea 0xe5c4f68a0b0baa 0x16b43a487430ea2) (w 0x1d1c05688210eae 0xa425a83e70eaa 0x9601287f08193 0x19fa135c3e70eaa))) (q (q (w 0x9ac171c4890dda 0x1d445d58775074e 0x20843ab84b50e86 0x2b43a483e70eaa) (w 0x1d3c2ae855f0e8e 0xbba064c0c90052 0x1d5c3a487510e86 0x2b63a380ad1042)) (q (w 0x2b605680c90e95 0x1d22064c427098d 0x130c02a826b8736 0x4ca177c3e70eaa) (w 0x1c941b081430a76 0xc3407389790326 0xbbc23e80ad0eb2 0x1d2402a813f0d9e)))))) (q (q (q (q (q (w 0x4f4014874f0e8e 0x1d543a5839b0e96 0x64e014874f07ce 0xdf403986f90d9d) (w 0x1d0c3a88b2703c2 0x64c25a80ad0eb2 0x1d241ab83a508aa 0x1d5428a874700aa)) (q (w 0x156014874f07ce 0x11b40c980ad0595 0x1d22165c1930e8e 0xbbe1a887750d1e) (w 0xcce10b821b09fd 0x145426c898509b5 0x11ac1e186a08737 0xe6c35b854917f2))) (q (q (w 0x261c30b864d0d86 0xe0428a86f50cea 0x1d0c3a8864d0d52 0x1d5430b8987096a) (w 0xccc18e438187ce 0x14541c083338fae 0x1d5c16583e70eaa 0xbbc02a874f1046)) (q (w 0x1d1c056819308fa 0x197c3a340558052 0x2a443c242cb8326 0x1d3c28a87f10b1a) (w 0x1d641f387550052 0xb2c3a48055015a 0x64c05687590946 0x11644e584be80ab)))) (q (q (q (w 0x64e2fa8b44815b 0x1543a081230e8d 0x1d3c1f3875504d6 0xa5c3a041238052) (w 0x145c392826b80aa 0xf9c3aa80290e9e 0x48c135874a8597 0x181405784d284d7)) (q (w 0x1d43a385ff0946 0x1543a08029029a 0xf9c3aa81230e96 0xe2057c26b0e4a) (w 0x1704195835f046a 0x134c10684550572 0x11f401242ef8b5a 0xd5c441899f05de))) (q (q (w 0xbe4057875900ea 0x4143ab874f029a 0x17fc165826b0e4a 0x1543a081230e96) (w 0x961f387550052 0x9640df819705e1 0x22841044029846a 0xa419582b9041a)) (q (w 0x1274073872500ee 0x17fc37782f9052e 0x1d2c08287570596 0x943a480550e82) (w 0x1543a081530246 0x1d1a014c1230e96 0x126c2f0856b031a 0x1d24014875905f6))))) (q (q (q (q (w 0x48c3a585ff004a 0x17a012c0550e82 0x115c42440298c0a 0x1d61ed8ade80ab) (w 0x92057c49f1679 0xea443a4123910e 0x82638182ce831b 0x1e72022c04512c1)) (q (w 0x95c592420d8b3e 0x304353426b859e 0x1a9a060c12b0126 0x772165c36101c6) (w 0x302177c4770962 0x50c042810d0596 0x12840ee40c18212 0x39450a410d892e))) (q (q (w 0x12b425381dc85e3 0x1c2c59580c08703 0x2a41f040c18116 0x8a411780610153) (w 0x39400c813306ca 0x22ac08986a70202 0x25c06080850286 0x4b21cdc08d0702)) (q (w 0xe041cd810b05e2 0x25c042808d0286 0x42c165812c85e3 0xe0604282ca8217) (w 0x2ca054c0530151 0x89c054806107a6 0xe040998229045e 0x44c35381010032)))) (q (q (q (w 0x2340a1810b1156 0x18604b80c1010a 0x50c11382cb030d 0x119446040a9810a) (w 0x29c02888f28217 0x29c05480b2814f 0x43417782f1012e 0x42c0ee83d507ba)) (q (w 0x18404681430182 0x1841b086a680c3 0x1c2c5954061810a 0x2a6165812a814f) (w 0x1840f980ff014e 0x264042808b0e16 0x50c060810b03ba 0x50c0544061811a))) (q (q (w 0x3343538093020e 0x1c2c595808500c2 0x287c16740618116 0x1e72053c1430212) (w 0xbf4167406180c2 0x2e005878c8153 0x216a060c4690591 0x4262fd83090bf6)) (q (w 0x252a086c4971141 0x11b42684187857e 0x2b0c1f441dd82a6 0xf7c09542278722) (w 0xa4c0124229825e 0xa4e3748024845f 0x146028804f0511 0x92165c05704b1))))))) (q (q (q (q (q (q (w 0x169c01242ef8c16 0x6b404a823285e3 0x6b633482ec812b 0x99417ec1ff04f9) (w 0xb3c47f4309858e 0xe060a2824d04b2 0xc9c5e982f507a1 0xe6e22c857885eb)) (q (w 0x1fd40d6c6430359 0xc8e06383228753 0xec64d48b1d102d 0x31c06283bb8c1e) (w 0xf162c58a188787 0x106a1e8c3d915cd 0x292a1eac0c7018a 0xb1432643dd96ca))) (q (q (w 0xf161e2827887bf 0xf9e44f84551085 0xe441eac3d50899 0x1314545845707ca) (w 0x144c34043e98986 0x103606280ed07ea 0x2c3220cc0050049 0x16643cd441b85f2)) (q (w 0x11362cd8024884f 0x2b9c1c983f3040d 0x7560ea8798840f 0x81e2fc83d1040d) (w 0xf462cb859903a9 0xdaa24fc5951119 0x141c2b380e7001e 0x3e29382850a0a)))) (q (q (q (w 0x3c471843703a9 0x81a007c5990b2e 0x38435541d580ba 0x141402e85670a82) (w 0x149c00785990a0e 0x218c35340e1850a 0x65c0d880dd144e 0x75421b8b6b0a0e)) (q (w 0x94070859511c6 0x149c2cb800f0b36 0x20541e8400f884e 0x1bda007c427001e) (w 0xb0c1f340e18a3e 0xc6c1758a4a8363 0x1b841c141d58586 0x75406380c50c1e))) (q (q (w 0x756449813d100a 0x149c14e88db0b55 0x1ea45528798840f 0x29b42ca85990f4e) (w 0x149c0078a170ab6 0x65c432879c850b 0x942cb85ab0a7e 0x166410385270b36)) (q (w 0x39c48f8290840f 0xa6c454875f06d7 0x16642cd8025040e 0x16543d38285001e) (w 0x2b6456d42078b32 0x1dc28f8861050b 0x15641a98556884f 0xe744d2872089a3))))) (q (q (q (q (w 0x26a40b78aa51126 0x140601285ad027a 0x2e7405c8bff0761 0x20143bf87cb01ee) (w 0x1dc012813d0a02 0x159c1b185088a03 0x144e2cc875e8a13 0x109a293c2070bf6)) (q (w 0x3e406280c714aa 0x1dc09e851f02de 0x109c2cc879c884f 0x165c2778005004a) (w 0x1cb2002c00f0a4e 0xf42002c0050b32 0x16002829d0816 0x102e10385f11119))) (q (q (w 0x109e0078b230009 0x16b439b81d50e65 0x13bc28084270e52 0x9b420585270b2e) (w 0x16226800f000a 0x231a007c0cf1241 0x1610385e9000a 0x2602070c2c301c1)) (q (w 0x23bc51641d588fe 0x5456e82c8840f 0x1314221898c8593 0xb4e16980248817) (w 0x2ac2213c06f114d 0x5140844443894e 0x11fe32d856e8213 0x14061638b3b0b85)))) (q (q (q (w 0x2dca293c3f31635 0x9229dc6cd1122 0xa6c08442d985b2 0x2c6a2a0c6eb0a7f) (w 0x3014444865514ea 0x98c5404555861e 0x286c366456f829e 0x15ee23e89728af3)) (q (w 0x81a2c4cc150e01 0x1ca406a8a270042 0xff458d42078e6e 0x92c04b84b10162) (w 0xb6c16780a70f0e 0x11dc0a282fb0dd6 0x1164103872d0c46 0x15ec5de873d08ae))) (q (q (w 0x1cba103c57b0af2 0x2f22103c20704a2 0x234179424b8962 0x4ec1f186cd139a) (w 0x11f458d84c3097e 0x1bac2f689730c0a 0x81c3968477028a 0x3d2103c73f05f6)) (q (w 0x1c42179c06f018e 0x108c39a84d306ae 0x128c18086050566 0x1cfc2f7830f180a) (w 0x224439884330e5e 0x108c37c42b3840e 0x162415982fb148a 0x1cc42f785410e76)))))) (q (q (q (q (q (w 0x17bc2aa873f040e 0x1cb439f82070e62 0x37e06f86a4840f 0x171c0568aff1049) (w 0x1cdc394872f1172 0x17042e282010b96 0x242159c2070b5a 0x514085876b05b6)) (q (w 0x3443b54091872a 0x24c58d86a5137e 0x25d405a80ab07fa 0x50c296808b04b6) (w 0xfd444880d5016e 0x1bac07c80f300c6 0x22e42d4847d096a 0x1cdc39489d50b96))) (q (q (w 0x1a940f4820a816f 0x1bac1b081430a5a 0xd941e983db0a76 0x7a6256897906a2) (w 0xd9605989d100f9 0x22bc055805311b9 0xd92055c0750116 0x4aa1b2c07511ba)) (q (w 0xff40e788090202 0xd94029805d0166 0x14ec131814f0156 0x14e1a886eb00ea) (w 0x20cc4f682230345 0x2b745e3405d8902 0xd9c15c83610d4a 0x1cb441d853b0292)))) (q (q (q (w 0xd8c0298351040e 0x14c4277805d0566 0x219c41d820100a6 0x167c39e405d840e) (w 0x176396805d0347 0x1094424834312dd 0x1cbc45c8aa50b8e 0x73e2e587370e52)) (q (w 0xace1f284b709bd 0xd8e5e388ab0d49 0x2a404280df014d 0x53c375836304d6) (w 0xd9c159837d00c6 0x12642d68457039e 0x1cb402e8455074a 0x81c02984ef0a76))) (q (q (w 0x14e1a887370e52 0x22c202ec0d30049 0x129c58d40a78586 0x29442ef8b1a8153) (w 0xe6425283b881a7 0x73e2568b1a81bf 0x9ae079840d01ed 0x86459b8b9f04f1)) (q (w 0x130a159c31b063e 0x1c741fa436588ae 0xe9655d8824872b 0x22bc04480930d49) (w 0xb3c1728205041e 0x4644fb80fd01fe 0x22604686eb0222 0x3fc08a82b10255))))) (q (q (q (q (w 0x2a74058804f049e 0x34406686a50126 0x23437589ef0112 0x22618685de809f) (w 0x35417c84971271 0x250429340cd82a6 0x8160a985ff08ba 0x1ca4102847d1185)) (q (w 0x83e396846d040e 0x2462137c26f0fc5 0x46c18f8a1903ee 0x27bc16a42b18582) (w 0xadc2728479011a 0x1bfc1ff85f310fa 0x9215bc4730296 0x5e401242d585c2))) (q (q (w 0x6160c2802482f3 0x92166c2cd0049 0xa0401242d785ae 0xb8640180248503) (w 0x92067c0cf0049 0x169401240cb8196 0x9fe13f802485cb 0x9214fc29f0049)) (q (w 0xa54012417f82fe 0xa8613682a0852b 0x920c7c26d031d 0x23f401243b9918a) (w 0x1036493802487a7 0x9223cc93f0049 0xc1c01244b18b06 0x12fe51d8024860f)))) (q (q (q (w 0x9204ec26d0139 0x2134012405b80b6 0x3e007802489bf 0x13a012c2f50049) (w 0x143cf404f84da 0x59c13e426d8f4a 0x38c06e86be85eb 0x26dc25189408a4f)) (q (w 0x1e642368495015e 0x99224ac5ff02a6 0xc2e15c83210616 0x27b417c855b16f6) (w 0x1edc4a083f908fa 0x54c381885f020a 0x2212190c7b90bfe 0x19e4361856109ee))) (q (q (w 0x59c4db864d077e 0x2f3c151810302da 0x9641268acd037e 0x156c185832b046a) (w 0x1fd44f682e70446 0x1edc3d8845d08fa 0x1cbc03b846d020a 0x1ee42ff8153048e)) (q (w 0x1c0c42f84950642 0x1b2c412424d8f32 0x171451f82bf1346 0x6342208abf10ce) (w 0x3bc4de89b7078e 0xc8412683e307e6 0x1cbc24a87b90b5a 0x1ec425a8153048e))))))))) (q (q (q (q (q (q (q (q (w 0x1edc2ff87770e06 0xa642924247820a 0x146c3d7872f0f5a 0xbc412385150a42) (w 0x31c50742478f32 0xb4c4688306849b 0xaf615e83de860f 0x20ec13288470a79)) (q (w 0xf7e0a389408643 0x12563d489dd12e5 0x3ac3048a8b0d01 0x4145df4525818e) (w 0x197c3db453b92d2 0x15563d387c50a83 0x1c1c41a45798a76 0x1c1c43c84988af7))) (q (q (w 0x15ec29d876f0f8a 0x87429d87c50ede 0x106229dc2eb0432 0x59c57a457b85ca) (w 0x1464384860e8b07 0x3e406380c50762 0xeb42a4458980ee 0xb0c2e28a190b2f)) (q (w 0x13a64e984e88b37 0x213c32686b70b35 0x4f42c481671352 0x269441245898b5a) (w 0x14d40b785968b4b 0xcaa2cbc1db073a 0x17b418081450412 0x96410488f68b4f)))) (q (q (q (w 0x82617d87030b4e 0x17b4104856d0bb9 0x12fa104c76105f6 0xd8435844bf829a) (w 0x16ae1b8801e8b4f 0x34a1e2c2c30789 0x51c25185eb1282 0xa8414640d3861a)) (q (w 0x2afa2d7c5cb040e 0x1cdc5ca81fb156e 0x171413283ad0e52 0x17764f6855d0b5a) (w 0x1ccc24c82c305c9 0x1ca439b88530642 0x126455289ed0916 0x2abc38084fc8bdf))) (q (q (w 0x163420185dd058a 0x17441ab8c0b083e 0x1cdc17582e90bde 0x1bb2162c49909de) (w 0x157c3808321074e 0x24741ab84850916 0x1cdc27782c50fea 0xbc2162c4990e52)) (q (w 0xc842e8c4990586 0x122c24c87290e6e 0xc2c19545dd890a 0x168c585430b865a) (w 0xbdc09b80ba8bdf 0x1cc08b40bb81e6 0x105419f837b06ee 0x1cf41d380bb0186))))) (q (q (q (q (w 0x235c39f859f06a2 0x1cdc22088070926 0x108c2f784b50e52 0x153208bc43311a6) (w 0x2ec06184150182 0x2ee06a84330dd6 0x108c08b8b1b093a 0x30606a843311a6)) (q (w 0x2c6a08bc3f30995 0x127408b84230176 0x45e2498afa8177 0x10cc06080bb0732) (w 0x291205dc49d11f6 0x46c26840c18bd6 0x99417485dd075a 0x1cfc2d682c51076))) (q (q (w 0x1cdc18a821901a6 0x2ec39784990e52 0x16b426840d38e4e 0x151c2d1873285ef) (w 0x17741d682f706ef 0xb1441d826505d2 0x1be439f85ad1682 0x34c18f81390d9a)) (q (w 0x1cbc24c87290e6e 0x34e23687270176 0x1be439f85dd0fe9 0x34c18d81390d9a) (w 0x1c9c05d872f0932 0x1c9c2e885ef08da 0x83e179820e81a7 0x4040688a27025d)))) (q (q (q (w 0xb2a211c4970216 0x8144e6832b0942 0x108c10780d50bfe 0x1cbc375846d05e2) (w 0x34c17c814d0176 0x296c42042058572 0x1ca4103830f041f 0xb2e1ab83530e6e)) (q (w 0xb2a211c847157d 0x9942d685c5075a 0x34c24c8207040a 0x108a165c0bb0e5e) (w 0xeb425a87290e6e 0x124e10385ad0b8a 0xa4c36089c104f1 0x1ca437584c10bfe))) (q (q (w 0xaac2498207096a 0x16b42e283ad180a 0x1264103820504ca 0xd5c1a980d3061e) (w 0x15d2155c0bb0e5e 0xd4c15582cb0846 0x9942d685c5075a 0x1cbc24c8207040a)) (q (w 0x1cdc39484b50176 0x122c55f42ab81a6 0x81c25a87290e6e 0xbb433386948597) (w 0xb2c2ba845b0847 0xc3c25a8265075a 0x8142e282ab0376 0x126406982070b5a)))))) (q (q (q (q (q (w 0x1602249c0bb0e5e 0x96406683bf17ba 0x1094151855b157e 0x17fc165849313da) (w 0x150c37582ab0376 0x9942d685c5075a 0x1cbc24c8207040a 0x1cdc39484b50176)) (q (w 0x211c16540cd81a6 0x17141d680cd0fea 0x81c2d6820504ca 0x2ec397849901a6) (w 0x10a415f85c48177 0xd5c4248457041e 0x2a943948737061e 0x16b405687f50b8e))) (q (q (w 0x1cc424c83c7090a 0xb1402a40cd8176 0xf1c06687270c2a 0x171c55287290e6e) (w 0x2ec3988485015a 0x9e202ac4990b5a 0x22b2066c66d0a4a 0x7bc4b787350a1a)) (q (w 0xbc406683bf07ca 0x10942c8840301b2 0x23940568055108a 0x2a942d684850ab6) (w 0x126420b87290e6e 0x108202ac0bb0e62 0x1541038727027a 0xbc2066c0bb0e62)))) (q (q (q (w 0x34e06a830d0b5e 0x8c07b80430c25 0x115c1c880d3084a 0x1cdc47284c31516) (w 0x1cfc24c85a90e52 0x1541038727027a 0x81606680bb0e62 0x26ec37a86491331)) (q (w 0x31410c86090c26 0xe0c16182b110b2 0x1264394873705e2 0x8c0798205019a) (w 0x1c9c09e80f700d2 0x2ec3988055040e 0x16a402a873f01a6 0x11d41fe804e8047))) (q (q (w 0x81c1508812809f 0x8c39785a90e7e 0x7ec42785a480ab 0x2d0418f845908ae) (w 0xb0c41d8a19027a 0x22c04f40cd8b5a 0x4cc08c805900ea 0x514218886f0186)) (q (w 0x27b4073847d016e 0x116422a82e70446 0x1663758215059e 0x146c04fc05312f1) (w 0x1643fa841108fa 0x269422c83910c9a 0x1cdc22b87290b5a 0x1cbc13285c506ee))))) (q (q (q (q (w 0x1ca406687270046 0x2ec39885ad0e6e 0x146c02940d380aa 0x157c138897902ae) (w 0x175423e80b7017a 0x1ca439b80590fea 0x1662d689a50e5e 0x1cd402789831635)) (q (w 0x204436680c30216 0xfbc05b81450a36 0x219c26384c30a92 0x196c41286af00b2) (w 0x8c39787290e6e 0x2ec39885ad134a 0xd9202cc2c70572 0x28a402c40b78902))) (q (q (w 0x33439380d3016e 0x1ca405d873100aa 0x17bc04f40598e6e 0x8c39780ad08fa) (w 0x15406687270b5a 0x2ec39887370e52 0x274c2b88832813f 0x1abc35a89a30c1a)) (q (w 0x34e2df85490a62 0xb9c1df80a90265 0x1fd433680e50126 0x115422b84b906c6) (w 0x1cbc05d87310e52 0x2a615c81370046 0x19b422081e91635 0x14c4011872f0e52)))) (q (q (q (w 0x2a401e80bb0e62 0x4dc011872f009e 0x1cc4029813b0d9a 0x2a4433403d8176) (w 0xf428d804f01a6 0x33439382c7013e 0x4dc39b872900aa 0x1cc402c813b0d9a)) (q (w 0x129c0e7403d8176 0xfdc02983e0813f 0x1cc458d85ef0132 0x8c397809f0176) (w 0x2a608083fa80a7 0x156c027809f00a6 0xf42e284b913da 0x16409b813b0d9a))) (q (q (w 0x1c9c2d680230e5e 0x2ec3988055019a 0x7a201ec7370e52 0xfec0808b1b0bde) (w 0x2ec398804f013e 0x1b340a280230e5e 0x13e05d87311436 0x2f4319862102ed)) (q (w 0x31c027848713aa 0xe742e2827908b2 0x76c15f899904ce 0x1cdc0668727007a) (w 0x8c05d87310e52 0x68c17880550b5a 0x8c2cc873a8047 0x21406781188047))))))) (q (q (q (q (q (q (w 0x13e21b8116807b 0x1ce2029c6930635 0x193202ac94f042e 0xe64027405985d2) (w 0x157c48e404f800a 0x8e011872c813f 0x1ed2035c52100d5 0xadc36b40bb8ff2)) (q (w 0x33e5f983ba817b 0x8c03d80790f1d 0x157424583ca81a7 0x124494410b8686) (w 0x1b603680f882af 0x1ee2067c709019d 0x97c01141a38412 0x7a62b28894839f))) (q (q (w 0x254a102c19710c5 0x12b42214207854a 0x83e1e687208413 0x2cc410bc2f10f35) (w 0x38c0074223827a 0x38c4848a9c84e3 0xb5404582e10d56 0x6cc08742a3830a)) (q (w 0xb4a087c08507a6 0x1aac042810f13de 0xa3407180dd001e 0xffc37f82a31656) (w 0xbc409c81370dae 0x43c09e8216821f 0x1fcc0468a9c821f 0x7f4595878700a2)))) (q (q (q (w 0x1461ff871b0126 0x6ce2a2818d11cd 0x1fd42af855d05c5 0x25e2151c5ad0baa) (w 0x32c08942a5867a 0x24c09540cb81fa 0x44c02e800f04e2 0x3c083836e8227)) (q (w 0x1a6c00c410780ba 0xbc4355427181c6 0x46404682710557 0x40407f824f020e) (w 0x32c01e83ff0226 0x4640838114807b 0xf4595808b04b6 0xa0c096403d87fe))) (q (q (w 0x82c19e40cb8262 0x2cac07e80ff04e2 0x26441881fd0196 0x1fd42ad847d09ca) (w 0x16b42e28313123a 0x11c423687a70f52 0x9fc01e845508c6 0x4dc087882307fe)) (q (w 0xbc436b403d8446 0x1bfa01ec139007a 0x4f410b803d05e2 0x32e2858418807b) (w 0x29ca083c5a30d55 0x132c1a7410f8bd6 0xbda089c1071056 0x4564ca855706ae))))) (q (q (q (q (w 0x2d0408a848b0641 0x1bcc228889304ca 0x146c2d684b5052e 0x190459a822e825b) (w 0x220c1a988410516 0x58c17c80770782 0x2102098c51b1612 0xd4c5a0843500b2)) (q (w 0xf0444184511126 0x4b401181310de6 0x166438d40598b5a 0xcfc198869d00b2) (w 0x167c35886a70742 0xcec08986bf0692 0x2d7437c801e80b3 0x58c26e829101aa))) (q (q (w 0x1bcc02c8723076a 0x53453741138676 0x1643918113025b 0xd3419d83b5075e) (w 0xd3a02cc6ab0b46 0x44e19d871f0b3e 0xf040118a6506f5 0x141c30c8351003e)) (q (w 0xcec0b181b7067e 0x257a098c0590d8e 0xe7436580e10402 0x5bc37b803909d6) (w 0x14a401184190c32 0x1a9c19f869d0262 0x303402c86c70226 0x35451040e18676)))) (q (q (q (w 0x4c6061840f02c2 0x44409481250861 0x53c0e680b10262 0xedc1da833b0ade) (w 0x496130839306da 0x1974094c84706c9 0x114418f82430ca2 0x1ab2098c13d13f6)) (q (w 0xcc434e8131024a 0x27240ff834f0676 0x203c41589890a8a 0x186400f834d09b2) (w 0x1b1c35386c5067e 0x1ab2092c02300b2 0x98409881250bfa 0x203c30c8393003e))) (q (q (w 0xcc434e834d1056 0x13641a7833b03da 0x150c01189c903fe 0x16436389890a8a) (w 0x32c35386c5067e 0x44c60680e10d8a 0x164363833b067e 0xd3a065c6bf0d4e)) (q (w 0xcec065871b0b32 0x269405b89c28197 0x3862d68485016f 0x4f42598afd1145) (w 0xda089c1630de6 0x186400f811304c6 0x167c03e83b70d62 0xcfc0da834d1056)))))) (q (q (q (q (q (w 0xd3c02c86c70676 0x1c3c2948aaa806f 0x2d4031837b06ae 0x8c12f833b0292) (w 0x7c1db882b006e 0x164363833f0c32 0x44e0658417069a 0xda2092c16315ad)) (q (w 0x14a436284d9101e 0x75407b806303a6 0x8642a280e1024a 0x2204173823503f6) (w 0x4f422884b3156e 0x167c35881130de6 0x6dc19f83310d3a 0xd3c353833b02c6))) (q (q (w 0x8c06580590d8e 0x14443624037806e 0x14343538bb101c3 0x1a9c00280e08227) (w 0x2d240114005806e 0x1e3c5d6851d01c3 0xdc2868113000a 0x1b1c19d86a70196)) (q (w 0x1635585a300b2 0x1ac201bc67b0d61 0x17400740598b3e 0x1760738526801f) (w 0x40a065c49d0411 0x17ac057410383e2 0x44e06e88ba815f 0x15ba092c0d10591)))) (q (q (q (w 0x147c365413187fa 0x6de29b857682c3 0x268a0e6c5391091 0x86c02a41d58a6e) (w 0x15e181805680ab 0x2d020f6c50f09b5 0x50c18341f18b5a 0x42e1ae810a83f7)) (q (w 0x92040c51b0101 0x1364020402582c6 0x58e12980228083 0x8a104c2550045) (w 0x5e4011417b82f6 0x82e12e802282f3 0x8a10bc52f0045 0xa74011421b8a52))) (q (q (w 0x94e14c8022849f 0x8a12ac29f0045 0x924011425d84c2 0x70e0e180228493) (w 0x8a03dc07b0045 0x5fc011407980f2 0x97e14a802282ff 0x8a0e3c1c70045)) (q (w 0x6ac01141a5834a 0x6a60d480228357 0x8a0bec17d0045 0x69c01141c98392) (w 0x7460e88022834f 0x8a0ebc1d70045 0x6d40c7402383a6 0x1fe0da807e831f))))) (q (q (q (q (w 0xa8203ec1b500f9 0x14e42a541b5836a 0x98632f86c683a7 0x9c6163858304c9) (w 0x75a13fc1a90a0d 0x157c2484283839e 0xa5e28d86a6852b 0x15945d8833d0a05)) (q (w 0x11c26442998d72 0x218c0b08bcf073a 0x1a9a14ec07702de 0x31414e829f8b46) (w 0x1a7419888b71146 0xdc355852117e6 0xa22150cbb30f1e 0x1b1417c81a904a6))) (q (q (w 0xcc41c886130ce2 0xdf215bc0d50d3a 0x4a415b83e513e6 0x3dc0ec80c504ea) (w 0xdc28d82a101f2 0xb160ba8bb30f1e 0x121c164c9730d71 0x1a041f284c508fa)) (q (w 0x31413a83f50252 0xb2e01b869d0662 0x121c2e18a8d0d71 0x131c26284e30b7a) (w 0xa840e783e513ea 0x2ecc3c780370a36 0xa964ce82a485c3 0xa92171c9590d71)))) (q (q (q (w 0x86c14c42a588fa 0x2624362866d0533 0x131422b85bf06ea 0xdc19882a50986) (w 0x9a415b42a58a36 0xb8415282790252 0xdc15082cb01e6 0xb140ba8bb30f1e)) (q (w 0x163c2df84e6858b 0xb22165c27b04fa 0x31440f83f513aa 0x131c262847d0596) (w 0x28a4162869d0662 0xdc5d9878f0a36 0xfd415b80f68593 0x1a0415bc0c7018a))) (q (q (w 0x1a7419884570596 0x146c51482c50542 0xf9401b8bb30f1e 0x120417142cb8592) (w 0x2ecc15b878e85c3 0xade34e83310d02 0xb8415b82a501f1 0xb2c2618b210572)) (q (w 0x28a416282c907ca 0x73c5d9878f006e 0xa96355829f0542 0x2f62083c1070d4d) (w 0x7060e081bd0c3e 0x14840b7839d00ee 0x2ecc3c780370d3a 0x1ab408382a50276)))))))) (q (q (q (q (q (q (w 0xc940d282ce820f 0x39c17c88390512 0x98c08382b784a6 0xa9409b813b003e) (w 0x116455941078d5a 0x1cac52580c9018a 0x1b1426c8041140a 0x2f1410c81290532)) (q (w 0x168c3538297063e 0x4f416182a1019a 0xdc34e8331020e 0x9845d9878f0d56) (w 0x12740ee41078d56 0x16b436184c084c3 0x1ae423d835706a6 0x198c07a870506fa))) (q (q (w 0x1e3c2d186a70a36 0x30c1f180730b32 0x27e420a84d7003e 0x14198846d02a6) (w 0x17fc08386bf006e 0x7762ff81dd08fa 0x30c26b83ff12d9 0x156214bc005082a)) (q (w 0x288c0db8a4b1816 0x17ac35c81f10fc2 0x16441338147052e 0x9f40ff85b9075a) (w 0x30c05383c504f2 0x1ab4161846d082a 0x1434e833103ba 0x77608386bf006e)))) (q (q (q (w 0x1ae40f883dd036d 0xeb400f82670df2 0x123c13c827d03fe 0xcc416180a7078a) (w 0x41c35f80370d3a 0x73c129832c83ff 0x5bc150c2f9052f 0x2bac0e742a584fa)) (q (w 0xa9415c832b046a 0xa7c152c2f90a36 0x7fc356814d0bfe 0x5360ee84390f1e) (w 0xae4132895113d9 0x13344e686b908fa 0xdc1ff82630df2 0x2f3c0e741ff8bfe))) (q (q (w 0x156c18542c5846a 0x134c35c847d13da 0xb262ff8037025a 0x1aec35c85611415) (w 0x172415a8663042a 0xd5c1a98359059e 0xfcc1fc837d073e 0xb1419582c907c6)) (q (w 0x7fc00f809100e6 0xcc4353851b05f2 0x31c08386bf0d3a 0x54c2ff80c3018a) (w 0x77421c878f029a 0xeb408a40918b46 0x20ec0f882651126 0x146c25186b90b5a))))) (q (q (q (q (w 0x134c23e85a30d4e 0x1ab4161869d0662 0x10e43c780370122 0x4560ee81070d7e) (w 0x146c29a89ad0739 0x209c2fb86a700ca 0x7c2d180730272 0x1a7419883e307fe)) (q (w 0xb0c0a680c5018e 0x1e3c01b80910d5a 0x77408386bf0872 0x4e44138bb683bb) (w 0x1b84151841283ff 0xb0c41d8265075a 0x854449829e842b 0x20ec13283ad1382))) (q (q (w 0x4542f586b90b5a 0x1ab4161814703ba 0x1a74198814d0122 0x41c35f84b5006e) (w 0x1c42d5409188da 0xcac4e681cf003e 0xbe40a288b10572 0x148446a4071806e)) (q (w 0x273411a81cf003e 0x51415c82750656 0x244363807105f2 0x1a9c421829680e3) (w 0x51417c80710b46 0x2ca41524071806e 0x16a40838005087a 0x168c3538091028a)))) (q (q (q (w 0x1c62f6807108aa 0x190c06c88010a01 0x16b41768669056a 0x45624287f50b8e) (w 0xe7408a83090359 0x1ae424287f50b8e 0x24436386ad00e2 0x1a7401b81070d7e)) (q (w 0x36440041158662 0x10520a6c2790df6 0x11540a680c3087a 0x94c19282b91076) (w 0x168c353817302ea 0x171c2d48005039e 0x12140a287f505ce 0x41c35f80710d72))) (q (q (w 0x1b1c01b83310d3a 0x5bc14f40058122 0x163568115000a 0xbe414d8b050211) (w 0x1ab4002878f00e3 0x24f42cb86f4800b 0x1c54062860f0c12 0xf540338bf30d6e)) (q (w 0x116411341098586 0x184c32886f50486 0x31c06282b50c12 0x4f416181291496) (w 0x1b1208ac3830432 0x1a9c08a80410532 0xac410c81090b46 0x1e3c06688590706)))))) (q (q (q (q (w 0xcc4002813d0b32 0x24436380370d3a 0x1635581070d7e 0x246002844d0f1d) (w 0x35424e88fb0d55 0x253c607410781ee 0x454188831c822b 0x1a742d6884f1126)) (q (w 0x97c17286a7006e 0x204c35c4037800a 0x14039825f006e 0xde356810700ee) (w 0x9540aa82d9065d 0x97400280370bfe 0x41c03b8073003e 0xde00282ee803f))) (q (q (w 0x1401b803d0d59 0x14155401f803e 0x100c3e686c2806f 0x1c741ab836903da) (w 0x5360a88914820f 0x8a0a8c08504ba 0x974011c1a90436 0x72434c803682ab)) (q (w 0x168c3d34173805e 0xa0a0e4c79302eb 0x82c15b41dd84a6 0x58c03d80b483db) (w 0x1ec2d34087810e 0x2d405880930f4e 0x4403e420b8296 0xb407f81108023)))) (q (q (w 0x1e9c234801100b2 0x25c0f980930296 0x125c5c840118e3e 0x7cc0088b1508be) (w 0x26404b87a70e3e 0x1664928ada8023 0x164413482671096 0x1f44434886302de)) (q (w 0x1f8c10985a30572 0x7d43d387b70f22 0xbc01682f10422 0x2d403187a70042) (w 0x82c00887a70b4e 0x52c0588093016a 0x52c05880991116 0x118f4e)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,80273342496821),(4,170161456337575601869779096912309474443270),(5,16644776003),(6,1805979735667294212),(7,10000318516),(8,5111724357823105355588994356707432),(10,119860593524869),(12,119860593524871),(14,119860593524883),(15,1013428123457339524),(17,1040428281952796712),(18,5192928266292544578402458415448116),(20,1148544913942167745),(25,17047003262),(26,14295801997),(27,9798992004),(28,66523675041828),(30,4362502177),(31,3173137251242355195924),(32,544992186538917895),(34,257511477366028790703046410246),(39,136904298946775),(40,614086268352024416779641086072),(41,35738289020960),(42,572014334193311791),(43,927844338314166416),(44,17282032966409831068245887240605073412),(45,140200685658164),(46,10134519894),(47,1148544913942167758),(48,125354057506916),(50,144294180267732053650733324581469654499332),(51,47831507533831),(53,544961945942671367),(54,22542136016901),(56,2040001),(58,15436669071),(60,79723788034088),(61,79723788017704),(62,75325540171817),(63,9664798761),(64,563016480653418504),(65,876630),(67,7674624745369370665000),(68,17181958363),(72,80273342496888),(74,8781505959783715446919),(77,127007955738767),(78,623988277804234894565006475317),(79,572025879065509935),(82,2435204417556077133828),(83,563000535318700052),(84,122060489285825),(85,8486398587000874860689),(86,563017030140936269),(87,1148541614803247264),(91,1416267481563032150045984118791972550156320800),(93,9150548896857805537302),(94,139103322144784),(96,140202833731774),(100,2535541388632694783153534759567392),(101,122609976574048),(102,38388006936217794929762357),(103,172881056776406523952251127530316598870034),(105,9150242665829321605160),(111,1148544363515281623),(112,8560329651540653170728),(119,66525822763049),(129,120409476784302),(130,16980385985),(131,2555883222683184024679523463741444),(132,170158797496146445116884420550341129740320),(133,572025879065714767),(134,1843419),(135,9408852908468806017232),(137,1212563),(138,314473646126955815360006520848),(139,8486515704233572622542),(141,59927746158624),(142,1004423675800354956),(145,869298643609600052),(146,981903480318443653),(148,563003285842657312),(150,1148541614803255489),(152,112712895045768),(159,53332488495121),(166,1013406682913538184),(168,1013389639879270440),(170,1040421683607961640),(171,3173159772537013551108),(172,213861857525859),(173,1026879545892315177),(174,16980222145),(175,1148541614803321039),(176,55528894357545),(177,97318390079528),(180,5152286703870634715870868393869454),(181,463926289976598566),(185,7932847639952155000872),(186,16913309820),(187,10773348923201055662084),(188,95118829191208),(189,95118829854760),(190,125905692565544),(191,90718635196456),(192,1459221260285812740),(193,9187491979584291397839),(194,101166680678452),(195,68725651234869),(196,29140346839060),(197,468410098394669092),(198,68727664648261),(199,1026915284113858601),(200,164714279950016639465063052577125869699076),(201,76471679389625042964070560),(202,923334141616988300),(208,1324083581899038726),(209,117656200593472),(210,11745419304),(211,11208286248),(212,15503515688),(213,127004801294376),(214,3910998008641085620268),(216,534854476883333206078308917289),(217,4612235524109293625421),(218,1116998273119723561),(219,4021840609816753848364),(220,140202833830081),(221,51133398310982),(224,20771337627079353500935763046810386440),(225,101716705206312),(226,139652271947900),(227,128105521143848),(228,138546787590249),(229,126457663250599),(230,33551455035463848864268334),(231,12953460776),(232,8560118009300832780328),(233,2555858464184223903071265800699922),(234,32946918338680239438708780),(235,8560118009300832550952),(236,468427692728123400),(238,1044941227563221032),(240,468430991934496847),(242,37480611406061045989883948),(244,140754603008193),(245,3837377684776531107872),(246,968380033495343144),(247,572024229798355023),(248,572025876515356719),(249,102266259734690),(253,77077138351540447627845684),(254,936843840987472014),(255,122106193817080500771586065),(257,999917878961782916),(258,91815999348777),(259,69826370838587),(260,11879686184),(262,16980410468),(263,4095636603756207259692),(264,1067474069577007252),(267,15638241320),(269,15638257704),(273,140192095043617),(274,633902075611568394063201288385),(276,932349587209011350),(277,8818507533770757832839),(278,77077581316609641717039266),(279,12953526324),(280,77378373754329416970027168),(287,35738154803217),(291,1013427576855535702),(292,11879702568),(293,9408771827179080302737),(294,29140413915141),(295,16711622696),(296,17114521793),(297,12953526312),(298,106115287646248),(299,8117436684477937098892),(300,106115355779234),(302,11879456808),(303,12415565864),(304,9445746394417134739649),(306,69827377856572),(309,2150175605558739445819580080193558),(310,14228062310),(311,1015915),(312,38388006927186405009727496),(319,127558852591656),(320,846777896022474804),(322,17282032914403956932462165568325222404),(323,163422896224259110650398244873),(329,1153027618351874100),(330,4686022491058282971183),(331,1153027620230922280),(334,20771337627079353574700221342639341572),(336,140750441676840),(339,17114521766),(342,9408515074717494558790),(344,562985691106353184),(345,17614096554156082120668584334258864148),(346,1769950940997263366),(347,968380034569207848),(350,15089999660526313381934),(358,106115557187636),(359,106115557081250),(360,88859885128367218314510359),(361,103915527094324),(362,12684992564),(363,106115557072948),(364,12953559092),(366,1139516821281816738),(370,1876020),(375,14429986868),(376,1744948),(377,3556950021),(378,270245117720600596),(382,490925348289355796),(383,38387158331941711203450884),(386,140200551743650),(388,572025875709927444),(401,262470492037476332792856092678),(404,468418346275315733),(409,3837386676580475330592),(411,6308945987),(418,468427693399597064),(419,1459221259950268420),(431,59928820097061),(432,1745043),(436,311992023466418580665611681858),(437,7932847617959237525557),(439,7674638256168252833927),(440,53327656263688),(444,15101206595),(447,1153045214162190541),(448,990898032773185684),(449,563003284097843253),(454,66527634972742),(456,15053020595190753755202),(458,1787985682753929225),(459,69826370871355),(461,2576175538225075449395465035399212),(462,68723436593188),(466,20771378196846996932004104413680877612),(467,572025879132741702),(468,314474552821482664165749669932),(469,1148535566079869062),(472,122106193731489567057715232),(473,1153052362061488304),(476,140200685781044),(478,1015875),(480,66525151658025),(481,2576128482901764983543865538682886),(482,563009331411722260),(484,4686022491057880162372),(487,1117016417478754424),(488,2040022),(490,15089828501749435277344),(491,127558852731015),(495,140752589668557),(499,534854476883333206077973372969),(500,2535563673064706809001754929471520),(502,563003284902903825),(506,218257487446025),(509,122060220670106),(514,1787965338097467410),(515,1751951388109856789),(516,77379554490089505471111188),(517,2515281263461018213571061480964128),(518,14429610036),(521,38388006918186353922916405),(524,1026874047126208553),(525,106115221471367),(528,53332153065504),(529,1571791458552725550),(531,3557031941),(535,14899962069),(547,441403896880578610),(550,2039860),(551,2576175536713659902444099661742140),(553,8707854109071898083461),(558,1013431976714698945),(565,68726725271643),(571,17114554581),(572,869298093987987508),(573,1842020080779714564),(575,262473514794756239832709087236),(583,4362240017),(586,118211728646270),(591,2039932),(597,140204712845519),(600,1148515222631358516),(607,1013416031379800116),(608,13503588686185123004494),(613,123709488275664),(623,869289297223893044),(626,119860996194508),(628,551278538441917069414191843611657147613216),(636,314474552821491685659997913148),(640,563017027187785773),(644,1044962121573064870),(649,16711680064),(657,140203236565190),(658,144295842370696156140246871918623695454214),(661,1153061707440685272),(662,999917326320287889),(665,69825901322327),(666,68726724976693),(669,4686031507602916499503),(670,32947139726638968994381890),(671,16711688354),(672,1135030815450693718),(676,1639370194458083372),(681,77077212210552893074104390),(682,138546787385430),(684,38387896237737305700835372),(689,1648386740299874350),(697,1144045712428351662),(698,69827377741871),(700,68176164077632),(701,53332085735465),(705,4021858611570007154696),(708,21104029996760417799292325662235729961),(715,13429792686745225437225),(717,110016861820443816769265708),(720,562985690569449504),(733,1013422626436186257),(739,572025878663061551),(742,47833252274185),(743,4685972948162437439538),(749,14228258825),(751,140754602909886),(753,9150598491986426708088),(755,4464607518428148318249),(763,35738154770449),(769,1751936540138848260),(770,17114456257),(772,1787965337157812228),(775,1823994134176776196),(776,3318039),(778,572010485164728385),(780,57181114761233),(781,2662705),(782,3252501),(784,37782953708079925550268453),(786,3252503),(787,544996034964398118),(788,16980574328),(789,3219739),(790,3350817),(792,3219749),(793,3252517),(797,3252519),(800,3350823),(801,1769972931565568044),(802,1787960941393371154),(803,1783483730447679532),(805,1819512527466643500),(806,1842030525603495980),(811,468429889805295621),(812,3350833),(814,14499618272979467206722),(815,15101255893),(826,3252549),(827,3318085),(832,14610298737421724516418),(833,1801492083522560018),(834,544994935452770340),(835,1751969531729395758),(836,262472305868950137102397882384),(837,14647106646730057334788),(838,3318097),(839,1013431976379195590),(843,3318111),(848,311992929976338370547801489474),(849,1580799754298769412),(873,88859885128367218314510342),(880,14905541226988472623148),(888,62871226962398830050476096),(893,2150098844208105591415719610859524),(894,1010196854899879905402200621122),(898,468429890140667909),(900,468430988847120391),(902,140204712632482),(905,2751643668),(906,2150098844208105591415721020260358),(907,1117012568181407864),(910,6912925715),(912,4095636594410358423596),(924,554003234286264358),(937,3837377666631099293704),(942,17282012711237326575327518455906025508),(948,6509740049),(949,986405427121127564),(956,1787980734951243780),(958,1144039658134380649),(960,125358553636969),(962,495453140528414807),(963,999893686149103761),(964,468430992672546863),(965,3557064723),(967,1116972980930379896),(969,1135032458745421929),(971,140754603008190),(977,3837386691975114670089),(985,47831507435527),(992,468412297619251205),(996,126459139006569),(998,123616465476733269268643844),(1003,468430990793498671),(1012,17114652897),(1016,56631157776466),(1017,1117016417612955768),(1018,69827377741886),(1019,1135033558257049705),(1020,56631157776406),(1021,262472306053458114634320543810),(1022,140203236565063),(1023,1013422079700615318),(1026,5838733319),(1027,140203236532443),(1029,495453140528439366),(1030,1116981226327769152),(1033,17114521784),(1036,12349259839),(1037,2875675),(1038,2072696),(1039,8191322699826899189768),(1041,2072628),(1042,262470492037476332793191841836),(1043,68723839180817),(1044,17114833127),(1046,2150170653798176453410861072367660),(1049,69825498669118),(1051,1144045712428294318),(1053,69827377725500),(1054,572025878327337013),(1058,572010484829143110),(1059,68725852823612),(1061,2150190453584585897409895756611588),(1063,572025876515348512),(1064,16980336855),(1066,5192886188119268683924570050511010),(1067,936845489248256136),(1068,562985691106377760),(1070,1153027619828400290),(1071,123708011643042),(1073,55528894308390),(1075,69827377856604),(1076,454896551270432809),(1077,53330676187144),(1080,8117414164280642846865),(1081,9445746394417134674080),(1084,57177826205734),(1085,16980426854),(1087,4538191810746502094868),(1089,56630687858729),(1090,11953958589105315053572),(1092,9445746396066469290144),(1094,16913473660),(1095,8707709976289488437393),(1097,563017030409134125),(1099,8560329672983143260247),(1100,17114710238),(1102,140203706245310),(1105,2751725590),(1106,572010485164728352),(1107,29139205685253),(1111,7674638263316085088398),(1112,563000534983155732),(1114,53332622442513),(1115,2751725588),(1118,1134986279256858657),(1119,1040437078246555688),(1124,1153060607929049209),(1126,4058752127208035762198),(1127,29140413874181),(1129,1040455223477985487),(1132,140202833797313),(1135,314470321470415540720478142508),(1136,468430992404308006),(1138,6308945939),(1141,9445746394417134690464),(1146,1153061709319610530),(1147,12752224443),(1148,140200686059686),(1152,56630687973398),(1154,140754603008222),(1157,56631627538470),(1161,141302344679488),(1166,69827377872958),(1167,860256254814593077),(1169,4685972947612547407904),(1172,3173137230899041058820),(1173,1148541614467752086),(1174,10805051408),(1175,1117015317564457080),(1178,468430992672219143),(1184,1153045214564819104),(1188,8389484636),(1190,1117010915222388856),(1191,69827176046639),(1194,17181958366),(1195,17114833118),(1197,109408386940936),(1198,14429986982),(1199,32038895664264827462058000),(1200,2435204416456364179460),(1201,1071983716719779985),(1203,140754602934479),(1204,16980377696),(1208,32038858743756181790359570),(1209,17114579137),(1210,932341890627543180),(1211,84030527453283572114432018),(1212,14899929286),(1213,999917321756213289),(1214,17114652894),(1215,486445391383175204),(1218,468430992672809039),(1221,69825095983126),(1222,37480611536681379444654146),(1223,96114288681857373589422126),(1224,14429962406),(1226,69825297129531),(1227,141295700901952),(1236,571992889958408224),(1242,1153061707238965410),(1245,4649056922773817245740),(1248,8214690355266556165292224770646037),(1250,1148539963723579554),(1251,57181383213061),(1254,1153027620231151761),(1255,999917878961684551),(1256,7674638256168252850309),(1257,122408425186410819356295234),(1258,119688342092277903713206338),(1261,3837215527148640845832),(1262,122609976639614),(1264,123616502437752869096587270),(1267,495453140528382039),(1268,563009333156831302),(1270,69827377872990),(1271,936844940499099788),(1272,6493974569610130817159),(1277,3837386693622905561120),(1278,563007134804754509),(1279,105561505751093),(1285,69826371084375),(1292,563017030878896181),(1293,6510329873),(1294,1153060607593250989),(1297,2576128491667288936085707345477676),(1298,55615273738284145050394711),(1300,68725986926624),(1302,262471701406067351385574752260),(1303,56631157776435),(1304,436899747497435168),(1305,563003285842878496),(1306,69827377520690),(1311,563017029805056045),(1312,123153825849411),(1313,5839020054),(1316,8120721449),(1317,2150185501824687082370019671310342),(1319,1153061708313141438),(1320,140754602811582),(1321,14295203907),(1323,2147647505),(1328,1148541614534877319),(1340,6979870728),(1341,1013431976714764496),(1345,923334691372802184),(1346,563000534513369133),(1347,1117020816129425449),(1348,8486502191785355886726),(1349,53332622811168),(1351,139648111247486),(1354,32040297616812779986280454),(1355,53330676359190),(1359,1067410293070250020),(1361,262470492332655769768214151186),(1362,572025879535558743),(1363,1134986279256858705),(1364,722987208486467894123423760388),(1366,247607957531442167461206704134),(1367,32038674249289998237229062),(1370,572010484829118496),(1371,53330676514864),(1372,454892702778335252),(1375,32040076413534073967444034),(1376,69824827506767),(1377,119687567288493311217205314),(1379,441397847553171506),(1382,57177826205732),(1389,2109623158496576760461501847879684),(1392,9445746397715535364256),(1393,292763115857453076),(1394,53330676531248),(1399,2545947948336036331526),(1400,14429765695),(1401,572013783833829438),(1403,7305658333200229924999),(1404,2150190453584401461496005454520324),(1406,11140587543),(1407,69825297096763),(1409,141304223498304),(1410,12752191651),(1411,1639370194458026028),(1414,104465954029703),(1415,69827377356839),(1416,68726724984883),(1422,14905446628856040955950),(1429,12819202210),(1430,88859885128368867581952006),(1431,118478567708927282362253318),(1432,2089185),(1435,292763115857379348),(1439,9335065933273747808416),(1441,88255274419400942389723140),(1445,136349576364152),(1446,12349440150),(1449,1116971880478941217),(1450,2150175607069896720337864199553028),(1452,123709890871443),(1453,614085362469514625425823940728),(1454,4362256401),(1459,138548599619708),(1460,15503581334),(1463,94569141387414),(1464,37480611406062145702838309),(1465,468427692258238472),(1471,837764099563708551),(1474,32989308690452),(1477,1035933475532513344),(1484,8191129076934129139854),(1485,35736879530001),(1488,77380403053827703516528760),(1492,1026926276277772352),(1495,140203303690406),(1503,16980115520),(1504,139103723774005),(1505,727940178934488086356751859717),(1506,53330676531260),(1510,468410098126192657),(1511,454892702644117512),(1514,136349106503689),(1517,57181114777617),(1520,55531914207237),(1522,8191250689517230932103),(1524,3837386693625053306912),(1525,3837377666631099293701),(1526,127006345199751),(1529,29139809861637),(1531,10847153946333620658216),(1532,11953958589105986699334),(1533,1842008535035191302),(1536,2515281263461055165612601259868192),(1537,307041169856085833995996643360),(1540,15503704199),(1541,56631157776391),(1545,53330676203528),(1546,17114652865),(1549,3173213815732541898756)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2715479 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x202a010c2170afd 0x9240f940938aba 0x179447a40b18412 0x60e21b81828297) (w 0x82e2a7834909d9 0x2212109c25706dd 0x3445a542158cf2 0xd841098036844f)) (q (w 0xb6016807c8493 0x5da12bcbc110f5 0x99c1ce8279004e 0xa0e3188643057e) (w 0x9a457c804715b5 0x5bc55c870501ea 0x3d214cc86300ee 0x1d8a021c0430092))) (q (q (w 0x14740d84049982a 0x11d41a484148363 0x3fc5bf80908537 0x4be097813301fa) (w 0x75a14fc3a30d11 0x2e120ebc1a90436 0x1e44f842a3857e 0x1e1c04881630116)) (q (w 0x27a048c14306c2 0x1e24416409f85d6 0x237c2ea880b13da 0x302a152c5ad09b2) (w 0x14543de42ab890a 0x16c012828a858b 0x137a012c2fb045e 0x16e16b8123034a)))) (q (q (q (w 0x7a164c9690f89 0x118400a8019003a 0x4143af401f88de 0xb2e50e89b4820b) (w 0x85c2a882090b09 0x126c5308a88842f 0xdf40f0810685af 0xd5c3d189fd138e)) (q (w 0xb5a170c4d90a2a 0x10cc34785e107b2 0x54c4a042d78936 0x8c60a9823085c7) (w 0x7400c8015006d 0x4c00b8004802b 0x16042a78a868033 0x48c12c856d0766))) (q (q (w 0x9458282cd00b6 0x6200ec2fb045e 0x23ac00a40198036 0x982012c8731112) (w 0x94c42f405b8866 0x9621980248247 0x1644201824d1459 0x26c11942618fe2)) (q (w 0x641188569035e 0x6be012809b85f2 0x97c0d380e9051d 0x5dc31986b281d3) (w 0x8ce12f88128463 0x28c2166c445088d 0x13640f583690376 0x172c2ce8421041a))))) (q (q (q (q (w 0xe920f5c51506ae 0xccc519836903aa 0xd5c1588a290842 0x52c00a42ed8a2a) (w 0xbde06f86ff0956 0x11f406a89cf16e5 0xc0e50d876900e6 0x194432e8be90505)) (q (w 0xac409482190486 0x4f4161838310b2 0x28a418182330253 0x1dcc3d082f70f4e) (w 0x145409e85a9087e 0x12dc5fc42338f3e 0xaf433a89e70192 0xda41c8868103a6))) (q (q (w 0x1e9c1998a291466 0xd5c38e81eb0842 0x145409e82330f32 0x172c3d087730f3e) (w 0x1f6a0f5c79b0ebe 0x8c42cd423390f6 0x3042ef80148463 0x26400a42bd8bd6)) (q (w 0x4344b3801485ef 0x126c086c5eb07be 0x118c1f984e4860f 0x51c1ef852b09aa) (w 0xc2e21d84a30bd6 0x2aba183c30703d5 0xc1c1854311843e 0x9440f5c1eb0b52)))) (q (q (q (w 0xc2e2e58494860f 0x73c2f6825310b9 0x1e7200cc01903d6 0x23e417281971216) (w 0xc1c3cf879904aa 0x1b7a00cc1eb0032 0x119c16541eb8286 0x52c3868015094a)) (q (w 0xf1212ac5e50956 0xe72165c2a3036e 0x26ec2d883078462 0x90c1f682cb018e) (w 0xc6c10c82830ca2 0xb0c09e82b1156e 0xb2e25480148507 0x2412190c1a9054d))) (q (q (w 0x1412196c5eb0936 0x86c197c5650352 0x2d200cc0190663 0x2d60a1808b02c6) (w 0x6ac03c80e515ed 0x67403540e586ce 0x58e49a892880d7 0x520d5c57b0031)) (q (w 0xbec3b7433b87be 0x171410085c0867b 0x10fc06a842c8403 0x4f400c85a91146) (w 0xcfe2e589dd0f36 0x1684084c2370211 0x1e84161813d156e 0x255c3d387990ee6)))))) (q (q (q (q (q (w 0x8de00c833f0f36 0x220c38e8aef116d 0x8dc111c22300ce 0xcfc3cc879f0ee6) (w 0x52c16542378032 0x1e9c2f286ff14a2 0x4f4176414b861a 0x1e7c3b987a10b96)) (q (w 0x1e6c3cc82370296 0x1e7c3b98223067e 0x52e00c833f0f32 0x16a4111c1b51025) (w 0x15ec00c830f046f 0xb2e00c879b0f32 0x1e84158810910b1 0x20a43d382cb0ee6))) (q (q (w 0x1e6c09e80190296 0xb2e4be814a8213 0x9045cd865712c1 0x7ec25889628483) (w 0x19c47282410dae 0x6ac1868c09001e 0xf43ce84c308aa 0xb2c23e810905ca)) (q (w 0x1e6c00c87730dfe 0x434084c14b0aca 0x6429081090946 0x424185875e8213) (w 0x1dc1a28260821b 0x1dcc3d0897308fa 0x4243af879f0a2e 0x52e1d087990032)))) (q (q (q (w 0x25cc14981210771 0x181404480150296 0x1e6c2f686ff021a 0x17b40f481090ebe) (w 0xb8a086c1090ebe 0x3bc0f0826108fa 0x7446c879906ae 0x30400a83a107f2)) (q (w 0x1e7c28b82fb0372 0x17b43b987a10b52 0x42408680190ebe 0x17b41808a4e8033) (w 0x1d7c08680190aca 0x1cc14340198212 0x44407e8004803b 0x11d4046807900f6))) (q (q (w 0xda002c25d1506 0x4e00d8013002e 0x131a00bc3f506f5 0xb3c447401b8816) (w 0x15f4105856b0802 0x1f242a8817d042e 0x17b40e780190a1a 0x30600989c503ce)) (q (w 0x3f60ed81d50a69 0xab426c85a30fa1 0x25e41a8859f0fb6 0x7aa084c01901ce) (w 0x138427182ad0c32 0x16c429a80270462 0xac44dd839d0546 0xb0c18f831b0432))))) (q (q (q (q (w 0x24b2013c1370b96 0x105c041802717b6 0x25e403a813306a2 0x9e08480e7061a) (w 0xab44dd84d9060d 0xfc06382b10aa6 0x1d8c16183330636 0x42401387bd04a2)) (q (w 0x1d40058133026e 0x39c4bc842d06a2 0x20c2e585a9061a 0x72a013c321082e) (w 0xa0c5c5403f8ad6 0x1fdc162851b0182 0x20c00c859f0b96 0x14341978027082e))) (q (q (w 0x9e00c82f1004e 0x94196811f05ad 0x6401385eb1256 0x2ac4bc4027846e) (w 0x9e12880268157 0x12bc01382f10031 0x2ce17b80b2804f 0x2641fb825d10ad)) (q (w 0x76400a80630bb6 0x1e9c4c688510742 0xada060c7730f42 0xc0c3af892d039e) (w 0x1ea43b987a1019a 0x2a0c0594109804e 0x30c08940b38286 0x1e403d80f9006e)))) (q (q (q (w 0x974086c0b300c6 0x131c1f183ef0dae 0x4243d380c110a2 0x10fc3d484870902) (w 0x30601384b50b52 0x3343d388510219 0x1dcc3d080270f52 0x42612e84c507c6)) (q (w 0x4243af814f056d 0x30450d86d704ba 0x2cc1fb80148183 0x1b5a084c25d1506) (w 0x4f409d875f03da 0xb72060c0c1026e 0x21fc2ec410d834a 0x5cc0e841138ba6))) (q (q (w 0x3342ce87a6823f 0x9c3d487730f42 0x73c08f81dc8243 0xf5c090875f04a6) (w 0x1e0428a879f0352 0x792060c0c10a1a 0x12b45cc411f840e 0x39c1fb809903fa)) (q (w 0x179a090c0130286 0x7bc2ae83550b0e 0x5407f82288297 0xb7c428815d0326) (w 0x9ea0aec013028a 0xf220b9c27916e2 0x5b40ea8677068e 0x165c1ce88690d6a))))))) (q (q (q (q (q (q (w 0x76c1338535057e 0x5f622b84590b5a 0x2140458305025d 0x24d406d412f8026) (w 0x4260a181088327 0x2bda0d5c8b50dc5 0xa9a0dcc079034e 0x25e42578899007e)) (q (w 0x1fb419087ed095e 0x70c2b983b2807f 0xa4414681a5038e 0x24bc256838305ce) (w 0x21520e1c0e70b96 0xa340d281c7106e 0x40400980b10522 0x1d448f813501fe))) (q (q (w 0x172c07381c30862 0x2c40d4836a8163 0xfc2e580b18c02 0x20743f584b5061e) (w 0x39c40c8382807f 0xfc446803f049e 0xc3c111403f903a 0x26a411e84e8826b)) (q (w 0x1fb4427831f0762 0x1f7c161813d026a 0x17a44aa41358f1a 0x16643d489dd0387) (w 0x3e406280ce838f 0x1dc0e3858902de 0x9b43d087730a32 0xfc22c81350b32)))) (q (q (q (w 0x167c3f5403f827a 0xfc24f87a5007e 0x33e25781c2807f 0x13c00a83f906fd) (w 0x13e21b81830bf2 0xfc22a85990f36 0x129c055852c826b 0x1c5a055c0130286)) (q (w 0x132c1fc83f3022e 0x1f0c3d2843309de 0x49208bc135007e 0x234c24e8203085e) (w 0x1e9421981170fb2 0x4c09a803f0f86 0xf7c59f8014807f 0x45e2f9849d028e))) (q (q (w 0xcea09ac079006d 0x2be0a380af0bd6 0xfe400a880701bd 0x295a06fc10f02be) (w 0x14fc3af410f8276 0x57e01f85990026 0xc8a0c1c2c705e9 0x6aa0e1c35506b6)) (q (w 0xac1a341ab8276 0x72e0a282b6838f 0x53e16d814f10e1 0x1db40e5c1cf0395) (w 0x147c4bd41d5807e 0x11f425b85a30f9e 0x2f944bc41e78f4a 0xff4046821283d3))))) (q (q (q (q (w 0x1b8a0f5c013028a 0x7b60f581ab8356 0x23c08c8b69059d 0x40403a83db0e2e) (w 0x39c4bc83fb0266 0x4c068814505f2 0xdc17c81e88233 0x1e940a28119129a)) (q (w 0x46622a803f0eda 0x63c01d819500fd 0xd2c08e82cf05b6 0x4c0a280d1011e) (w 0xec0f680368077 0x79c2d18119125e 0xfc3b687a503aa 0xd840af84550f86))) (q (q (w 0x70201dc15f0f4a 0x71c467407f873a 0x4c45ea408f868e 0x4c091411980c6) (w 0xfcc0548716823b 0x17fc22a82e308ba 0x127401d803f0eda 0x115401d804f0076)) (q (w 0xa2408683268077 0x4c12980e705f2 0x13e0d3828e807f 0x2a623a84650029) (w 0x544a6812f12e9 0x50c059800500f6 0x11f41f1825d08ee 0x4fc26184c70dc6)))) (q (q (q (w 0x1faa086c13d0076 0x1db42e5859f0162 0xec05340b18f86 0x30c08687ec8247) (w 0x1fb412a87eb0246 0x4c3e1876d0162 0x1f3a058c1cb0f4a 0x1db42d1895d040a)) (q (w 0x48e4af81be821b 0x1fac41e88130fd9 0xc3c0da803b0b3e 0x572058c0b1021a) (w 0x1e92086c2f901ce 0x1d44bc40b18162 0x4be00981f280eb 0xb4a098c01310b9))) (q (q (w 0x4c167413f8026 0x57e009825882bb 0x2dba0c7c0131655 0x4c11641958026) (w 0x7560098786838f 0xe020f3c0130a59 0x4c25f41e98026 0x246009809083db)) (q (w 0x1e92009c0130491 0x2c42ff8153004a 0x17fc02d40258eda 0x7ce24e81e682a7) (w 0x11b406f883b0fd9 0xb0c058803b0866 0x18a43f587a5004a 0x39c03a8132804b)))))) (q (q (q (q (q (w 0x66c02a81be80eb 0x144c03880248163 0x96c0ea4071804a 0x1e9a06fc4a70156) (w 0x16642ca87a9107a 0x33c038803b004a 0x3fc0974025804a 0x1c60a083d48077)) (q (w 0x12243fa85750359 0x12e42028ac2819f 0xfd45fd886a8267 0x28cc2418ac30722) (w 0x25401d419b827a 0x27445a5878f0452 0xee1fb809903fa 0x1ed43ec84850175))) (q (q (w 0xfcc5d04095804a 0x11f405d41fb8726 0x1c5a05dc02508ba 0x2ec1fc87f3085e) (w 0x1f642ff846d03f6 0x1fb43b680950f86 0x178c1fc812c812b 0x7ac5a940bb8c0a)) (q (w 0x464092878f01ee 0x1f0c21e83610152 0x181404487170176 0x943b680950bda) (w 0x2ee06382fe812b 0xd44389821b04fd 0x1ed43f68485084a 0x1fb424280bb004a)))) (q (q (q (w 0x943da84ef0f1a 0x2543b68c15012a 0x7ec11380568177 0x11b4131815f03d2) (w 0x4662ff80250136 0x25405d87c3101a 0xc9204ac7a50eda 0x69405dc14502ba)) (q (w 0x3540e782530512 0x4b63b6809505f2 0xb6c04b816903a9 0x98c4e6803b02ba) (w 0x121455281ab0ab6 0x1ed425a82f90fda 0xdc43714169828a 0x49438b878f03d6))) (q (q (w 0x5a430285df0152 0x12d421e82f906c2 0x71a0fec077004a 0x7a414d832b150e) (w 0x18142ef80a90e2e 0x30c0a2836102d2 0x12d421e82f903fa 0x7ac3c74169804a)) (q (w 0x71e05481250e2e 0x4ac04b8103025d 0x2a40e38101029e 0x5241b0803b012f) (w 0x2a940d5855b04c6 0x5a42f687ed090a 0x354096859f0fd6 0x1db43da809505f2))))) (q (q (q (q (w 0x40e01284b5087a 0xbe41958b6902b9 0x8a402b412b828a 0xbe4131815f01fe) (w 0x159c01d4057828a 0xd840a282f9012e 0x121450d403b80ae 0x17b401287b50fda)) (q (w 0x15c095803b0dc6 0x35425a843d0206 0xee3b68025012a 0x25e2ff82e316b5) (w 0x13640b78a9f0449 0xfe42d187cf150e 0x7ec04b84a30fe6 0x17fc3ec851908da))) (q (q (w 0x20342ff82970232 0xbe406a803b0f86 0xee3d2876d012a 0x25612981a903a1) (w 0x11ea04bc81d0fd5 0x11641c8826b084e 0x4f42d688a503de 0x18c0848bd48207)) (q (w 0x1e943f684771826 0x66a08cc7c30076 0x1ed43ef878d1452 0x4ae01d813d004a) (w 0x6ac096c0d30211 0x46406c80d70256 0x40c3f6847706c2 0x1e3404b87a51466)))) (q (q (q (w 0xec3e1813d0fbe 0x40e01287b50fb2 0x943da821b01c1 0x46419787ec8233) (w 0x40e3e181030436 0x2a5c06c80d70255 0x25c01287b50f86 0x21aa08cc1030076)) (q (w 0x201426283eb0646 0x1e3451984210232 0x4f401287b50fbe 0x1f0c04b810300ee) (w 0x11dc05741038076 0x10bc09640af88da 0x133a08cc7a506c2 0x2640488b590876))) (q (q (w 0x2d4457808701a6 0x114c38b408783aa 0x84408880310202 0x5341e7802d00fa) (w 0x96c457808b0132 0x46400287f28063 0x1e9430781ff0dc6 0x3e406180c7018a)) (q (w 0xb0c3ef878d100a 0xec04b8103028e 0x54203ec0250f6a 0x24606e8b4b01a6) (w 0x1e92043c147010d 0x1fcc54180d306c2 0xffc12e8091010e 0x9403e81390dc6)))))))) (q (q (q (q (q (q (q (w 0x1f608181470076 0x40c03e8b310fd9 0x20141e180f880fb 0xffc0a38030810f) (w 0x51c0288b4d0063 0x44423687a480a3 0x4bc07f80f50186 0x2d2c018808513de)) (q (w 0xffc02880d501c6 0x51c04381390dc6 0x943da87df0f1a 0xc3c03e81b50206) (w 0x2cc408140318076 0x752018c0310fda 0x42405a8091092e 0x2f541ff807700c6))) (q (q (w 0x652018c1030062 0x8fc370403b8352 0x13643b240518636 0xdc0d3841a80fb) (w 0x424368408786c2 0x4d2048c06300e6 0x941e8409780f6 0x11ec10a40258062)) (q (w 0x26610f84fc8063 0x221205ac59f0f6d 0xe9c4e9404b8096 0x286c23e881e81a7) (w 0xd6c034837c81bb 0x183c02581bc81c7 0x171432582750cee 0x945248521030e)))) (q (q (q (w 0xfa40628b548097 0x2fcc45b8a2900ce 0x278207fc0251492 0x28b41c8835902da) (w 0x12f422c845706fa 0x14841a28a490972 0x40607f8077004a 0xe00180db05e5)) (q (w 0x3e4034806f0df5 0x40e08287a681b7 0x3da082c1a50515 0xc0bb41119252) (w 0x10ac1f1895a8007 0x46624e84330996 0x4ae1ad819d09fd 0x1822096c59f0205))) (q (q (w 0x1ea2097c63b1786 0x116c4a44135838a 0xdea0a3c387071e 0x52623f86810d16) (w 0x2b6a0a6c5cd14f1 0x2c4413c414f8e0a 0xc6076803082a3 0x6b43fa820f1239)) (q (w 0x1884201845a81db 0xe7429a81870d3e 0x194040847b04ce 0x9409c807316ba) (w 0xe9c340415d8586 0x33c2ba848b083a 0x66400440cf8c8e 0xe40df827504e6))))) (q (q (q (q (w 0x14842ba894f0916 0x16b40628077004a 0xeb44e086b48013 0x12c07685350b2e) (w 0x16b406280c700ee 0x288c17f40398012 0x5bc14e8081073a 0x148400482710072)) (q (w 0x3140638077004a 0x35c09786b28013 0x3d414c83ad0a92 0x1ecc0538ae3078a) (w 0xe603b80250a42 0x237c41287d71239 0x42c29983a70612 0x9415183570a2a))) (q (q (w 0x61c54282a48097 0x1f3455f81490b22 0x1a041c880c7072a 0x42c29983a70096) (w 0x9438e83570a2a 0x4ec1f780dc8103 0x2a9c45e80dc825f 0x1cc05087c50f6e)) (q (w 0x1d8c09787608143 0x3043cc40dd80e6 0x45a0a4c0250f36 0x1eba0b4c47310a2) (w 0x1ea20cac7dd004e 0x66e01281998032 0xea0cec59f0fb5 0x1e2c0b280230412)))) (q (q (q (w 0x1a403780d51252 0x59607c80f300c6 0x55e07b815706f5 0x22c002876b0029) (w 0x39c01d81430186 0x1dbc09e86e502ca 0x167c3e287910142 0x86c0d485090396)) (q (w 0x522050c149033a 0x45a050c0a1016a 0x9400f85f31192 0x1e9c10d81a90a12) (w 0x7e05082330cbe 0x1edc050c59f0f31 0x18c0aa401f803e 0x2d608780f90dce))) (q (q (w 0x45e012859f0391 0x724012859d0f01 0x7e00f8025022e 0x45e3f780270f6d) (w 0xea070c0e10465 0x44042808b16ce 0x2c720b2c3ff04ba 0x1b84028831d0476)) (q (w 0x36401d860f03ea 0x2d7445380c501aa 0x146039848f0272 0x1443c981650dc9) (w 0x1f140ba811d0ede 0xef4137825701c2 0x7c20b82330436 0xcbc3f74051804a)))))) (q (q (q (q (q (w 0x95c02882330436 0x2fcc142401f803e 0x218c03b8a490a42 0x146012816f0f16) (w 0x14409e810d0ebd 0x25a42ce859f0f3a 0x2f2050c0a1003e 0x40c106816f179a)) (q (w 0x94290859f0b3a 0x5d4050c01f0142 0x4f44ae876e81c3 0x1f44431819700a2) (w 0x1edc00f87c501c2 0x15043d340e18142 0x45a050c0a101c2 0x167c0cd40e18b3e))) (q (q (w 0x59617982fe821b 0x59406c80eb029d 0x168c3e8816f00a2 0x2924290848511ca) (w 0x53e3d3802500ee 0x5d6050825702e9 0x65e48981af0edd 0x31c02cc59100b1)) (q (w 0x1d4c18b829910d2 0x1e2c11a8137032e 0x1f440b78bcf00a2 0x14840a787c502ea) (w 0x9bc00f80771492 0x9412b87a70466 0xcf43cb414f8142 0x1f420bac7ef132e)))) (q (q (q (w 0x228c02880310ffa 0x5d409e88b717e6 0x8cc00f8a490a42 0x28412b814f0fde) (w 0x1fa43e2401f804a 0x8cc0a787ef003e 0x188200fc0a104ae 0x151c13240a19546)) (q (w 0x2754260414f858e 0x72c3b341758d7a 0x168c3b241978f5e 0x1eb20d2c1cb033b) (w 0x8a0d2c1a50b46 0x39401b817b00f6 0xec1b086d10412 0x1ee0e580e701ba))) (q (q (w 0x7740e8802f010d 0x1ec3b081cf04a6 0x6a410d81a50a36 0x20c06681970292) (w 0xdac3ad402f804a 0x1e0c3bb81a90396 0x2bc4209402f805e 0x1eac0d481cb0ec6)) (q (w 0x7c017877b0f7a 0x5841ce80ec805f 0x148403b827102de 0x2c3c0df407b804a) (w 0x61a043c5ad129e 0x292406680ed02fa 0x148403b808704e2 0x168c3cd40dd804a))))) (q (q (q (q (w 0x39606e807b0f76 0xc3c20981b51031 0x29242d480e701ca 0x3743d5801f004a) (w 0xbe00f802f0106 0x58601282470ec1 0x4740bdc65f0ebd 0x26420b0c02f02c2)) (q (w 0x104c173879f0352 0xdea0bec65f0ee6 0xfd428d8a4b0086 0x191c0db826909c6) (w 0x7c4184827904fa 0x20ec2d68a19075a 0x1562021c0250586 0x1a7c22d838b108e))) (q (q (w 0x168c3d688930c9a 0x1e643bb841305d2 0x20ec0f883ad02fa 0x20c0b082c31432) (w 0xbc25a801f0b5a 0x5642038592805f 0xa8c0c385970d5e 0x16b403d80ed04ce)) (q (w 0x148403b808704e2 0xbc00f8083004a 0x2f3c18a805080f7 0x20ec1d682e9036e) (w 0x1ec1618a190826 0x292403b8271010e 0x7c2d6802f0a42 0xa8c076402f804a)))) (q (q (q (w 0x41405d407b8612 0x2ee0e7825305f2 0x1d8c45f821b112d 0x2a943df40ed8ece) (w 0x2ec07641598a72 0x18240674161805e 0x168c3b28ba90e0a 0x1d6c4ff80d901ae)) (q (w 0x33e01282a30612 0x1b441ff825d0de1 0x33c07a806300e6 0x33e08e875f06c2) (w 0x5f629a853d030d 0x65e0d687211239 0x65c163844f0401 0x16b4244848b02fa))) (q (q (w 0x1fd457e816482fb 0xd6423d804c82cb 0x8841d0839117f6 0x159c48e8015043a) (w 0x24428280c70ab6 0x1224245817d085e 0x86c067816508fa 0x1d9c45f875b0ebe)) (q (w 0x58425a811d13fe 0x392026c02f003e 0x2403d409182b2 0x148403b80871492) (w 0x108c48e4009804a 0x240f18539028e 0x1dc0438091096a 0x9400f804d0a42))))))) (q (q (q (q (q (q (w 0x2adc3bd4009805e 0xc2415181150086 0xb0c18789ff091e 0x168c3dd404d8b5a) (w 0x27043cd86e11126 0xc3c4ff8413019a 0x2864161883b075a 0x1360268a410b5a)) (q (w 0x16444c58ac109f1 0x1b84158850101d6 0x104c17480431382 0x20ec1d6830f13fe) (w 0x1ee2d68a190586 0xde419b847d14f5 0x13425a807b0016 0xb0c41d84550b52))) (q (q (w 0x37403d404d804a 0xc3c4ff804d1492 0x7c012802f0012 0x1dc401387608013) (w 0x30540e587b8805f 0x1ee039812e809b 0x136012804d005d 0x1ec3e9816f00fd)) (q (w 0x9c3f387a90b46 0x13403b85210346 0x16c3d4404d804a 0x17fc01280270012) (w 0x68c013804d0f8e 0x240ca801f005e 0x25c373404d804a 0xd84104807b0046)))) (q (q (q (w 0x39c019877d0076 0x2ebc3dc4023804e 0x5240d485a30046 0x8e01281950436) (w 0x8c3d580270f8d 0x197c3d44023804a 0x8c3f487b90077 0x1f4a011c025032a)) (q (w 0x4f4028805b8b46 0x94013819b0f8e 0x9401180270076 0x50c06a824a8077) (w 0x4f43d688a300be 0xc3421e87ab07ce 0x1ee436c80190fd2 0x16a429081950076))) (q (q (w 0x13401182c30bee 0x8e0128009003e 0x73c3ee80330129 0xee3ee87710436) (w 0x73c2f682530261 0x2401d83310ece 0x11ec09987788077 0x32434080c7018a)) (q (w 0x28a4159804d8722 0x1ef409e8a330842 0xc3c4ff82c30f06 0x28a402680b480a3) (w 0x4f451980330842 0x27fc16187950f8e 0x86c1978051061e 0x8c004801f00a2))))) (q (q (q (q (w 0x128c057404d8076 0x55202fc7dd0f3e 0x574556407f812e 0x229c06280d900ca) (w 0x123c09c8b5d104e 0xd8403f86e700e6 0xb0c3ca87a90066 0x27fc026805f096a)) (q (w 0x8c01d801f061e 0x13402f87e90012 0x7ac01b40338012 0x2a409283610dbe) (w 0x181409d8089002a 0x1d9c3cf80ff0bda 0xee3ea87dd0f7a 0x16c026c16f0381))) (q (q (w 0x40409d818700cb 0x1f9c3e387a901fe 0x1fe012852100ee 0x2a409283fd0025) (w 0x181436e8061002a 0x1594186889d0052 0x1340128019033a 0x40409b813b030e)) (q (w 0x12403b852101fe 0x16a421e803b00fe 0x240118417004a 0x56a009c01f0066) (w 0x1fc00989ff0052 0x7c2d4843d0076 0x148401184170012 0x2a3a009c0250066)))) (q (q (q (w 0x26c0f4805701a2 0x1dc43d485ff08da 0x24009805f0fd2 0x142009c023082e) (w 0x4f407f401980be 0x148a014c30f13fe 0x6c45f687bb0756 0x10f43e3879b061a)) (q (w 0x942d4830f036a 0x5bc02c88688077 0x13602d87a88093 0xa401d80490fd2) (w 0xe406380c50032 0x4c18782c313fe 0xcc2908a4900ee 0x7c0048023082e))) (q (q (w 0x72c3db4009804a 0x302009c1490b3e 0x4c3b0876f0b3e 0x73c01f4013804a) (w 0x1f143d58b030ec6 0x6608e80138026 0x4c00c812d0edd 0x151407180028027)) (q (w 0xe6c4e9886707d6 0x1844319891d0fea 0x14543258647035a 0x9418482a30106) (w 0xfd40c980f48007 0xa5432586470c22 0x14543c5827b0b1e 0x34a00cc083004a)))))) (q (q (q (q (q (w 0x6b430787f506b6 0xca200fc5150c96 0x8e1f58a29031a 0x27b43eb84810385) (w 0x16b4011855f123a 0x3f2014c0250a2a 0x14d40c384570142 0x5a019c267073a)) (q (w 0x115c0e1868108fe 0x31c0f7814f147e 0x14542d68023018a 0xa4019801f004a) (w 0x31406381ef0106 0x9428a85ad0046 0xa542d1807c802f 0x145406080190006))) (q (q (w 0xa8c3ad87610b5a 0x1d82001c0250612 0xe001876302f6 0x5c3af865f0ec5) (w 0x2ec3b0875b0006 0xba001c0130012 0xc01281a30396 0x189c2e78ae48007)) (q (w 0x1944554824309b2 0x191c3218aaf0c66 0xbac5724013804a 0x2fc009401980aa) (w 0x36c49482bb04d2 0x2cdc079848f0106 0x4f407c806f00d2 0x4e01285150032)))) (q (q (q (w 0x10b4557847d1329 0xce4005877709fa 0x1a400c8013066a 0x3cc07c8b3701aa) (w 0x20c28a85a9027a 0x167c05e400b804a 0x123c2aa89690027 0x2e00180090016)) (q (w 0xd1a00fc0bd0aa9 0x7640ab81910cee 0x2f1400e82e90dc2 0x4f406280c7156e) (w 0x9404185150032 0xd6c02088848047 0x191c33b860f07ea 0x8c15d8b1d0053))) (q (q (w 0x4f406280c70106 0x8e01285150032 0x1b4c27d83731245 0x1a415a86390342) (w 0x3da01cc0250a2a 0x9dc2c7803902c6 0xb040298ab703ee 0x4f406280c70046)) (q (w 0x294c01285150032 0x221200cc4b50292 0x19dc307802386b6 0x1b8400e81910073) (w 0xc6c18f853b05d2 0x112c07d403b8a2a 0x99c4ca85b5055e 0x90c328862b0c86))))) (q (q (q (q (w 0x24c1f8403f8632 0x38c1bd88850682 0x19dc346860f06b6 0xc6402a803e8093) (w 0x4e407880490dc2 0x31c01285150076 0xa43254051818a 0x14ec18e40298a2a)) (q (w 0x9428a802900aa 0x67c351848c80a7 0x161c2d98739130a 0x2c742af85d90baa) (w 0x4e407883130092 0x145402882bb00a6 0x31406380250106 0xaec02940518032))) (q (q (w 0x15e2cf814880a7 0x155402b859f003d 0x6402882c1047e 0xef400480030016) (w 0x1c31d8b2c8017 0x10c32381b7066a 0x27c28a82a30612 0xb0c41d8265075a)) (q (w 0x213c0144019804a 0x124370401f813e 0x7c09c80f1007e 0x31c161809f0a2a) (w 0x940668019018a 0x79c00280ca803f 0x1609b86db0292 0xd621980350829)))) (q (q (q (w 0x27401a81f30dad 0x4dc061830f000a 0x6e41158836800b 0xdc010805d00f2) (w 0x27412e83ff010a 0x1b643cc87ad06c2 0x209c09b80050f56 0x7c0fa82b11126)) (q (w 0x172c18784ef019a 0x20ec22a85ad0b6e 0x30c16182650a86 0xc041800b0032) (w 0xac455740058012 0x28d427e80f104ce 0xcd4003833914f2 0x2c04f8019000a))) (q (q (w 0x9400485150106 0x2ac08440058006 0x2e01386e704ba 0x66012810d022d) (w 0x9c3f3401f800a 0x18c08c40218f62 0x2c07387c70f52 0x2cc43d5400b804e)) (q (w 0x4a400580358f72 0xb0c1e288b1075a 0x8428a84ef003e 0x24001848f000a) (w 0x9c3ca401f804a 0x74088403f8eee 0x2adc15889fb0082 0x314063813d0506))))))))) (q (q (q (q (q (q (q (w 0x145401f80210586 0x1cc08c401d804a 0x39c00587c70f52 0x6400e8035004e) (w 0xc002803f003e 0x94004851509de 0x164410e81728007 0x121442288e115e6)) (q (w 0xd5c1c6804b0a2a 0x4743b74005804a 0x2e16481030b3e 0xd5c1c6804b000a) (w 0x15742924005804a 0x121415589e70ff2 0xd5c1c6871d0a2a 0x2a00cc0250a66))) (q (q (w 0xe3400280190102 0x3002002c02506ae 0x121409e86150842 0xdc3ff81b88017) (w 0x214046818f16ce 0x9741ff80110116 0x4c3d386e506c2 0x12c247800b0592)) (q (w 0x142998515082e 0x2e0128357071a 0x4601280530075 0x1a142c880311201) (w 0x46c18f81f704ee 0x31c38e80110582 0xe3428a80190102 0xa7a008c02506ae)))) (q (q (q (w 0x1fe41bd837d0916 0x4409c80eb01e2 0x14cc002800b0032 0x941ab838d0a2a) (w 0x136431a8b42800b 0x1bc3d1860f0b1e 0x145407980f901b2 0x1dba005c0250e3a)) (q (w 0x464cb82a1177e 0x22c413c84b9145d 0x12ec517827a8033 0x1bc1bd837d0056) (w 0x761ab80250a2a 0x180c33b80691109 0xc4200fc62f0c6a 0x1e1427e8901008e))) (q (q (w 0x5dc13d858f0b22 0x941ab838d0a2a 0x7400f82c70077 0x4415182e10032) (w 0x941ab871d0a2a 0x460058137000a 0x163c3c2831109f9 0xac13e827b058e)) (q (w 0x1454000806f06f6 0x941518357071a 0xb1c17e81508003 0xb84000801f0076) (w 0x1c7428a83570546 0x4f40084001804a 0x2cc409a400b8016 0x14000800b0592))))) (q (q (q (q (w 0xf3404c81d28003 0x2404466858d0806 0x1c741ab85150ff2 0xad4597400b804a) (w 0x31c00580d90062 0x14541ab80050002 0xc242b14001804a 0x87c3208aaf0d86)) (q (w 0x1e1427e82d10546 0xce41de8a43029a 0xe340008389000e 0x2428a800306ae) (w 0x6240f24001804a 0x2b3413e826700aa 0x4f428a816d049a 0x2b1a001c025116e))) (q (q (w 0x1608f81e509e2 0x1e2c05f827902ce 0x3d4001892904d2 0x1dc0588a490106) (w 0x9445b813d0a2a 0x13dc48e400386b6 0x60c4af81ad037e 0x2c404180030546)) (q (w 0x4f4087851500ee 0x9e2001c025116e 0x24d44af858f15fe 0x1e012851500d6) (w 0x1c38a8aff03c9 0x59c0c48acc800f 0x1c15183a88023 0x4f400180ef0976)))) (q (q (q (w 0x4407a88b7021e 0x1dc0588a490106 0x1232001c0250a2a 0x306c00240078b66) (w 0x3d40f28267049a 0x2c4008835b0e2a 0x1454524808300ee 0x1c2ea4005804a)) (q (w 0x1a5c43c84f70226 0x1458e8313062e 0x22dc1ad83550e2a 0x2c452480830022) (w 0xc012851500ee 0x9e42c78934800b 0x28c0df40078e2a 0x164c31684f30282))) (q (q (w 0x1fec0c084490cf2 0x99c1548aff049a 0x22dc08f81e50aba 0x2c400380030532) (w 0x1dc07a80110106 0x3bc1d185151492 0x6601280050782 0xc5c33b87c11109)) (q (w 0x141e08019163a 0x2c40038299116e 0x1dc07a80110106 0x1601285151492) (w 0x12341c281b708d5 0x175c2ea86970aba 0xafc2d6864b035a 0xc00380050586)))))) (q (q (q (q (q (w 0x292404180b10532 0x1454008807701ea 0x1943d44003804a 0x9c0108077021e) (w 0x43408b82a30346 0x1601280030a2a 0x1f1c17c849d00e9 0x68c0178027000a)) (q (w 0xc45b813709de 0xb42dd4005804a 0x5403a836f024e 0x96c04588af0166) (w 0x7cc09080df093a 0x9c37387c707fe 0x14247813d006a 0x3d409b80d50006))) (q (q (w 0x9400484ef116e 0x912001c00100ee 0x1ac020808f0c36 0x6c494815707de) (w 0x228c01481d904ce 0x292404180770162 0x16012814b0a2a 0x164a003c84b0245)) (q (w 0x13dc27a85d30d06 0x343288245037e 0x16d4133835b056a 0x3140588083000e) (w 0x14545248077018e 0x914035400d804a 0x19cc33c86030cb2 0x12ec57f8869110a)))) (q (q (q (w 0x1c133800d01de 0x31c00b80050276 0x20c03b80b1018a 0x1601285151492) (w 0x212c32588630071 0x1dc0128a490a2a 0x15e2003c0c5018e 0x19dc0114005800a)) (q (w 0x165c35786b50c06 0x1415f818710d2 0x314063800704ce 0x292404180770162) (w 0x263a002c0250a2a 0x19a42c5888509ee 0x2fec15a82770cf2 0x1c240de897f03f2))) (q (q (w 0x76c0b38583159a 0x2c452480c7000a 0x16012851500ee 0x112c246881b01f5) (w 0xe5c5e282af0aba 0x99c4ca82e90b6a 0x59c0c5400d8576 0x20c002800d000e)) (q (w 0x1dc01285150162 0x3843d44005818a 0x3601281a3004e 0xcc0e183e501dd) (w 0x29240c3845908ae 0x3403280c5004a 0x1ea40a987c700f6 0x14540d1802f004e))))) (q (q (q (q (w 0x94002802100ee 0x1c42589da802b 0x1dc0128a490a2a 0x1a1a003c0c5018e) (w 0x38c095867307ca 0x7640ab8929011e 0x292428a813d1146 0x13200bc077004a)) (q (w 0x21a400b8035004e 0x1c0ef82bb04ce 0x8406280c7002a 0x9da003c025000a) (w 0x8f40fc800d1622 0x1c0b38583159a 0x2428a8003000a 0xe0008077004a))) (q (q (w 0x4e44898ae10205 0x1a241ea82c9026e 0x14cc24283910102 0xe8c130847d07c6) (w 0x3bc0f08a491106 0x941ab838d0a2a 0x11a418682bc800b 0x265c09a81030812)) (q (w 0x8e403840078592 0x2b3415181b70c5a 0x27a4583835f0d6e 0xe8c0128a49000e) (w 0x2b843d340078022 0xb2400981350bd6 0x6ec003848f014e 0x4dc25d82990d42)))) (q (q (q (w 0x11f41f188b70022 0x78444183a304c2 0xd5c1c6851501de 0x1e0128a49000a) (w 0x1c06381070061 0x7841d180050016 0xc1ab888301de 0x2428a80011492)) (q (w 0x116437e4001804a 0x1600088228007 0x2fda003c0010089 0x115c32081cd0a2a) (w 0x10842e381590006 0x121455280ad0986 0x25da001c5ad096a 0x191c05c861d0c4a))) (q (q (w 0x16844d4884f01ee 0x1dc041803d116e 0x8bc0f640098002 0x4172400b8002) (w 0x4600082d4801b 0xa02009c0010309 0x422640158002 0x6600082f0802f)) (q (w 0xbba00dc001027d 0x4206401d8002 0x860008644803f 0x11e2011c00112e1) (w 0x416c40258002 0xa60008960804f 0x1062015c0010149 0x4007402d8002))))))) (q (q (q (q (q (w 0xbe000817e801f 0x97a018c0010079 0x40bc40338002 0x600080e8806b) (w 0x1e9201cc11d0ebd 0x3c00a403b8332 0xb9c18d80350572 0xcc000828d169a)) (q (w 0x3401880e7005a 0xf600c8798805b 0x643cd402d805a 0x1d7a016c02d007f) (w 0x63a016c02d0032 0x7c14680370026 0x6000803301ce 0x7e01e801d0059))) (q (q (w 0xb601981a71619 0x1600c80050f4d 0x7c09e8a410005 0x3b40198a248007) (w 0xe0028003003e 0xc01bc0190f49 0x5ac0114003802e 0x282c166841f09ee)) (q (w 0x136424284031066 0x10609e8c028047 0x5d43908beb0c11 0x1042d98a0b0046) (w 0x2ad430a80239516 0x26a403388e5132a 0x1f443f187910a3a 0x3409e84850fd6)))) (q (q (q (w 0x1dba020c01f0b3e 0x10600180410b3e 0x18544d48ab50045 0x265409e806711ca) (w 0x1d7c3d087730a3a 0x1214020879d0f4a 0x8e006801f0006 0x2b42e385a1016d)) (q (w 0x29040ac84850b5a 0x643af813d003e 0xe00b80030046 0x51401288f702bd) (w 0xe00182f9004e 0x195c2c984030eb9 0x7e307802102e2 0x1b2011c0d71145))) (q (q (w 0xc01f4025800e 0x3400c879c8007 0x12d40b48554801b 0x2400040278006) (w 0x5ec0014001804e 0x75a000c001003a 0x3dc18e8063046a 0xb9c14780d50062)) (q (w 0x2601981a90516 0x164a000c0010079 0x191c20188e50042 0x6cc04f82a51446) (w 0x213c3cf84d90a1e 0x1e843b980310012 0x142d688930032 0xe2002c00d0002))))) (q (q (q (w 0x1600180050032 0x54146802f1695 0x6a004c02d001e 0x3a004c009020a) (w 0x4c00a8b4b009e 0x240c780350022 0xa2002c0050066 0xef445b871d17c2)) (q (w 0x34018806709b2 0x10744ca40098002 0xac00389c7152a 0x1dc07b875301ae) (w 0x19c1de826f116e 0x3428e80311352 0x7a003c0090002 0x6cc0858a2311ca))) (q (q (w 0x16b4006851d09b2 0x2632586470002 0x2a5401180250c11 0x213c00480670c8e) (w 0x1dcc01880671352 0x16b444980190f42 0x34002851d000e 0x2c3af40018002)) (q (w 0xdc00180010032 0x6401d4001802e 0x170002 0x0) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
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
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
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
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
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
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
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
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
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
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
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
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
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
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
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
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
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
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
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
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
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
  intro h12 h15 h28 h36 h42 h44 h58 h59 h64 h76 h78 h79 h91 h100 h120 h122 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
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
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2715479 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u21 Z1085 21),(R Z2059 u100 100),Z3313⟩,⟨(R (R Z193 u76 76) u100 100),(R Z1335 u89 89),Z2385,Z3665⟩,⟨(R u79 (R u78 Z648 78) 79),(R u79 Z1589 79),Z2639,Z3997⟩,⟨Z924,(R u37 Z1873 37),(R u120 Z2909 120),Z4088⟩⟩,⟨⟨Z35,(R u21 Z1143 21),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3418⟩,⟨Z353,(R Z1446 u76 76),(R u79 Z2417 79),Z3752⟩,⟨(R u79 Z757 79),Z1643,(R u36 Z2667 36),Z4015⟩,⟨(R Z957 u27 27),Z1905,(R u122 (R u121 Z2979 121) 122),(R Z4118 u42 42)⟩⟩,⟨⟨(R u1 Z91 1),Z1199,Z2276,Z3506⟩,⟨(R (R Z455 u89 89) u105 105),Z1511,(R (R Z2457 u44 44) u176 176),Z3824⟩,⟨(R (R Z801 u14 14) u15 15),(R u36 Z1724 36),(R u101 (R u85 Z2742 85) 101),Z4035⟩,⟨(R (R Z1015 u28 28) u148 148),(R u37 Z1959 37),(R (R (R Z3179 u58 58) u64 64) u190 190),Z4136⟩⟩,⟨⟨Z139,(R u120 Z1227 120),Z2358,Z3598⟩,⟨(R u91 Z554 91),(R u78 Z1543 78),Z2548,Z3913⟩,⟨(R u85 (R u65 Z862 65) 85),Z1791,(R Z2829 u56 56),Z4069⟩,⟨(R u21 Z1052 21),Z2009,(R Z3261 u125 125),Z4157⟩⟩⟩,⟨⟨⟨(R u1 Z15 1),(R u85 Z1107 85),Z2154,Z3321⟩,⟨Z286,(R u91 (R Z1388 u89 89) 91),Z2394,Z3689⟩,⟨(R u78 Z705 78),(R u91 (R u79 Z1596 79) 91),(R Z2645 u123 123),Z4001⟩,⟨Z928,(R u37 Z1878 37),(R u57 Z2924 57),Z4092⟩⟩,⟨⟨(R u1 Z44 1),(R u85 Z1166 85),(R (R Z2217 u105 105) u123 123),Z3428⟩,⟨Z392,(R u21 Z1456 21),(R u79 Z2424 79),Z3757⟩,⟨(R u79 Z765 79),Z1655,(R u120 Z2680 120),Z4020⟩,⟨(R u91 Z971 91),(R u37 Z1910 37),Z3052,(R Z4123 u42 42)⟩⟩,⟨⟨(R u1 Z103 1),(R u120 Z1215 120),(R u37 Z2287 37),Z3522⟩,⟨(R (R Z484 u14 14) u42 42),(R Z1521 u14 14),Z2469,Z3868⟩,⟨(R u79 Z811 79),Z1755,(R Z2776 u56 56),Z4040⟩,⟨Z1029,(R u37 Z1970 37),(R Z3208 u125 125),Z4141⟩⟩,⟨⟨(R u36 (R u12 Z150 12) 36),(R u57 Z1245 57),Z2366,Z3608⟩,⟨(R u91 Z558 91),Z1557,(R (R Z2565 u58 58) u178 178),Z3981⟩,⟨Z895,(R Z1812 u100 100),(R u120 Z2839 120),Z4073⟩,⟨(R u85 Z1062 85),Z2020,(R u120 Z3295 120),Z4161⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u85 Z1112 85),(R u122 Z2159 122),Z3326⟩,⟨(R Z296 u69 69),(R (R u91 (R Z1393 u89 89) 91) u123 123),(R Z2408 u15 15),Z3701⟩,⟨(R u78 Z719 78),Z1608,(R u36 Z2650 36),Z4005⟩,⟨Z932,(R u37 (R Z1888 u5 5) 37),(R u57 Z2928 57),Z4099⟩⟩,⟨⟨(R u65 Z65 65),(R u85 Z1171 85),(R (R Z2222 u105 105) u123 123),Z3489⟩,⟨Z403,(R u85 Z1475 85),(R u79 Z2428 79),Z3811⟩,⟨(R u79 Z774 79),Z1659,(R u120 Z2691 120),Z4025⟩,⟨(R u91 Z982 91),(R u101 Z1933 101),(R u57 Z3112 57),Z4127⟩⟩,⟨⟨(R u65 Z117 65),Z1219,(R u101 Z2317 101),Z3546⟩,⟨(R u78 Z503 78),Z1530,Z2484,Z3903⟩,⟨(R u78 Z818 78),Z1765,(R u120 Z2792 120),Z4044⟩,⟨Z1037,(R Z1983 u167 167),Z3231,Z4146⟩⟩,⟨⟨(R u12 Z158 12),Z1294,(R u78 Z2370 78),Z3613⟩,⟨(R u12 Z576 12),(R u91 Z1580 91),Z2606,Z3987⟩,⟨Z899,(R u36 Z1822 36),Z2851,Z4078⟩,⟨(R u85 Z1069 85),(R Z2035 u56 56),(R u120 Z3301 120),(R u85 Z1069 85)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u21 Z1131 21),Z2181,Z3412⟩,⟨(R u79 Z335 79),(R u91 Z1425 91),Z2413,Z3745⟩,⟨(R u78 Z723 78),(R (R (R Z1628 u28 28) u64 64) u160 160),(R u36 Z2657 36),Z4011⟩,⟨Z942,(R u101 Z1895 101),(R u122 (R u121 Z2975 121) 122),(R Z4114 u42 42)⟩⟩,⟨⟨(R u65 Z71 65),Z1188,Z2261,Z3500⟩,⟨(R u1 Z408 1),Z1500,Z2439,Z3818⟩,⟨(R u12 Z794 12),(R u37 (R u1 Z1678 1) 37),(R u37 (R u21 Z2716 21) 37),Z4029⟩,⟨(R (R Z1010 u28 28) u148 148),(R u101 Z1940 101),Z3166,Z4132⟩⟩,⟨⟨(R u65 Z127 65),(R u120 Z1223 120),Z2343,Z3551⟩,⟨(R u12 Z521 12),(R u78 Z1538 78),(R u57 Z2490 57),Z3908⟩,⟨(R u21 (R u1 Z836 1) 21),(R u36 Z1774 36),Z2804,Z4049⟩,⟨Z1041,(R u101 Z1996 101),(R (R (R Z3236 u59 59) u64 64) u191 191),Z4151⟩⟩,⟨⟨Z173,(R (R (R Z1311 u28 28) u58 58) u154 154),(R u78 Z2375 78),Z3641⟩,⟨(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140),(R u91 (R u79 Z1585 79) 91),(R (R Z2615 u59 59) u179 179),Z3991⟩,⟨Z920,(R (R (R u36 Z1840 36) u44 44) u164 164),(R u120 Z2903 120),Z4084⟩,⟨(R u21 Z1078 21),(R u120 Z2051 120),(R u120 Z3307 120),(R u21 Z1078 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u85 Z1103 85),(R u57 Z2076 57),Z3317⟩,⟨(R (R Z272 u5 5) u14 14),(R u91 Z1373 91),Z2387,Z3666⟩,⟨(R u78 Z654 78),(R u91 (R u79 Z1591 79) 91),(R (R Z2641 u113 113) u123 123),Z3998⟩,⟨Z925,(R u37 Z1874 37),(R u120 Z2910 120),Z4089⟩⟩,⟨⟨(R u1 Z37 1),(R u21 Z1144 21),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3422⟩,⟨Z373,Z1447,(R u79 Z2418 79),Z3753⟩,⟨(R u79 Z759 79),Z1645,(R u120 Z2674 120),Z4016⟩,⟨(R Z962 u27 27),(R u37 Z1906 37),(R u122 (R u121 Z2980 121) 122),(R Z4119 u42 42)⟩⟩,⟨⟨(R u1 Z92 1),(R Z1205 u56 56),(R u37 Z2278 37),Z3517⟩,⟨Z459,Z1513,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3825⟩,⟨(R u79 (R u78 Z805 78) 79),(R u36 Z1725 36),Z2753,Z4036⟩,⟨Z1020,(R u37 Z1960 37),(R (R (R Z3180 u58 58) u64 64) u190 190),Z4138⟩⟩,⟨⟨Z141,(R u120 Z1228 120),(R u78 Z2359 78),Z3602⟩,⟨(R u91 (R u79 Z555 79) 91),(R u78 Z1546 78),Z2560,Z3915⟩,⟨(R u85 (R u65 Z868 65) 85),Z1808,(R Z2830 u56 56),Z4070⟩,⟨(R u21 Z1057 21),Z2011,(R (R Z3263 u123 123) u125 125),Z4158⟩⟩⟩,⟨⟨⟨(R u1 Z16 1),(R u85 Z1108 85),(R u122 Z2155 122),Z3322⟩,⟨(R u78 Z287 78),(R (R u91 (R Z1389 u89 89) 91) u123 123),Z2399,Z3691⟩,⟨(R u78 Z706 78),(R u91 Z1597 91),(R (R Z2646 u113 113) u123 123),Z4002⟩,⟨Z929,(R u37 Z1879 37),(R u57 Z2925 57),Z4093⟩⟩,⟨⟨(R u1 Z45 1),(R u85 Z1167 85),(R Z2218 u105 105),Z3443⟩,⟨Z400,(R u21 Z1458 21),Z2425,Z3765⟩,⟨(R u79 Z771 79),Z1656,Z2682,Z4021⟩,⟨Z972,(R u37 Z1911 37),(R Z3103 u123 123),Z4124⟩⟩,⟨⟨(R u1 Z104 1),Z1216,(R u37 Z2291 37),Z3524⟩,⟨(R u78 Z491 78),(R Z1524 u14 14),Z2478,Z3899⟩,⟨(R u79 Z812 79),Z1756,(R Z2777 u56 56),Z4041⟩,⟨Z1033,(R u37 Z1971 37),Z3211,Z4142⟩⟩,⟨⟨(R u36 Z151 36),(R Z1256 u27 27),Z2367,Z3610⟩,⟨(R u12 Z566 12),Z1562,(R (R Z2567 u58 58) u178 178),Z3982⟩,⟨Z896,(R Z1813 u100 100),(R u120 Z2840 120),Z4074⟩,⟨(R u85 Z1064 85),(R u36 Z2022 36),(R u120 Z3298 120),Z4165⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1128,(R u122 Z2160 122),Z3327⟩,⟨(R u79 Z331 79),(R u91 Z1421 91),Z2409,Z3703⟩,⟨(R u78 Z720 78),Z1609,Z2651,Z4006⟩,⟨Z933,(R u101 Z1889 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4100⟩⟩,⟨⟨(R u65 Z67 65),Z1180,Z2250,Z3491⟩,⟨Z404,(R u85 Z1481 85),Z2429,Z3813⟩,⟨(R u79 Z775 79),(R u37 (R u1 Z1666 1) 37),(R Z2697 u100 100),Z4026⟩,⟨Z985,(R u101 Z1934 101),(R u57 Z3117 57),Z4128⟩⟩,⟨⟨(R u65 Z118 65),Z1220,(R (R Z2325 u105 105) u125 125),Z3547⟩,⟨(R u78 Z504 78),(R u78 Z1532 78),Z2485,Z3904⟩,⟨(R u78 Z819 78),(R u36 Z1770 36),(R u120 Z2793 120),Z4045⟩,⟨Z1038,(R u101 Z1985 101),(R (R (R Z3232 u59 59) u64 64) u191 191),Z4147⟩⟩,⟨⟨(R u36 (R u12 Z159 12) 36),Z1296,(R u78 Z2371 78),Z3632⟩,⟨(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140),(R u79 Z1582 79),Z2607,Z3988⟩,⟨Z901,(R u36 Z1825 36),Z2858,(R Z4081 u42 42)⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u120 Z2045 120),(R u120 Z3304 120),(R u85 (R Z1075 u69 69) 85)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u21 Z1133 21),Z2185,Z3413⟩,⟨(R u79 Z343 79),(R u91 Z1427 91),Z2414,Z3746⟩,⟨(R u79 Z752 79),(R (R (R Z1629 u28 28) u64 64) u160 160),(R u36 Z2661 36),Z4012⟩,⟨Z943,(R u101 Z1896 101),(R u122 (R u121 Z2976 121) 122),(R Z4115 u42 42)⟩⟩,⟨⟨Z87,Z1190,(R (R Z2273 u76 76) u100 100),Z3501⟩,⟨(R u1 Z414 1),Z1501,Z2444,Z3820⟩,⟨(R u12 Z795 12),(R u101 (R u65 Z1692 65) 101),(R u37 (R u21 Z2719 21) 37),Z4031⟩,⟨(R (R Z1011 u28 28) u148 148),(R u101 Z1941 101),Z3167,Z4133⟩⟩,⟨⟨(R u65 Z128 65),(R u120 Z1224 120),(R (R Z2351 u14 14) u42 42),Z3557⟩,⟨(R (R Z538 u15 15) u27 27),(R u78 Z1540 78),Z2511,Z3909⟩,⟨(R u21 (R u1 Z842 1) 21),(R u36 Z1775 36),Z2806,Z4065⟩,⟨(R u21 Z1046 21),(R u101 Z1997 101),(R (R Z3258 u123 123) u125 125),Z4152⟩⟩,⟨⟨Z179,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2376,Z3645⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R u91 Z1586 91),(R (R Z2616 u59 59) u179 179),Z3992⟩,⟨Z921,(R (R (R u36 Z1842 36) u44 44) u164 164),(R u120 Z2906 120),Z4085⟩,⟨(R u21 Z1080 21),Z2052,(R u120 Z3308 120),(R u21 Z1080 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R u85 Z1104 85),(R u57 Z2080 57),Z3318⟩,⟨(R u78 Z284 78),(R u91 Z1375 91),Z2388,Z3668⟩,⟨(R u79 Z660 79),(R u91 Z1592 91),(R (R Z2642 u113 113) u123 123),Z3999⟩,⟨Z926,(R u37 Z1875 37),(R u120 Z2911 120),Z4090⟩⟩,⟨⟨(R u1 Z39 1),(R u85 Z1156 85),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3425⟩,⟨(R Z375 u136 136),(R u21 Z1449 21),Z2420,Z3755⟩,⟨(R u79 Z761 79),Z1653,Z2677,Z4017⟩,⟨(R u91 Z967 91),(R u37 Z1907 37),(R u122 (R u121 Z2981 121) 122),(R Z4121 u42 42)⟩⟩,⟨⟨(R u1 Z99 1),(R Z1206 u56 56),(R u37 Z2281 37),Z3519⟩,⟨(R u12 Z462 12),Z1515,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3854⟩,⟨(R u79 (R u78 Z806 78) 79),(R u36 Z1728 36),Z2770,Z4037⟩,⟨Z1022,(R u37 Z1961 37),(R (R (R Z3181 u58 58) u64 64) u190 190),Z4139⟩⟩,⟨⟨(R u12 Z146 12),Z1229,(R u78 Z2362 78),Z3604⟩,⟨(R u79 Z556 79),Z1548,(R (R Z2562 u58 58) u178 178),Z3916⟩,⟨Z883,Z1809,(R u120 Z2837 120),Z4071⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u36 Z2016 36),(R u120 Z3292 120),Z4159⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u85 Z1109 85),(R u122 Z2157 122),Z3323⟩,⟨(R u78 Z288 78),(R (R u91 (R Z1390 u89 89) 91) u123 123),(R Z2404 u15 15),Z3694⟩,⟨(R u78 Z714 78),(R u91 (R u79 Z1598 79) 91),Z2647,Z4003⟩,⟨Z930,(R u37 Z1880 37),(R u57 Z2926 57),Z4097⟩⟩,⟨⟨(R u65 Z63 65),(R u85 Z1168 85),(R (R Z2219 u105 105) u123 123),Z3475⟩,⟨Z401,(R u21 Z1462 21),(R u79 Z2426 79),Z3773⟩,⟨(R u79 Z772 79),Z1657,(R u120 Z2684 120),(R Z4023 u42 42)⟩,⟨(R u91 Z979 91),(R u37 Z1913 37),(R u57 Z3106 57),Z4125⟩⟩,⟨⟨(R Z113 u131 131),(R u120 Z1217 120),(R u101 Z2304 101),Z3525⟩,⟨(R u78 Z492 78),Z1527,Z2482,Z3900⟩,⟨(R u79 Z813 79),(R Z1761 u100 100),(R u120 Z2790 120),Z4042⟩,⟨Z1035,(R u37 Z1972 37),Z3225,Z4143⟩⟩,⟨⟨(R u12 Z155 12),Z1288,(R u78 Z2368 78),Z3611⟩,⟨(R u12 Z567 12),(R (R Z1574 u15 15) u27 27),(R Z2590 u113 113),Z3983⟩,⟨Z897,(R Z1814 u100 100),(R u120 Z2841 120),Z4076⟩,⟨(R u85 Z1065 85),Z2026,(R u120 Z3299 120),Z4166⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1129,(R Z2165 u105 105),Z3328⟩,⟨Z332,(R u91 Z1422 91),Z2411,Z3742⟩,⟨(R u78 Z721 78),Z1614,(R u36 Z2655 36),Z4007⟩,⟨Z934,(R u101 Z1891 101),(R u122 (R u121 Z2973 121) 122),Z4101⟩⟩,⟨⟨(R u65 Z68 65),Z1182,Z2252,Z3495⟩,⟨Z405,(R u85 Z1487 85),Z2435,Z3816⟩,⟨(R u79 Z776 79),(R u37 (R u1 Z1672 1) 37),Z2700,Z4027⟩,⟨Z989,(R u101 Z1936 101),(R u57 Z3118 57),Z4130⟩⟩,⟨⟨(R u65 Z125 65),(R u120 Z1221 120),Z2329,Z3548⟩,⟨Z512,(R u78 Z1536 78),Z2486,Z3905⟩,⟨Z823,(R u36 Z1771 36),(R u120 Z2794 120),Z4047⟩,⟨Z1039,(R u101 Z1986 101),(R (R (R Z3233 u59 59) u64 64) u191 191),Z4148⟩⟩,⟨⟨(R u36 Z160 36),Z1305,(R u78 Z2373 78),Z3635⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),Z1583,Z2610,Z3989⟩,⟨Z903,(R u36 Z1831 36),(R u120 Z2896 120),(R Z4082 u42 42)⟩,⟨Z1076,Z2046,(R u120 Z3305 120),Z1076⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u21 Z1140 21),Z2188,Z3415⟩,⟨(R u79 Z346 79),(R u91 Z1429 91),(R u79 Z2415 79),Z3747⟩,⟨(R u79 Z754 79),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2662,Z4013⟩,⟨Z946,(R u101 Z1901 101),(R u122 (R u121 Z2977 121) 122),(R Z4116 u42 42)⟩⟩,⟨⟨Z88,Z1193,(R (R Z2274 u76 76) u100 100),Z3503⟩,⟨(R u1 Z415 1),Z1504,Z2450,Z3821⟩,⟨(R u12 Z796 12),(R u101 (R u65 Z1698 65) 101),(R u37 (R u21 Z2720 21) 37),Z4032⟩,⟨(R (R Z1013 u28 28) u148 148),Z1957,Z3168,Z4134⟩⟩,⟨⟨(R u65 Z129 65),Z1225,(R (R Z2354 u14 14) u42 42),Z3559⟩,⟨(R u91 (R u79 Z550 79) 91),Z1541,Z2541,Z3910⟩,⟨(R u21 (R u1 Z847 1) 21),Z1782,Z2823,Z4066⟩,⟨(R u21 Z1048 21),(R u101 Z1998 101),(R (R Z3259 u123 123) u125 125),Z4153⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),(R (R (R Z1314 u28 28) u58 58) u154 154),Z2382,Z3661⟩,⟨(R u79 (R u78 Z645 78) 79),(R u79 Z1587 79),(R (R Z2618 u59 59) u179 179),(R Z3995 u42 42)⟩,⟨Z922,(R (R (R u36 Z1843 36) u44 44) u164 164),(R u120 Z2907 120),Z4086⟩,⟨(R u21 Z1081 21),(R u120 Z2053 120),Z3309,(R u21 Z1081 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u85 Z1106 85),(R Z2086 u42 42),Z3319⟩,⟨Z285,(R u91 Z1384 91),Z2390,Z3670⟩,⟨(R u78 Z702 78),(R u79 Z1595 79),(R (R Z2644 u113 113) u123 123),Z4000⟩,⟨Z927,(R u37 Z1876 37),(R u57 Z2923 57),Z4091⟩⟩,⟨⟨(R u1 Z43 1),(R u85 Z1157 85),Z2205,Z3427⟩,⟨Z391,(R u21 Z1452 21),(R u79 Z2421 79),Z3756⟩,⟨(R u79 Z764 79),Z1654,(R u120 Z2678 120),Z4019⟩,⟨(R u91 Z970 91),(R u37 Z1908 37),(R u122 (R u121 Z2982 121) 122),(R Z4122 u42 42)⟩⟩,⟨⟨(R u1 Z102 1),Z1213,(R u37 Z2284 37),Z3521⟩,⟨(R u12 Z473 12),Z1518,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3866⟩,⟨(R u79 (R u78 Z807 78) 79),(R Z1737 u42 42),Z2771,(R Z4039 u42 42)⟩,⟨Z1024,(R u37 Z1969 37),(R (R (R Z3184 u58 58) u64 64) u190 190),Z4140⟩⟩,⟨⟨(R u12 Z149 12),(R u57 Z1242 57),(R u78 Z2365 78),Z3606⟩,⟨(R u91 (R u79 Z557 79) 91),Z1553,(R (R Z2563 u58 58) u178 178),Z3917⟩,⟨Z894,Z1811,(R u120 Z2838 120),Z4072⟩,⟨(R u85 Z1060 85),(R u36 Z2018 36),Z3294,Z4160⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u85 Z1111 85),Z2158,Z3325⟩,⟨(R u78 Z291 78),(R (R u91 (R Z1391 u89 89) 91) u123 123),(R Z2406 u15 15),Z3697⟩,⟨(R u78 Z718 78),Z1606,Z2649,Z4004⟩,⟨Z931,(R u37 Z1885 37),(R u57 Z2927 57),Z4098⟩⟩,⟨⟨(R u65 Z64 65),(R u85 Z1170 85),(R (R Z2220 u105 105) u123 123),Z3488⟩,⟨Z402,(R Z1470 u157 157),(R u79 Z2427 79),Z3810⟩,⟨(R u79 Z773 79),Z1658,(R u120 Z2686 120),Z4024⟩,⟨(R u91 Z980 91),(R u101 Z1932 101),(R u57 Z3111 57),Z4126⟩⟩,⟨⟨(R u65 Z116 65),(R u120 Z1218 120),(R u101 Z2311 101),Z3545⟩,⟨(R u78 Z502 78),(R u78 Z1529 78),Z2483,Z3901⟩,⟨(R u78 Z817 78),(R Z1762 u100 100),(R u120 Z2791 120),Z4043⟩,⟨Z1036,(R u37 Z1974 37),Z3226,Z4145⟩⟩,⟨⟨(R u36 (R u12 Z156 12) 36),Z1293,Z2369,Z3612⟩,⟨(R u12 Z570 12),(R (R Z1579 u15 15) u27 27),Z2594,Z3984⟩,⟨Z898,(R u36 Z1819 36),(R u120 Z2842 120),Z4077⟩,⟨(R u85 Z1068 85),(R u36 Z2029 36),Z3300,Z4167⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u21 Z1130 21),Z2170,Z3376⟩,⟨(R u79 Z334 79),(R u91 Z1424 91),(R u79 Z2412 79),Z3743⟩,⟨(R u78 Z722 78),Z1620,Z2656,Z4008⟩,⟨Z936,(R u101 Z1892 101),(R u122 (R u121 Z2974 121) 122),Z4102⟩⟩,⟨⟨(R u65 Z69 65),Z1187,Z2255,Z3498⟩,⟨Z406,(R (R Z1496 u89 89) u125 125),Z2437,Z3817⟩,⟨Z777,(R u37 (R u1 Z1677 1) 37),(R u37 (R u21 Z2710 21) 37),Z4028⟩,⟨Z1001,(R u101 Z1938 101),Z3158,Z4131⟩⟩,⟨⟨(R u65 Z126 65),Z1222,Z2332,Z3550⟩,⟨(R u12 Z516 12),Z1537,Z2487,(R Z3907 u42 42)⟩,⟨Z830,(R u36 Z1773 36),(R u120 Z2795 120),Z4048⟩,⟨Z1040,(R u101 Z1995 101),(R (R (R Z3234 u59 59) u64 64) u191 191),Z4149⟩⟩,⟨⟨(R u36 (R u12 Z161 12) 36),(R (R (R Z1310 u28 28) u58 58) u154 154),(R u78 Z2374 78),Z3639⟩,⟨(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),(R u91 Z1584 91),Z2613,Z3990⟩,⟨Z906,(R (R (R u36 Z1839 36) u44 44) u164 164),(R u120 Z2902 120),Z4083⟩,⟨(R u21 Z1077 21),(R u120 Z2047 120),Z3306,(R u21 Z1077 21)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u21 Z1142 21),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3417⟩,⟨(R Z349 u69 69),Z1431,Z2416,Z3749⟩,⟨(R u79 Z756 79),(R (R (R Z1632 u28 28) u64 64) u160 160),(R u36 Z2663 36),Z4014⟩,⟨Z955,(R u101 (R Z1904 u69 69) 101),(R u122 (R u121 Z2978 121) 122),(R Z4117 u42 42)⟩⟩,⟨⟨(R u1 Z90 1),Z1196,(R (R Z2275 u76 76) u100 100),Z3505⟩,⟨(R u1 Z421 1),Z1507,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3823⟩,⟨Z797,Z1712,(R u101 (R u85 Z2736 85) 101),Z4033⟩,⟨(R (R Z1014 u28 28) u148 148),Z1958,Z3178,Z4135⟩⟩,⟨⟨(R u65 Z130 65),(R u120 Z1226 120),Z2356,Z3560⟩,⟨(R u79 Z551 79),(R u78 Z1542 78),Z2547,Z3911⟩,⟨(R u21 (R u1 Z849 1) 21),Z1785,Z2824,(R Z4068 u42 42)⟩,⟨(R u21 Z1050 21),(R u101 Z1999 101),(R (R Z3260 u123 123) u125 125),Z4156⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),(R u122 Z1327 122),Z2383,Z3663⟩,⟨(R u79 (R u78 Z647 78) 79),Z1588,(R (R Z2619 u59 59) u179 179),(R Z3996 u42 42)⟩,⟨Z923,(R (R (R u36 Z1844 36) u44 44) u164 164),(R u120 Z2908 120),Z4087⟩,⟨(R u21 Z1083 21),(R u120 Z2057 120),(R u120 Z3310 120),(R u21 Z1083 21)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
