import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1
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
private def s2678442 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 126458199326806) (lf 57349) (lf 57349)) (lf 96218610196615) (lf 1044953874094915720) (lf 130307430383788)) (node (lf 11342585993) (lf 12819226791) (lf 5704933395) (lf 1153060609606779068)) (node (lf 12147925125) (lf 12416622745) (lf 6241869907) (lf 3260715)) (node (lf 14966841499) (lf 12953575599) (lf 123710025113761) (lf 3244399))) (node (node (node (lf 9463472261) (lf 2064508) (lf 9463472261) (lf 9463472261)) (lf 97318121824393) (lf 7315497029) (lf 2056439)) (node (lf 11745222791) (lf 106114751783057) (lf 46734747664404) (lf 141304157634752)) (node (lf 10268893319) (lf 9150449853405299277976) (lf 53332555767885) (lf 3326269)) (node (lf 1581217) (lf 141300197744817) (lf 55531981545509) (lf 1179664))) (node (node (lf 4764917767) (lf 1532079) (lf 6375989319) (lf 2039929)) (node (lf 3422740499) (lf 1466515) (lf 51682885648406) (lf 3326217)) (node (lf 13745371906056) (lf 35738222026805) (lf 139103322218701) (lf 3227975)) (node (lf 1351717) (lf 1459221259950268420) (lf 56631493189671) (lf 116559507521576))) (node (node (lf 22541666230281) (lf 15906218149) (lf 8781650092566125265038) (lf 138555311210682)) (node (lf 46732801155093) (lf 846776247694688404) (lf 123709622509721) (lf 3326235)) (node (lf 12550627475) (lf 106115557138605) (lf 12913153249393756520526) (lf 3195229)) (node (lf 125906229469349) (lf 14430101703) (lf 15638257833) (lf 117660629778496)))) (node (node (node (node (lf 1106053) (lf 125359358771296) (lf 1106053) (lf 1106053)) (lf 11745419399) (lf 745549) (lf 7449927727)) (node (lf 9731940485) (lf 16040583343) (lf 14430150867) (lf 8255299647)) (node (lf 7822230218758660702340) (lf 16711688377) (lf 4501428942933745877018) (lf 3211569)) (node (lf 999903581619568790) (lf 1564847) (lf 9445746397716005191840) (lf 3252619))) (node (node (lf 11074117765) (lf 6789194545579406164104) (lf 14832771277) (lf 2056403)) (node (lf 1187857) (lf 106114751733905) (lf 121510599237829) (lf 3187075)) (node (lf 14429642899) (lf 4228341811) (lf 12839366271999406669900) (lf 3277119)) (node (lf 15100813465) (lf 141300197695665) (lf 55531914428452) (lf 98966247473176))) (node (node (lf 11208302727) (lf 4094042157) (lf 7449731087) (lf 1153058410315055288)) (node (lf 10403094675) (lf 29140480991253) (lf 9076798002144061571270) (lf 3195157)) (node (lf 6789122479188201341064) (lf 68723839311925) (lf 14832804045) (lf 3195211)) (node (lf 55528894308389) (lf 15369674949) (lf 56631426072614) (lf 136350717116456))) (node (node (lf 92918464454791) (lf 8707709976289488437388) (lf 1513254010252525584) (lf 68727731888189)) (node (lf 10268876947) (lf 12819308695) (lf 15101272277) (lf 3260709)) (node (lf 12684845197) (lf 139101174472877) (lf 15101321431) (lf 3342685)) (node (lf 125905692565637) (lf 14430036103) (lf 16712016041) (lf 1572928)))) (node (node (node (node (lf 1089541) (lf 138553498501216) (lf 1089541) (lf 1089541)) (lf 1384489) (lf 1794253) (lf 16040706222)) (node (lf 13758472325) (lf 35737416622121) (lf 14430134419) (lf 8188182590)) (node (lf 1252013892092182534) (lf 106115288703145) (lf 16846151899) (lf 3195187)) (node (lf 1318945) (lf 35738356162593) (lf 1859683) (lf 92368640737296))) (node (node (lf 13221798021) (lf 8560118009301034123400) (lf 13758931085) (lf 1728691)) (node (lf 7674638247921714299016) (lf 3959857203) (lf 972894631594852500) (lf 3260675)) (node (lf 1761431) (lf 4501284810151336230938) (lf 139103322218715) (lf 3178821)) (node (lf 10805780625) (lf 9445602264933595545760) (lf 1062977070778040516) (lf 123155503644696))) (node (node (lf 13355901063) (lf 7315365933) (lf 16040730831) (lf 1024123)) (node (lf 14161240211) (lf 29140413874196) (lf 9076798002144061472918) (lf 3326229)) (node (lf 7969822190145161576584) (lf 11658900736126696767532) (lf 1826911) (lf 3342667)) (node (lf 55528894275589) (lf 125907840311429) (lf 9076843046387410583718) (lf 117659824472116))) (node (node (lf 11342520455) (lf 7449485359) (lf 15101206733) (lf 68727664771132)) (node (lf 14295408787) (lf 855785096216887446) (lf 14564368537) (lf 3211559)) (node (lf 990879889287708812) (lf 16980091061) (lf 1008928926708973774) (lf 3309923)) (node (lf 1026919682631049348) (lf 14027382981) (lf 68726792429613) (lf 123159530176596)))) (node (node (node (node (lf 4630618117) (lf 1884262) (lf 4630618117) (lf 4630618117)) (lf 26391030841380) (lf 5436448837) (lf 811091)) (node (lf 96216999387271) (lf 35737416572945) (lf 51132995624981) (lf 141304224751809)) (node (lf 118207768879251) (lf 106115288604825) (lf 1810525) (lf 3178813)) (node (lf 53330676293649) (lf 35738289143840) (lf 15436906723) (lf 117657408552976))) (node (node (lf 2617319431) (lf 483375) (lf 1695823) (lf 2040055)) (node (lf 1204243) (lf 1482931) (lf 52232641470535) (lf 3350935)) (node (lf 13745439023113) (lf 12550824091) (lf 16980353243) (lf 3293509)) (node (lf 15100813457) (lf 1613893) (lf 1062977070777794724) (lf 136349643374616))) (node (node (lf 13745036271623) (lf 11879686285) (lf 13893165199) (lf 1007675)) (node (lf 46730922074131) (lf 101716973625493) (lf 136903762043093) (lf 3293463)) (node (lf 155037179789339) (lf 139101174472891) (lf 6510338135) (lf 3293521)) (node (lf 99517413531813) (lf 56630687948871) (lf 15638257893) (lf 1474612))) (node (node (lf 92919001325701) (lf 11879702695) (lf 1008921229322190992) (lf 141304224653533)) (node (lf 14295441557) (lf 1107989974287171734) (lf 136904298930329) (lf 3326247)) (node (lf 990895282853150860) (lf 4362592303) (lf 53332622934096) (lf 3309933)) (node (lf 56627600613383) (lf 15638143173) (lf 139104127590605) (lf 136353669906516))))) (node (node (node (node (node (lf 155653) (lf 1753174) (lf 155653) (lf 155653)) (lf 11342766215) (lf 1044953874766020744) (lf 138554371571884)) (node (lf 11342651529) (lf 11745419407) (lf 6107619411) (lf 1139548160517701820)) (node (lf 14295408773) (lf 16711622837) (lf 8255152219) (lf 3309867)) (node (lf 14966513807) (lf 1581247) (lf 141302345441441) (lf 3285391))) (node (node (node (lf 10000343173) (lf 138555109113976) (lf 10000343173) (lf 10000343173)) (lf 128104984289447) (lf 7315628109) (lf 2023635)) (node (lf 13892706439) (lf 106114751766697) (lf 50583239688212) (lf 141304157438144)) (node (lf 118207768879239) (lf 1531963) (lf 68725987057749) (lf 3162431)) (node (lf 1843361) (lf 141300197744801) (lf 59930162274341) (lf 136349106503696))) (node (node (lf 4765048839) (lf 12483674284) (lf 7449731143) (lf 141303956054201)) (node (lf 5570224147) (lf 1482805) (lf 47834259308566) (lf 3178765)) (node (lf 17593863946248) (lf 68723839311931) (lf 15101305037) (lf 3293511)) (node (lf 29140078370853) (lf 14295867589) (lf 61029808136231) (lf 117659019165736))) (node (node (lf 9739988966106397196292) (lf 12684992653) (lf 1712209) (lf 2072701)) (node (lf 46732801122309) (lf 846777897163456660) (lf 16711885015) (lf 3326241)) (node (lf 12684894363) (lf 12953559221) (lf 123710025195735) (lf 3244381)) (node (lf 125905424130181) (lf 15503843527) (lf 16712016101) (lf 123158187999296)))) (node (node (node (node (lf 1204357) (lf 126458870415456) (lf 1204357) (lf 1204357)) (lf 15503581351) (lf 745551) (lf 1648378493358686254)) (node (lf 11611021453) (lf 16040452239) (lf 14698586323) (lf 8255168575)) (node (lf 1237015) (lf 12416524441) (lf 14967087323) (lf 3260721)) (node (lf 999903581619568782) (lf 1581121) (lf 9445746397716005126304) (lf 3187075))) (node (node (lf 13221601413) (lf 8560118009301034123428) (lf 15906513101) (lf 2056371)) (node (lf 2951623176328392572936) (lf 864788446912544936) (lf 119311307415701) (lf 3195139)) (node (lf 14429642899) (lf 4228341787) (lf 12839492374438441861196) (lf 3309887)) (node (lf 12953329809) (lf 141300197695649) (lf 59380406452260) (lf 105563317338136))) (node (node (lf 13355786375) (lf 7315267629) (lf 4058707078566841466894) (lf 1121531562716496056)) (node (lf 14161191059) (lf 33538661720085) (lf 8191327264458147414166) (lf 3227925)) (node (lf 7969714099905612644488) (lf 68723839311917) (lf 16980353237) (lf 3244363)) (node (lf 55528088969221) (lf 14295801989) (lf 131407143297191) (lf 138549740404776))) (node (node (lf 9731907719) (lf 1433647) (lf 15101206735) (lf 68726792364093)) (node (lf 99516071190675) (lf 12416508055) (lf 136904298930389) (lf 3309861)) (node (lf 14832328845) (lf 16980123837) (lf 15101321423) (lf 3244383)) (node (lf 125906229436549) (lf 15503777927) (lf 1117020816129425576) (lf 136352327729216)))) (node (node (node (node (lf 1409359877) (lf 126459138850916) (lf 1409359877) (lf 1409359877)) (lf 26940786663461) (lf 1794255) (lf 1007715)) (node (lf 13758734477) (lf 26941189333009) (lf 14698569875) (lf 8188051518)) (node (lf 1252047976952643590) (lf 106115288703129) (lf 14967070875) (lf 3227955)) (node (lf 35736342700049) (lf 35738221944865) (lf 6913040483) (lf 98965710602256))) (node (node (lf 7231862348606289805445) (lf 8560118009301034107016) (lf 15906611405) (lf 1126035161941164210)) (node (lf 7674638256168252850316) (lf 3557187603) (lf 990909030104334484) (lf 3293443)) (node (lf 14429642887) (lf 12819341499) (lf 15101305051) (lf 3195205)) (node (lf 12953329817) (lf 9445602264933595480224) (lf 1062977070778040484) (lf 125354526933016))) (node (node (lf 13356032135) (lf 3984766962290204639244) (lf 14027448463) (lf 8389615707)) (node (lf 7748434236364146507923) (lf 32988905898004) (lf 9076798001593970114710) (lf 3211543)) (node (lf 7969822190145161560200) (lf 11658900734477227950124) (lf 53332690034775) (lf 3211601)) (node (lf 10773132750418941878276) (lf 125908377182341) (lf 9076870068535266164902) (lf 123157382692916))) (node (node (lf 84122371432581) (lf 4228243495) (lf 14027432081) (lf 563017030879117372)) (node (lf 117110136283283) (lf 1107989974287270054) (lf 136903762026649) (lf 3227943)) (node (lf 990895282853200020) (lf 16980091053) (lf 1843297) (lf 3342691)) (node (lf 1368103) (lf 14564253893) (lf 1639378441399468108) (lf 125358553464916)))) (node (node (node (node (lf 2483200005) (lf 136354877866086) (lf 2483200005) (lf 2483200005)) (lf 22542538801160) (lf 6241787981) (lf 811059)) (node (lf 113809185431687) (lf 11215908654132681342992) (lf 51132995510293) (lf 141304224555201)) (node (lf 10268893319) (lf 136902151184553) (lf 53332555817045) (lf 3244349)) (node (lf 1297089473536073744) (lf 35738289045536) (lf 1876069) (lf 123154966773776))) (node (node (lf 4764803079) (lf 163831125229612) (lf 5436465223) (lf 16577781975)) (node (lf 1543675923) (lf 12550840499) (lf 47834326425623) (lf 3178761)) (node (lf 18143619768329) (lf 16845856923) (lf 123709890928845) (lf 3342661)) (node (lf 15101075617) (lf 55531042086981) (lf 1892455) (lf 138548666662936))) (node (node (lf 22541666164743) (lf 15906250925) (lf 16040845519) (lf 16980599003)) (node (lf 46732801122323) (lf 846777897163571364) (lf 119311441764505) (lf 3326231)) (node (lf 1269907) (lf 12685107381) (lf 6510338127) (lf 3342673)) (node (lf 95119098552453) (lf 56630687883271) (lf 128108608659625) (lf 136351522422836))) (node (node (lf 10268778629) (lf 12819243183) (lf 1728595) (lf 139104127525053)) (node (lf 99516071190661) (lf 1107989973884518550) (lf 16711884953) (lf 3162411)) (node (lf 10403111055) (lf 1432179870104240174) (lf 53332622934048) (lf 3342701)) (node (lf 1324083581899038726) (lf 1044953874766020804) (lf 139104127590573) (lf 138552693194836))))) (node (node (node (node (node (lf 155655) (lf 136353804124246) (lf 155655) (lf 155655)) (lf 15503532199) (lf 1044953874766004360) (lf 1957999)) (node (lf 6198790635083801870468) (lf 16040452263) (lf 5839151123) (lf 1153060608667254972)) (node (lf 14295670933) (lf 12953526441) (lf 6376087635) (lf 3326251)) (node (lf 855771900466610318) (lf 12953575599) (lf 9445746397716005191888) (lf 3309935))) (node (node (lf 11074084997) (lf 101716168335497) (lf 6241755149) (lf 2023603)) (node (lf 13892968591) (lf 97318390276241) (lf 121510330785941) (lf 141303889002688)) (node (lf 14429659287) (lf 4228358203) (lf 68725987057741) (lf 3211583)) (node (lf 10805780625) (lf 106115557171377) (lf 59380406698052) (lf 138548129792016))) (node (node (lf 2582715319200744800263) (lf 1417261) (lf 5302181903) (lf 1153058410315186392)) (node (lf 3025491222364862709779) (lf 33538661834789) (lf 51682885550102) (lf 3260685)) (node (lf 17593863929864) (lf 68723570860085) (lf 16980386013) (lf 3342663)) (node (lf 55528357437477) (lf 15369609413) (lf 60480052543558) (lf 123156577386536))) (node (node (lf 9740061023700435124228) (lf 15906349229) (lf 53331750412305) (lf 68727732019293)) (node (lf 10182836929063844724740) (lf 12416606375) (lf 14564384921) (lf 3178789)) (node (lf 14832378011) (lf 139101174472885) (lf 15101321435) (lf 3277149)) (node (lf 99517413499013) (lf 13893165191) (lf 136904835899561) (lf 125357211287616)))) (node (node (node (node (lf 1204359) (lf 1835104) (lf 1204359) (lf 1204359)) (lf 15503515783) (lf 181425459019852) (lf 131407143362735)) (node (lf 13758505101) (lf 8781505959783715618958) (lf 14295916691) (lf 7449862207)) (node (lf 47830433718291) (lf 16711622825) (lf 16846135515) (lf 3326257)) (node (lf 999903581619536014) (lf 35738356260913) (lf 9445746397715736690848) (lf 3219847))) (node (node (lf 11074183301) (lf 8560081976655523119240) (lf 14832738501) (lf 1859795)) (node (lf 6493974569610265067656) (lf 797232803100295312) (lf 990910679573217476) (lf 3227907)) (node (lf 1237127) (lf 8254906427) (lf 12839492372788973043788) (lf 3326271)) (node (lf 15100813457) (lf 7121298999747529801888) (lf 130307766132933) (lf 116558433779736))) (node (node (lf 11208351879) (lf 4094009381) (lf 14027448519) (lf 1153058409375531192)) (node (lf 12013723795) (lf 32988906012708) (lf 9076798002144061571222) (lf 3277077)) (node (lf 7969822190145161576596) (lf 68723570810925) (lf 16980353229) (lf 3260747)) (node (lf 29140078338053) (lf 15369543813) (lf 9076870068535266394310) (lf 105565196386356))) (node (node (lf 92919001325703) (lf 3288719399) (lf 14027448465) (lf 68727664902236)) (node (lf 117108257235091) (lf 12013854871) (lf 123709622493337) (lf 3326245)) (node (lf 14832279693) (lf 12685058221) (lf 14967070935) (lf 3318163)) (node (lf 810742502202318980) (lf 127008023044231) (lf 1941613) (lf 138551351017536)))) (node (node (node (node (lf 2483101701) (lf 1867876) (lf 2483101701) (lf 2483101701)) (lf 22542605918217) (lf 14631420108) (lf 1007699)) (node (lf 918828891648401540) (lf 35737416605737) (lf 981902380739747986) (lf 7382745150)) (node (lf 10268893331) (lf 136902151184565) (lf 14698569883) (lf 3309875)) (node (lf 53328528744465) (lf 292768064666468384) (lf 194620404039779) (lf 105562780467216))) (node (node (lf 1105927) (lf 385069) (lf 15906480269) (lf 16712130791)) (node (lf 7674638256168252850312) (lf 3959840787) (lf 990910679573102740) (lf 3318163)) (node (lf 1253401) (lf 16845873339) (lf 139103053766869) (lf 3227973)) (node (lf 15100813465) (lf 9445602264933327044768) (lf 1044961022799544484) (lf 126454038577176))) (node (node (lf 7305658333200028598407) (lf 11879686309) (lf 14966972615) (lf 8389615675)) (node (lf 1220629) (lf 103915996995749) (lf 123709622509781) (lf 3227927)) (node (lf 1269787) (lf 106115557187765) (lf 6510338139) (lf 3244369)) (node (lf 10773348923201055662084) (lf 1026937276964839556) (lf 9076870067985174806694) (lf 125356405981236))) (node (node (lf 92918464454789) (lf 7449468967) (lf 123709085556881) (lf 68726725247036)) (node (lf 10268876933) (lf 1107989974287270038) (lf 16711950553) (lf 3260711)) (node (lf 990895282853200012) (lf 1564735) (lf 53332690051153) (lf 3178861)) (node (lf 25841275035655) (lf 14564335815) (lf 1639370194458083372) (lf 126458065109076)))) (node (node (node (node (lf 4630683653) (lf 138553901154406) (lf 4630683653) (lf 4630683653)) (lf 26391030841352) (lf 7315529805) (lf 679987)) (node (lf 11745239183) (lf 106114751783081) (lf 50583239802948) (lf 141303956119745)) (node (lf 1253527) (lf 136902151184537) (lf 68725987057755) (lf 3277117)) (node (lf 1319065) (lf 35738154827808) (lf 59930162520133) (lf 125353990062096))) (node (node (lf 1543626759) (lf 1433773) (lf 6376005711) (lf 2023655)) (node (lf 3422724115) (lf 12148170899) (lf 52232641372183) (lf 3211529)) (node (lf 18143619751945) (lf 9224227824150620029082) (lf 139103322218709) (lf 3162439)) (node (lf 123708011454617) (lf 55531042021381) (lf 61029808365639) (lf 98967321215016))) (node (node (lf 13745036271621) (lf 12684992677) (lf 14966972559) (lf 16980598971)) (node (lf 29138736029701) (lf 846777897163571348) (lf 15101272279) (lf 3195163)) (node (lf 1532059) (lf 139100906021045) (lf 6376087639) (lf 3162451)) (node (lf 125905692598437) (lf 1468220762757849094) (lf 16712016103) (lf 138550545711156))) (node (node (lf 11342520453) (lf 11879702671) (lf 5839167571) (lf 1153060609606910172)) (node (lf 117108257235077) (lf 12953526453) (lf 9150593986187843240088) (lf 3195179)) (node (lf 12819062935) (lf 12953575611) (lf 53332622835744) (lf 3162479)) (node (lf 1324114368627269638) (lf 972891882010476680) (lf 130307497500845) (lf 123159664394326))))) (node (node (node (node (node (lf 141838207991812) (lf 138552827412566) (lf 141838207991812) (lf 141838207991812)) (lf 127004935774343) (lf 647245) (lf 7449927759)) (node (lf 1207006484530044932) (lf 12819226767) (lf 12470404365078758055954) (lf 8255299679)) (node (lf 117110136283269) (lf 12953526425) (lf 8255168603) (lf 3178801)) (node (lf 999887088542466190) (lf 1564859) (lf 8302034753247350751392) (lf 3342703))) (node (node (lf 13221568645) (lf 128104447385737) (lf 14027432133) (lf 2056419)) (node (lf 927837190414786694) (lf 106114751766673) (lf 117112149942421) (lf 3162371)) (node (lf 1237139) (lf 4094124083) (lf 68725718556749) (lf 3244351)) (node (lf 12953329817) (lf 141300197728433) (lf 59380406698020) (lf 92369177608216))) (node (node (lf 10134560903) (lf 3288703013) (lf 7449862223) (lf 1153058410315186360)) (node (lf 10134659219) (lf 33538661834773) (lf 119311441649815) (lf 3178773)) (node (lf 101715094446217) (lf 35738221977645) (lf 139103053717709) (lf 3162443)) (node (lf 29139809902597) (lf 13758931077) (lf 60480052543526) (lf 1376296))) (node (node (lf 84122371432583) (lf 15906218125) (lf 53331750395921) (lf 68727732019261)) (node (lf 10182981059645083369476) (lf 12819308711) (lf 136903762043033) (lf 3227941)) (node (lf 10403094669) (lf 12953559213) (lf 123710025162959) (lf 3293533)) (node (lf 125906229502117) (lf 15503909063) (lf 15638241449) (lf 126456722931776)))) (node (node (node (node (lf 9798992004) (lf 136354475212896) (lf 9798992004) (lf 9798992004)) (lf 1035923583082487942) (lf 1695949) (lf 16040902862)) (node (lf 11610988677) (lf 1450033) (lf 14698602707) (lf 8188182622)) (node (lf 47830433718279) (lf 16711622809) (lf 14832853147) (lf 3162419)) (node (lf 999903581216882830) (lf 35738356260897) (lf 9445746396616225063072) (lf 83572547584016))) (node (node (lf 13221666949) (lf 8560118005452542083208) (lf 15906480325) (lf 1859763)) (node (lf 7674566190327676371080) (lf 1466419) (lf 990910679573217428) (lf 3252619)) (node (lf 14429642887) (lf 3959840795) (lf 123709890978005) (lf 3350935)) (node (lf 15101075617) (lf 9445602264933595545776) (lf 130307497435301) (lf 117657945423896))) (node (node (lf 11208417415) (lf 7315234853) (lf 14966989007) (lf 2056315)) (node (lf 14161207443) (lf 32988906012692) (lf 9076770979996205891734) (lf 3293461)) (node (lf 7969822186296669536392) (lf 11658630518499585720364) (lf 9298167940976811344076) (lf 3293515)) (node (lf 55528894341157) (lf 125908377247941) (lf 9076870068535266394278) (lf 116560312827956))) (node (node (lf 10268778631) (lf 4228259887) (lf 123709085573265) (lf 68727664902204)) (node (lf 12147925139) (lf 16577454247) (lf 16711885013) (lf 3162407)) (node (lf 846764701211852940) (lf 139100905971885) (lf 14967038159) (lf 3162467)) (node (lf 1026915284316102788) (lf 1035945575865442438) (lf 68726792429645) (lf 117661971955796)))) (node (node (node (node (lf 4630585349) (lf 138553766936676) (lf 4630585349) (lf 4630585349)) (lf 26940786647049) (lf 1679437) (lf 1007667)) (node (lf 9731956871) (lf 26941055115281) (lf 1744981) (lf 141304224751841)) (node (lf 10268893331) (lf 101716973658265) (lf 9224371956933029675162) (lf 3326259)) (node (lf 53330676293657) (lf 35738289143856) (lf 15504023779) (lf 116557896908816))) (node (node (lf 1543577607) (lf 483373) (lf 8707854109071898083468) (lf 16712130775)) (node (lf 7674638256168252833928) (lf 1378133375302656018) (lf 1761367) (lf 3326211)) (node (lf 18143619768341) (lf 16845889723) (lf 14832853205) (lf 3260741)) (node (lf 12953329809) (lf 9445602263833815416992) (lf 1062975421309026468) (lf 1245208))) (node (node (lf 1122313) (lf 12685025453) (lf 16040714439) (lf 1007707)) (node (lf 29138736029715) (lf 103916265447589) (lf 14564384981) (lf 3277079)) (node (lf 155037179535378) (lf 12953559227) (lf 53332690001999) (lf 3260753)) (node (lf 10773348927599370608644) (lf 1630279) (lf 136904835916005) (lf 126455917625396))) (node (node (lf 9731907717) (lf 7449600047) (lf 15101206673) (lf 141304224768237)) (node (lf 12147957909) (lf 1107986675349635222) (lf 15101272217) (lf 3309863)) (node (lf 990895282450497676) (lf 4362592315) (lf 53332690051105) (lf 3195245)) (node (lf 56628003282983) (lf 14564253833) (lf 1639378441399271468) (lf 1736788)))) (node (node (node (node (lf 4630814725) (lf 2031736) (lf 4630814725) (lf 4630814725)) (lf 26391030824968) (lf 6241755205) (lf 67076786634802)) (node (lf 13892722831) (lf 97318524493969) (lf 50583239802900) (lf 141304157634784)) (node (lf 14429659287) (lf 136901614182553) (lf 68725718605909) (lf 3309885)) (node (lf 1319057) (lf 106115691323553) (lf 59930162520101) (lf 126453501706256))) (node (node (lf 2617434119) (lf 1532077) (lf 7449747535) (lf 2023639)) (node (lf 5570207763) (lf 1532083) (lf 51682885648454) (lf 3293449)) (node (lf 17593863946260) (lf 1548349) (lf 15101305045) (lf 3211591)) (node (lf 123708011454609) (lf 1459212463857246212) (lf 61029808365607) (lf 105564391079976))) (node (node (lf 22541666164741) (lf 11611185293) (lf 16040714383) (lf 16846119099)) (node (lf 46730922074117) (lf 828761849185206420) (lf 136904298930391) (lf 3293467)) (node (lf 1794203) (lf 16980091067) (lf 6376054863) (lf 3178845)) (node (lf 99517145063557) (lf 1468229558850871302) (lf 136904835915945) (lf 116561118134336))) (node (node (lf 10268844169) (lf 16040468655) (lf 6107603027) (lf 1153060609606910140)) (node (lf 117110136316053) (lf 12416622761) (lf 6376104027) (lf 3244331)) (node (lf 14966546575) (lf 12953575611) (lf 53332488618016) (lf 3211631)) (node (lf 11745435815) (lf 1044949476048404616) (lf 139104127393965) (lf 125358687682646))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20961ec8557097d 0xbe2413c54b0d05 0xb8a178c2f10c4a 0x79608081e506da) (w 0xb8a17cc2b905e9 0x1a4a414c10103be 0x11f4260482b8ca2 0x19b430a849c905b)) (q (w 0x20c630a8692905f 0xb3a218c4310129 0xc4c16e483381c2 0x8841d6483586c6) (w 0x18bc2e74221844a 0x159420a42258c4a 0x130241cc56b106f 0x3c4007483b8c3a))) (q (q (w 0x12b4257802f107b 0x210631484ae907f 0x11f424f48438cfa 0x45408d800e908b) (w 0x132c31184d0908f 0x13462b383e10997 0x41c424c3cb0961 0x1bd63c186f49097)) (q (w 0x21363f5831f0f7d 0x213e40881af0fd9 0x1efa428c1a902a1 0x90a429c3170626) (w 0x5421bfc37f070a 0x164c2e24855834e 0x1f6c27787ce90af 0x13ec27b880e90b3)))) (q (q (q (w 0x1ee427a87b090b7 0xc74426485b90b6 0x217e3c6874890bb 0x213442e83190f91) (w 0x1f8c18c8854909b 0x21760a881a90f8a 0x21863df85e70fc9 0x1efa431c4f10fbd)) (q (w 0x1eaa432c3070616 0x219e43287a7060a 0xbd2434c3e70ba1 0xf9c267486b8c7e) (w 0x1eac18d87b890db 0x1a3a426c84d0f4e 0x1854347486f8ca2 0x12b2439c4bf10e3))) (q (q (w 0x13dc3f148758786 0x21e6328869090ef 0x132a43dc1d90485 0x197419e487d87d2) (w 0x1b763c686dc90ff 0x522440c62505b9 0xa8c1214883833a 0x221e1e184b4910b)) (q (w 0x1b62444c19d030d 0x18ac33f46b58d6a 0x1f3418c87bc8db3 0x1db43a7485390a6) (w 0x222e11d840d0e06 0x1922446c20305ed 0xaf416e488f8c72 0x111422488729123))))) (q (q (q (q (w 0x224e2f4864a888b 0x1a0244ac3e9001d 0x1ae4382489786ca 0x80c17847058476) (w 0x16a244dc3831133 0xdc4340489d8c36 0x22861eb84be913f 0x52a451c65d0485)) (q (w 0x229e07c88a5833a 0x1f3a36ac7890da9 0x12ba454c0f701f2 0x152420a48ab8a96) (w 0x1ef229bc537115b 0x1b6a457c3010616 0x22c608886db8d72 0x2012459c2550485))) (q (q (w 0x133a45ac4e509f6 0x56c00748b787d2 0x174e31e85d29173 0xbc245dc37105b9) (w 0xae445d48bd83fe 0x1eea45fc1051177 0x6f43e648c18a46 0x17b434248c38fa6)) (q (w 0x231e2b484ca918b 0xbda464c6570d25 0x1a4a465c6230c62 0x14e420a48cd8c2e) (w 0x234630e84a0919f 0x8c2381c7030475 0x1302469c5e1040e 0x18fc17b48d59062)))) (q (q (q (w 0x20fe29b883e91af 0x18ca46cc1c905a5 0x40c25a48db8a1a 0x105400785490786) (w 0x20fe41f848b091a 0x19c246ec549110d 0x194433748df8ca2 0x238e0e482cc91c3)) (q (w 0x15c2472c0f502a5 0x6340c284550a26 0x239e1e485b48a27 0x20fa474c559097d) (w 0x23ae02983e309de 0x217e206885f0efd 0x1e2435648ed8c16 0x23c600386ff11df))) (q (q (w 0x16c42da82610c05 0x96c130823291e7 0xdbc12142338c06 0x23de0e4821891eb) (w 0x1d2a47ac35d11e9 0x23be206800711de 0x1d2a47cc3d311e5 0x184c2d348fb8f12)) (q (w 0x23fe15c82de91fb 0x24060af85390a2d 0x90a481c5f90b61 0x233a1afc35f06e6) (w 0xbc21b48cf8a9a 0x241e0e485a8920b 0x34a35bc6b90d6d 0x1e2c3a346b9857a)))))) (q (q (q (q (q (w 0x1b0e043840d0d86 0x242624e86190b49 0xb741c3825d0485 0x242e15c82f905be) (w 0x18ca486c0ef001d 0x11f4474490f857e 0x224607788909223 0x90a489c0ef1175)) (q (w 0x40445d4915857e 0x2466328866c922f 0x246e23e83d711d1 0xdfa48ec1c90b55) (w 0x247e1db83b506ce 0x18d432349218342 0x1abc35680069247 0x1abe184864c8d5b))) (q (q (w 0x127a492c61d093d 0x9e41d749278a46 0x249416849298502 0x24ae0f9821a924b) (w 0x24b614082790765 0x50a497c15d0311 0xd24338493180c2 0x24d638287869267)) (q (w 0x19b249bc10b027d 0x245417a49398842 0xb6a49ec20b1277 0xcdc319493f8572) (w 0x82c121893d057e 0x250e0ae81749283 0x24fa478c8f10475 0x185c167494583ce)))) (q (q (q (w 0x251e499834901c2 0x103237fc6ff0475 0xd54121474b8e96 0xdb41ad82429293) (w 0x252e31582e086b7 0x2344168494d913e 0x254601682dc929f 0xb424a9c25d05b9)) (q (w 0x22c134495581c2 0x255e15782e084d3 0xbe24acc303127d 0x17ec2d9495b8606) (w 0x257e1dc84a092bb 0x1a9e35486a7000d 0x2112354c3830759 0x13124b0c52301c2))) (q (q (w 0x246c40149638216 0x1c941bd491b87ce 0x10343a4878d12cb 0x25a60af841492cf) (w 0x25ae4898917001d 0x24d24b6c5590af5 0x1a4c13b860b06ee 0x13bc32249358d1e)) (q (w 0x25c6277864a92df 0x63a4b9c3d30b69 0xd8c16e416382c6 0x3740a2497581aa) (w 0x246e48d87f692ef 0x246a4bcc15b02e5 0x22c05948eb91d6 0x25ee30b86709237))))) (q (q (q (q (w 0x22445c497d859e 0x12ac254817902e6 0x12ae1e984b48953 0x5960c781650319) (w 0x22e624682c10c65 0x3c44bfc15b01a5 0x260e24682c11303 0x2ba4c2c4fb0c95)) (q (w 0x13cc325407380e6 0x262627d8644930f 0x13324c5c19d0299 0xc3c4c3498d8912) (w 0x263e187864a930f 0xce619d83390c65 0x29a039c08900e5 0x20c0a940a78506))) (q (q (w 0x264608584c28677 0x25224c9c2990739 0xd9c121494986c2 0xc0c323436786ae) (w 0x265e2b48586932b 0x63a4ccc3b90969 0x5861c3812702c2 0xb440c7c61b0b4d)) (q (w 0xec415089489337 0x95416d499d876a 0x267e12d867f0c56 0x19224d0c09d0169) (w 0x165c2e849a389d6 0x25624d2c6350bae 0x13224a8c2b912a2 0x133a4d3c48f0ac6)))) (q (q (q (w 0x26a631f812b0922 0x16944d5c6130cd9 0x26be2c985c6935b 0x1d4c399c78d0e65) (w 0x26ce2f1864a9363 0x8fc15d81ef05b5 0x14402982f6936b 0x26e622b8610936f)) (q (w 0x26ee30386091115 0x192a4dec5970b9d 0xa0410749bf8bba 0x133c17b82f5136e) (w 0x11c42c749c1824a 0x16224e2c5411387 0x23924e3c5630a66 0xf5c2ea48e580f6))) (q (q (w 0xbda4e5c6051393 0x273e0f989cd8216 0x27460a880230299 0x274e31a85d70c95) (w 0x25241bf82790769 0xa9c1bf49d586c2 0xa324ebc3b1076e 0xdfc15089d9813a)) (q (w 0x275c1b0894913aa 0x275610582f286c3 0x1a6c4edc5450d01 0x277e0ae833c93bb) (w 0xb8a4f0c4d51319 0x100a4f1c023004a 0x9ec4594085810a 0x279602585d09167))))))) (q (q (q (q (q (q (w 0xb7417182bb1165 0x18bc16f49e7876e 0x1ade35b800693d3 0x6324f5c20d05ed) (w 0x7ac16f49ed813a 0x27c614282f293df 0xae417c828105ed 0x27d631e89d493e7)) (q (w 0xb7a4fbc63d05f1 0xa643d0495392a6 0xbc4141818c93f3 0x9e417849fb8712) (w 0x27fe014817893fb 0x242a500c5930b91 0x27c230490b93e6 0x280e34e888e88c3))) (q (q (w 0x2816024804d0159 0x12ba503c04f05e5 0xd641214a098a7a 0x27f41da4a0b86d2) (w 0xe0c17849fd8702 0x283e08e814c941b 0xf0420688fb0e69 0x19f431385b691f7)) (q (w 0xd944f383b09423 0xa412f81ee93cf 0x10c601584309427 0x1342053c04d014d) (w 0x18e44ad44d189ba 0x265631c899492b7 0x226a41ac0f71069 0x1c4469489b825a)))) (q (q (q (w 0x2546181895091a7 0x280a039c1b100e5 0xdbc4cf4a03862a 0x24f631e893c933f) (w 0x111250ac1ab13ad 0x6ac1b044458abe 0x250631e894086c3 0x1a359c6b3000d)) (q (w 0x1ac400346ab8d56 0x1ac637d823a800f 0x8ea37dc6fd0475 0x1c4c15b423b8e02) (w 0x1c0638882b68dfb 0xada388c715056d 0x1c5c15b470f8e1e 0x1c4e3a3840c856f))) (q (q (w 0x103238ac7490819 0x1d3c20647178e9a 0x10363a8840c8e8f 0x1652243c75d090d) (w 0x1dc42ca47498ee6 0x16563b785948e9b 0x1bba391c78b0e45 0x1e2c39e46ef8f16)) (q (w 0x1d3e3c5877c8e7b 0x1c3a358c78b0d61 0x1e2c389470f8f16 0x121e3c584868e27) (w 0x1b222cac78b0b29 0x1e343b046c98f1a 0x1d763c687768ea3 0x1bea355c78d0d55))))) (q (q (q (q (w 0x1e3438046fb8f1a 0x1c563c687148e03 0x1b9a365c7890d95 0x1e2437946e78f12) (w 0x1cd63c487348de7 0x1bf23a0c7890e81 0x1e0c37446fd8f12 0x1cde3c187368dd3)) (q (w 0x1c2a362c7830d89 0x1e0c3ab470b8f06 0x1e3c180068eaf 0x1c5a11dc7830475) (w 0x1db435f47178f06 0x1b3e3b686ce8d7f 0x1ce236fc76d0dbd 0x1db43a147398eda))) (q (q (w 0x1d663b687588e87 0x1aca3b0c76d0ecd 0x1db43a346b38eda 0x1cb6397872c8e8f) (w 0x1b82376c72f0dd9 0x1cbc37c46e18e5e 0x1b0639786c08df3 0x1c82368c72f0da1)) (q (w 0x1cbc37147218e5e 0x1c36397870c8dc7 0x226a15bc72f056d 0x24f4178472f860a) (w 0x12a60cf84a88ecf 0x266a3b6c63f1381 0x45c007476f8392 0x72444e82cc8ee3)))) (q (q (q (w 0x1dde1e5800e8ee7 0x12bc25a877d891a 0xac447847838a7a 0xb3c0e387898566) (w 0x940f7478b85a6 0xb323c6c2df12a6 0x18f42e8418f831e 0x1a0244ec2051137)) (q (w 0x18a449ec60104ca 0x210c25784b5085e 0x3a4cdc53d1087 0x222a4e0c0ed01fa) (w 0x169c2d4824b0842 0x28660ef82de942f 0x232c50dc203001d 0x24f649e867c943b))) (q (q (w 0xed250fc061043d 0x282c1508a218702 0x14642bd49d793ae 0x28961dc84b29447) (w 0xaec513c02d05b5 0x267c13d8243136a 0x26d64f383b70762 0xb8c514ca1302f1)) (q (w 0x26ae4d585a69457 0x28b6240847f11dd 0xb3a517c2610c01 0x96c45148d191a2) (w 0x23c2451c6850d02 0x26d2518c1f703f2 0x9840f749b586ca 0x18ac16d82dd005a)))))) (q (q (q (q (q (w 0x862519c6850d02 0xa841214a3583e6 0x15c05b42a7854e 0x8440e08a13043e) (w 0x28e60458242946f 0x1a0a464c5551191 0x23417086010c56 0x28ee0bc8a130116)) (q (w 0xd4a51ec629099d 0x240251fc6b10e32 0x240632d856d091e 0xaf4248812901a5) (w 0x1b5a520c0ef02b6 0xeb2521c113000e 0xe0c17a4a4585fa 0xae417e8131148f))) (q (q (w 0x167430f4a498c7e 0x293606a84a09497 0x15ea527c51b0939 0x4fa528c51b0aaa) (w 0x23124e7c219139e 0xbf449f4a538a32 0x295e0e082e094ab 0x10c252cc2b901aa)) (q (w 0x5e42598a3b04ce 0x18ac2a581050d06 0x5e450982e094b7 0x296e52d854b020a) (w 0x12ba52ec0070d99 0x29860828a5f89ae 0x3a531c4890a96 0xaf42668a65825e)))) (q (q (q (w 0x9540f74a678c4a 0x299c1708a3714d3 0x14641e5857b0aa2 0x122410884af0962) (w 0x72c1df4a3789ae 0x296a533c5a50b4e 0x3544e74a5b8912 0xbf449f82dd0382)) (q (w 0x1c4c3af852c939f 0x18fc15c89ce94d7 0x29b60cf8794939f 0x1e62537c251147d) (w 0x4142574a71833e 0x151c43a4a738a96 0x29d62b6841490eb 0x5fc0594a778ade))) (q (q (w 0x22403b80b694f3 0x29f628c849e94f7 0x29fe396865906f5 0x1dc20a846d016d) (w 0x22c0564a818112 0xbf417a4a83812e 0x2a1e1c18a44950b 0x2a2624484d70999)) (q (w 0x15fa43ec12f10f9 0x1c641a74a8b8a46 0x29862448a60951b 0x1d1c38183250d21) (w 0x22de09788b6951f 0x87c2d5805f077d 0x2a4e2b784ca9523 0x299254ac6550ce1))))) (q (q (q (q (w 0x9c434841298252 0x9c434a4a6584de 0x29243f4426f84de 0xfc3534a97832e) (w 0x3642d181430436 0x127c24e806101be 0x1c4c3ac847f08d2 0x10f42fb87750ef2)) (q (w 0x2a5c2bf857b083a 0xbf445d4a998496 0x2a7638a87529537 0x86c52bc2b914ad) (w 0x36420686b7007e 0x1840a2814301aa 0xb8254fca9d08d2 0xfc10d4aa18572))) (q (q (w 0x50a551c05b0286 0x1d6c23480610226 0x2a8c00386b70dae 0x35406c8aa10382) (w 0xdc454f847f093e 0x2a6448483bd0776 0x2a5c2bf857b087a 0x1d74384475b9042)) (q (w 0x107454cc29b0bee 0x1dd42fb4a9f8496 0x298c3ef4aa58e26 0x296c3fb4a63832e) (w 0x20840c88a6306ca 0x298e1258aa494b7 0x164c553c60b0d1d 0x8dc1238a170c26)))) (q (q (q (w 0x1c54384877f0536 0xa6c35887069553 0x1d6c1088a5a9557 0x2a7654e846894b7) (w 0x2ab631d83e70991 0x1cea557c24b0bed 0x2ac600e83bf0d6e 0x2ace15c82fd05b9)) (q (w 0x1fda4ecc38913b1 0x50c085863f1512 0x106420e85ab042e 0x18fc5444ab5953a) (w 0xa640a187df0216 0x15442aa8ab500c2 0x740a24ab5887a 0x1d6c5248ab4956f))) (q (q (w 0x1d6e52d857b0afe 0x10324abc1c112ad 0x296e55181130db6 0x2ad619486fd0dfd) (w 0x103255cc60b0d21 0x9242f7829b0e1a 0x15542ad866d14ca 0x187a55dc65111be)) (q (w 0x65455d4abd864e 0x10f454e4abb832e 0x19b42f785550afe 0x17243054abf8ca2) (w 0xfc0208a8f0b3e 0x50c06c81131546 0x299455f8061028a 0x1c5c36b88df0492)))))))) (q (q (q (q (q (q (q (w 0x17bc2aa87470f0a 0x15fc21e86510cda 0x44c00080e6951f 0x1c4c38b86c70dae) (w 0x1840a281430176 0x15fc21e82c3157e 0x194433685ef0aaa 0x92433a4a8f951e)) (q (w 0xeec4844abf8be2 0x1d642344ac18bde 0x2a561a18a949587 0x26b62f784191359) (w 0x39a4d8c9b108d1 0x2aec5474a5d94ba 0xc945554a8f8eb6 0x65446f882b04de))) (q (q (w 0x2afc547857b032e 0x1042e4475b8eb6 0x9c413689ae951f 0x17c06f81449577) (w 0x2b162c985a6957f 0x127c25183bb1459 0xbf44a482e2945b 0x2b2622385c4958f)) (q (w 0x17c55b4acb8882 0x2a3e01f8a8e956f 0xb82566c419077d 0xae456387ed11ea) (w 0xbf41b2893e91eb 0x51406a88f4958f 0x102c204846891eb 0x1c5429080e68813)))) (q (q (q (w 0x2ec14d87090d92 0x23d40a1814504d6 0x70412382170396 0x108c55246c98586) (w 0x2b3e50b85a7046e 0x2b4620f84230b55 0x1ab43b280d90a59 0x1a42569c74b0e2e)) (q (w 0xa6c305823706f6 0x1ca4386878514ca 0x1c5c20687470c26 0x2b445318ac50b4e) (w 0x156c27f85770d92 0x2ac21286c28d93 0x2ec0e58a43007a 0x10945688a5a884b))) (q (q (w 0xa5c0a181450176 0x13fc2ad86c900c2 0x121a212c5770aea 0x2fe24c8501017e) (w 0x14b402280d90d4d 0x101c20584490886 0x2fc30f85930c16 0x2812022c74f0282)) (q (w 0x40400782091472 0x1e541b88a411542 0xbe417d82fd0fda 0xdd419480450216) (w 0x19643a886930d1e 0x2aac38487070646 0x85c10981cb0536 0x18fc14781c1048e))))) (q (q (q (q (w 0x2a62022c26f0572 0x4c417d43238496 0x126615c84498c7e 0x1c2419580c50d55) (w 0x562195c29b1556 0x1aac1df80c50a36 0xdec39286dd0e66 0x4f409d832b046e)) (q (w 0x7cc10d805f00b6 0x186434983750932 0x169c2d5861b0c26 0x6540228ad10646) (w 0x182a022c26f0322 0x2ad421f861f0b26 0x1d3c05f86930d1e 0x51438386590176))) (q (q (w 0x85c14d8aab0286 0xc8e13782c3048e 0x1dfc28d87331599 0x1a3c21f860b1552) (w 0x169c2d58613156e 0x9bc54f8323158a 0x297a191c57d0836 0xdc4550432b8912)) (q (w 0x27cc17e87ed0933 0x50c085863f11ea 0x1b0e030814501aa 0x23243498613159d) (w 0x86c0f982fb06ea 0x50c08586c30382 0x15f4191806108ca 0xae4212826f008a)))) (q (q (q (w 0x1692022c75b0c7e 0x1a02191ca670936 0x108c53144258c56 0x148436680e68d87) (w 0xe641bb888b0476 0x35405d8aa1067e 0x85c0e58143028a 0xa440cb82c30382)) (q (w 0x1b262ad84ff052a 0x1c541bb877f1571 0x169c56286131116 0x1b0c36486dd95a2) (w 0xa443ad84ff0ab6 0x1dea364c045052a 0x39a384caaf0e0a 0x184c347470d8a36))) (q (q (w 0x1c34445843f0646 0x8ec38286cd0e76 0xcfc1cc83770e12 0x51406a80bb1542) (w 0x70410b81cb0286 0x106c14a82910586 0x232211dc1970afa 0xc8e38486c306ee)) (q (w 0x169c56286131269 0x1c242d343238646 0x1a5434783770c26 0x8ec20d8323087e) (w 0x65c3ad86c90afa 0x11602282950522 0x8ee1bb86590d25 0xb8a191ca610fbd)))))) (q (q (q (q (q (w 0x1692364c2fd06c6 0xf9c2e6470d8846 0x23d62c98a8e8e67 0x121c05f80c30281) (w 0xc94337859f0c3e 0x20ac3838aab0652 0x148c0ca85770536 0x91c3288a650a3a)) (q (w 0x15d42328aa6817f 0x1c2c043829b0156 0x1b1c366874f0d8a 0x2974073803d11ea) (w 0x2fc0a181450176 0x148c12382170396 0xf63288a650a4a 0xdd419183631489))) (q (q (w 0xa3c0c885771056 0x44a043c5230a32 0x164c0fe86f70d6a 0x2ec52e8ab70b52) (w 0x299410d8143028a 0x1a3a055caa30ca2 0x2fe2ad857d087e 0xc8e2f882490cdd)) (q (w 0x1c1c14d80610155 0xf404380bf0e26 0x147429285230586 0xf6328832314ca) (w 0x2ec07387130d8d 0x85c0e58143028a 0x2ae1bb8398810f 0x21c36e888b0cd6)))) (q (q (q (w 0xb0c01e8197017e 0x299428e85250a46 0x187a01ec6510646 0x2a12043c6650b3e) (w 0xc400740e78572 0x121e2c9861e8537 0xc8e2f888fd0645 0xf63ad803d0089)) (q (w 0x2052022c20b05f5 0x2fc445403d807a 0xe741cd83250aeb 0xe741a5839b06f2) (w 0xe74292851d0cd2 0xe741928a3e8cd3 0x1be439d46c58736 0x2a8c5628a9103fa))) (q (q (w 0x714128821915a2 0x87a362c39d0d8a 0x21b236ec1cb00be 0xe6a383c48909ae) (w 0x19a4362870b86f2 0x2fc38a46698586 0x184c55181fd0de2 0x94410c8ac50b4e)) (q (w 0x148c1928a3f038a 0xde4161851b0a42 0xf4334839d0736 0x1b160e0821e8cd3) (w 0x87a3a7c5511055 0x273a3adc14514b2 0x1b1436448fd86c6 0x1fa2362c14501aa))))) (q (q (q (q (w 0x19a6334803d11fa 0x2a8247eca610fed 0x65c3f449359452 0x28a61ba8692939f) (w 0x1bea334ca970cd1 0x1ab43aa4a3986f2 0x184516846901b2 0xcfc46f475580b6)) (q (w 0x2b043aa8a2d8eb6 0x2422522c43d157e 0x1fb2484c419083a 0x1d6c19f839d06e2) (w 0x29144848abf0eaa 0xf42bf857b087a 0x296647e8a458cd2 0x242421e8abf0ea9))) (q (q (w 0x1b223aac57f0af6 0x1b12364c1c101aa 0xd8c55946c58eaa 0x19a401e86c48eab) (w 0x23f652c88fd0d8b 0x23f252cc55b0d25 0xd2c51c48fd952e 0x28e61ce839b152a)) (q (w 0x67c082833f146d 0x28e43ef879511be 0x11a43a98463007a 0x15fc2bd843d135a) (w 0xf451680610cd2 0x10644d847538cd2 0x9cc53749ad959a 0x16ae19282190b56)))) (q (q (q (w 0x16ac0e28379147d 0x1d6c03089ad064a 0xb0c1ce839b067e 0x15fc2bd843d0dba) (w 0x1b7609484ca8b57 0x135c20a884b07c2 0x1fb424485470a6a 0x15ec2a885ab0fbe)) (q (w 0x1d4c33488fd007a 0x16ae32c8690807b 0x291401eca490079 0x19a4362803c8cd3) (w 0x20ba01eca49139e 0x17d2334c419083a 0x182a362c7470ef2 0xf440a47538f0e))) (q (q (w 0x1d6e1a588f0807b 0x2aa417c65d13bd 0xa5438140ab8686 0x41424c484b8522) (w 0x26b62a5880691fb 0x26c61b181051565 0x22da01ec03d1005 0x8ec44548b78c7e)) (q (w 0x28b623f849c939f 0x2ab251bc65d0d05 0x1a3a51cc4d70912 0x2240594a458c0a) (w 0x24fc4a881ee94b7 0x15543a34a5d8606 0x15543a54a5f8ab6 0x11fc5274a618ab6))))))) (q (q (q (q (q (q (w 0x122426c84ae88ff 0x299e0f9821c949f 0xd844ce82891291 0x15ea1b0c1ab142a) (w 0x119c2bf499d8a46 0x134c31685d088cf 0xd861b087a094df 0x1322542c3e10829)) (q (w 0xfea548c3e10ade 0xfea54bc403004e 0x289c16e4a9987aa 0x14362868660944f) (w 0xb724eac38913a9 0xb8254fc10506b6 0x11443084aa1857a 0x2a9e565857c9547))) (q (q (w 0x1de2554c04307b9 0x2ab62fa83c10e72 0x171255bc0570459 0x2a9e553843f0876) (w 0x74a55cc1ff05e5 0x37c2514acb849e 0xd243374acf877a 0x2b5e067849495ab)) (q (w 0x2b6635887750be9 0xb7256dc3c903dd 0x1b5c0884add86ca 0x11ac2c64adf800e) (w 0x1922570c56b0b1b 0x5b40574ae38d2e 0xfbe22a83ee82db 0x3ac572c06f001d)))) (q (q (q (w 0x26a2573c14d02a2 0x3ec0a94ae987ce 0x1a6c4f34aeb80f6 0x2bb629e84b493cf) (w 0xe0c4fe8a0b0761 0x16b449e4aef823a 0x27ae31e89ea8b5b 0x2792578c1250299)) (q (w 0x82417849e58092 0xa142e5820e95e7 0x3d40bc45cb80a6 0x49446584ce95eb) (w 0x2be615e800e95ef 0x2bee0a6804702a5 0xf0256dc3cb15b5 0x7ba57ec6a70e62))) (q (q (w 0x12ca57fc2df12a6 0x3d40074b018916 0x23ac2e74b0381d2 0x165c2d848eb8b9a) (w 0x9e40564b058bae 0xa244f84b07813a 0x2c26096800e93e3 0x12242674b0b824e)) (q (w 0x2b6e56d84b4961b 0x8344d24b0f89de 0x18e4503895a9623 0x13c1074a078572) (w 0x2c4e0f982f0809f 0xd5e1ab82a71241 0x191a58ac0e1093d 0x112a58bc6350bae))))) (q (q (q (q (w 0x12242564445888a 0x2c66271864a8897 0xd5c50a4b1b8bc6 0x26fe27189be86af) (w 0x28560d582a70759 0x2c7627483c90959 0xb7c56dc4e915b5 0x2c8613c820e963f)) (q (w 0x275a591c53d0d09 0xdb44a249d7837e 0x251608089ee86db 0x2432592c1331619) (w 0x154c2bd490d8202 0x141424f4b278a3a 0x165c319450589fe 0x2cae328861e9653))) (q (q (w 0x2cb6256802f095d 0x632597c36b0d01 0xf2c25a4b318516 0x7841714b338206) (w 0x11ac2c34b35862e 0x1cca59cc567166f 0x52a399c5970c76 0x18ec2674b3b80f6)) (q (w 0x2cfe1e484b0967b 0x1a125a0c26103d9 0x6cc0a94b4386d6 0x21b631d886c968b) (w 0x2d1e0f0831105c5 0x10025a4c5af0965 0x2a5c54c4b4b87ce 0x224e18f88929533)))) (q (q (q (w 0x3d40bc80210295 0x133422a84ce8043 0x18dc26c84cc88ab 0xc5618a82dc969b) (w 0x12c25a7c6350c89 0xe6a216c4af085a 0x175c5a74b518532 0x132402884cc969f)) (q (w 0x2d4e037815080a3 0x18dc24484d900a1 0x2d5622d861080a3 0x224a5abc1a30b11) (w 0x135c43a489389f6 0x3e44554b598912 0x2d76037814a96b7 0x2d7e2b484dd10f9))) (q (q (w 0x161a5b0c53f095d 0xf2425a4b6388e2 0x12ba5b3c0ff16cb 0x99c3014b69891a) (w 0x2db62468b3e96d7 0x161a5b7c5970b69 0x1a6c44b4b718ad6 0x12b4314867c912f)) (q (w 0x161a213c4270856 0x14cc28b4b738346 0x2dd6248886c8a2f 0x2d9a5bbc207045d) (w 0x148c24e4b6789e2 0x112e1e4844a96f3 0x13325bdc48f0999 0x16c25bec48f0ada)))))) (q (q (q (q (q (w 0x2d0631685b51682 0x2d4a5b6c0ed16d9 0x6d40a64b7f8242 0x2e0e0cc839c9703) (w 0xbda5c2c63f05f5 0x3fc16f4b87840a 0x1240258af69713 0x18e44c3404b8c7e)) (q (w 0x263631f898c930f 0x13ec31c85e3131d 0x78407582de9717 0x2e3e0418150971b) (w 0x6d40a44b9189ee 0x2e5637981fc9727 0xb725cbc25f03d9 0x78447f4b9985fe))) (q (q (w 0xae44ba4b9b85fe 0x1f4117497585fa 0x10bc1ea4b9d8bc2 0x18421eac3fb152e) (w 0xaec16d4b9f84fe 0xa744424ba183c2 0x2e8e31e82f2910b 0x130a4c2c6351309)) (q (w 0x13fc2064ba588fa 0x18ec3834ba78846 0x243e31e890e8e0f 0x7ea5d4c03103d9) (w 0x2eae2e285c904ea 0x11825d6c5971139 0x4ec2be446188da 0x90c1af8a36975f)))) (q (q (q (w 0x36c07186b6946f 0x2ece23884149763 0xccc1214bb588d6 0x1e263c482ce976f) (w 0x19c2452c11b1149 0x1fc0a44bb9869a 0xacc00f8ade9777 0x2ef624d82cf05a6)) (q (w 0x1d40ed82a50459 0x49427084ca977f 0x2eb62ed8bac9783 0x108c043824f15b1) (w 0x19d25e1c6710cde 0x2f161a682cd049e 0x20b25e3c43b07bd 0xc3c4c54bc98ab2))) (q (q (w 0x262e08e84fb01aa 0x20d25e5c3811571 0x146446f4bcd8572 0x2f460838a18979f) (w 0xbc25e9c2ff117d 0x26f25eac1ff0712 0x18f44ea49bd8416 0x2f5e2f685a693ab)) (q (w 0x1e12438c8710981 0x2fc30584690eb2 0x15f42bd841b0d1e 0x5125ecc559032e) (w 0x12c0a84bdb80c2 0x2f7631882de8097 0x15062a086010cfd 0x2f7e24484d7167d))))) (q (q (q (q (w 0x26e25f0c6c100c5 0x15643474be384fe 0x17d43374be58ca2 0x2fa6291884497cf) (w 0xd5618883551741 0x13125d0c1950af5 0xf242594beb826e 0x2fbe1eb899097db)) (q (w 0xbca5f8c42b0809 0xc343254bf3857e 0x13d43224bf58c72 0x231619f88c497ef) (w 0x2fe621a82670c01 0x52219dc4f70675 0x20c0a44bfb823a 0xf0439b871c97fb))) (q (q (w 0x15642bc471d86a2 0xc342f486468e6f 0x18e44494bff8c72 0x300631484b29127) (w 0x263a4ccc0d51331 0x13c45ad498f8c72 0x113c2c74c038c52 0x301e32b861e980b)) (q (w 0x15ea296c41b0a59 0x302e2ac8c09832e 0x26604c83890319 0x2fc21d861511d1) (w 0x26f631e89bc981b 0x21c2607c2bf13bd 0x42c31784c51396 0x156431e82f105e6)))) (q (q (q (w 0x304629186709397 0xcaa08cc11916e9 0x10d45b54b758a96 0x281e1818a06886b) (w 0x112a5a6c4891699 0x13c45b6444b89ae 0x466272811896d7 0x26fa475c63511d5)) (q (w 0x10a421349bf8c6a 0x2ce626e8b38884f 0x2c92594c6351651 0x17744c24b258c7e) (w 0x2db618b8b8c930b 0x2b023c1c4e90f05 0x18fc57b4ac18a4e 0x275e34d89d695ef))) (q (q (w 0xc8a5c6c19316a1 0x254c58f4323848e 0x2db615e8b6c963f 0x19a2484c41b1211) (w 0x1c400746698a4e 0x133a3e4c7c91827 0x28764d4863f143a 0x103260ac1d9158d)) (q (w 0x241a60bc51b0a42 0x18a45a449078b26 0x152c3408685129a 0x18025a4c10506e2) (w 0x18a413084b3085e 0xdc444f894d0d0a 0x5e24a6c54b020a 0x30663428bf997f2))))))))) (q (q (q (q (q (q (q (q (w 0x86a60dc1d105a1 0x191a60ec1f900b6 0x223a323c639061a 0x11dc2c74c1f8606) (w 0x50c05d8ab09843 0x4342604c23828a 0x4341ec88ee984b 0x1272477c82d097e)) (q (w 0x1adc57e840d0a3e 0x149c49c849c984f 0x19c400e875a9853 0x3923adc49f093a) (w 0x2ff2615c6a70d8e 0x91c0eb4317862e 0x13b40de8152985b 0x169412785f682a7))) (q (q (w 0x30142c44c2f8b52 0x30c62a28682980b 0x30ce1c1830505e1 0x2e6261ac0e10edd) (w 0x98c5db4b998572 0x22240b88173050e 0x157434742638312 0x6b40c342878cae)) (q (w 0x2ede3a283de9113 0x222a53eca7d0b0d 0x20ca61bc55d0abe 0x11bc20a48338562) (w 0x18b42594c3988ea 0x15f420d857a9877 0x30f62f28bf48837 0x1fda61fc6071031)))) (q (q (q (w 0x1d92279c7b709e6 0x7ea620c52d0e2e 0xbda621c6b30dee 0xc3c4c24c45844a) (w 0x8142ed85ce988f 0xbac2e94c498b2e 0x1f0a625c70707ce 0x26fa626c7ff0392)) (q (w 0xbda625c5dd1896 0x28dc310862b03fe 0x7fc1214c4f8d06 0x1884315865d05ee) (w 0x314e35386ba98a3 0x1bcc0fd4c5580ca 0x157c34a4c578dfe 0x154c28d857a98b3))) (q (q (w 0x18fc09584cc98b7 0x7241684c5d8922 0x8c21483fc98bf 0x8e1e1842d165a) (w 0x8aa630c07d001d 0x173a631c231004a 0x319631786250bc2 0x319e133826502f1)) (q (w 0x2632634c30113e5 0x1d7c294498d824a 0xc4c5754c6b8e26 0x31be17f893e98db) (w 0x1d2a638c0bb1855 0x182a639c5570aa6 0x7fc48a4c7584e2 0xc3431c82f105ea))))) (q (q (q (q (w 0x3ec18089ee98ef 0x2e1e31e8b8698f3 0x3f463dc4f10969 0x41c2594c7d8796) (w 0x320631e8c4898ff 0x1622641c5591055 0x1d041ef4c858a7e 0x7244924c878e96)) (q (w 0x322e07081409913 0xbd258dc6371635 0x54a027c2f3009e 0x1aba07ec07b01fa) (w 0x1adc5db41538bba 0xbec1eb89628d5f 0x2ede31e85d512c7 0x2ea62d98ba90b61))) (q (q (w 0x130a578c30715e1 0x12245964c8d95be 0x9442d34c8f8a7a 0x6040b94c91849a) (w 0xd041a387049927 0xac41598a30992b 0x251e2918946992f 0x326607b83010299)) (q (w 0x222a64dc56918b9 0x18a64ec3430696 0x65c1cd4c5398a6 0x328637386fe993f) (w 0x328e329851f0cd9 0x2b7a652c62505b5 0x14c5924ca781b6 0x20b2592c4d7041e)))) (q (q (q (w 0x38446c4ca9821a 0x32b61de88ee9957 0xb4a657c51d1375 0x13ec4474cb18382) (w 0x32ce1ba874e911f 0x306a65ac02d03d9 0xac41664c1b81ba 0x156c303868e996f)) (q (w 0xb4406e83be9973 0x29945554cbb92aa 0x32f62e1821a9557 0x32fe0e28295043d) (w 0x164c47a84bd1755 0xb0409389809983 0x3640a04981891a 0xef42d44cc3821a))) (q (q (w 0xf6c50041cb8396 0x157c2064cc583f2 0x332607088d0998f 0x66a4cbc4dd132d) (w 0x21e2665c40d0dc6 0x1bec4b24ccd864a 0x333e23b858692cb 0x9cc10e4cd189d2)) (q (w 0x194c27f866c99a7 0x43408786b699ab 0x19541a2866e99af 0x336e17f82f899b3) (w 0x1c5e38b87650a55 0x107c38b47658abe 0x337e23b858a99bb 0x2782670c3750731)))))) (q (q (q (q (q (w 0x1c0a4f0c63f0262 0x30a2671c37906ee 0x13dc0a64c2988fa 0x339e221840c99cb) (w 0x33a634d85451685 0xc5a255c1030955 0x184c2e34ceb81ee 0x1ac438c835099db)) (q (w 0x119e292846699df 0x33c613982770b8d 0x25fa679c4e5171d 0x6645a84cf58582) (w 0x16c087814096a3 0x33e6021821c99ef 0x130c67dc3df0076 0x1c54206873f19ae))) (q (q (w 0x2e3404b87a099fb 0x83417d805506ea 0x404077800f07d6 0x1f1c3db82b90c7a) (w 0x130c3a28cfa99ff 0x340602d81390d6e 0xdd41cb833f05c1 0x87c0f981c105f6)) (q (w 0x340e15c863d043a 0x12fc682c04118e1 0xcf2683c47d105a 0x10540ad865f070e) (w 0x27c007835b0486 0x197e15c8097013a 0x87a684cc870985 0x11042614d0b803e)))) (q (q (q (w 0x4e46808d0d905a 0x37c2dd847d1a06 0x23432f4d0181b2 0x2dc53d80b50116) (w 0x197e4fc84770372 0x21bc2954d019a02 0x1da467d840b0886 0x20b425f8cd70e8a)) (q (w 0x127c250841f0b76 0x157c67e4d0388fa 0x107c2dd8d030a0a 0x340e23e849f0942) (w 0x340a687c6b319c5 0x340425083bd0cbe 0x20343e388150f6e 0x1c0a32fccff08fa))) (q (q (w 0x1acc1398325049a 0xe6c1ce821d043e 0x33fe09b8139021e 0x4f40eb824d0739) (w 0x130a680c21d0432 0x340e66b86b707b6 0x10341e084ff1459 0xdc5d24a2d8e76)) (q (w 0x2e960fc83db043a 0x23ec39c8ce318b1 0xc9c1cb4d118782 0x1692689c7110652) (w 0x1d2c1dd849d174e 0x20b426184410a0e 0x36406f847d19fe 0x1acc3568d130c3e))))) (q (q (q (q (w 0x36406f847d1a06 0x2b1268ac593174a 0xd4c0e9861f0cce 0x3244375871f1a26) (w 0xe6c1ce86b3064a 0x199e2c9813711ea 0x1272197c32f0a11 0x8ea386c3bb0e1a)) (q (w 0x181c381840d0aba 0x2abc5628213135e 0xa5468186b30ef6 0x3432109ccc50522) (w 0xca43a58399026e 0x2a541a1861f0a3e 0x1acc35687030caa 0x2abe06c80df08fa))) (q (q (w 0x14ac686c5030c3d 0x340c35987691a26 0x141422087169a2f 0x345c086882d0986) (w 0xef424f841f0586 0x33142c9847d0942 0x23bc1ec8ac89a2f 0x2b2623e8d03081a)) (q (w 0x85444585f11589 0x7144dd4d1983ee 0x346468dc9af0432 0x164c328861f056a) (w 0x330c41684c30882 0x11f428f8ac9021a 0x345c68cccc50b26 0x12841de849f083e)))) (q (q (q (w 0x110c4374d1788fa 0x347e2af84bf1a3b 0x192690c51f19fa 0x298c5624d238326) (w 0x130c10b85050882 0x84c0868cc3105a 0x12841de849f083e 0xad430f4a6388fa)) (q (w 0x11045628a170cca 0x330c41684c3042e 0x298c28f8ac9021a 0x127c20f8593198a) (w 0xa4423e84a1077a 0x345e68b881894c7 0x345e68b8a631031 0x335c28287690a55))) (q (q (w 0x128420f84c3097e 0x14aa692c47d093e 0x1da467d8d278816 0x110467e4d298e8a) (w 0x34a466b882d0a0a 0x127c250841f1a4a 0x110468e4d2988fa 0x107c6908d289a57)) (q (w 0x11f425083bd093e 0x102c1ef4d218b76 0x168c3374d298a56 0x1c0c0fe86550436) (w 0xe4c35586b30de2 0x330c0a08145021e 0x34b61488295077a 0x1d143b48d291a49))))))) (q (q (q (q (q (q (w 0x107c0a0810f19ae 0x34b423e849f0942 0x3484147865f00ae 0x166c09a8d170b76) (w 0x197e23e84a1077a 0x3244309859317b1 0xe741928353046a 0x12fa5ecc197193e)) (q (w 0x298c639857d178e 0x127c291841f17b2 0x1d14356814500c2 0x434359871f19ae) (w 0xef40cb813f021e 0x1c4a5ecc47d0942 0x346467e4d178882 0x107c68b875f0a56))) (q (q (w 0x11f425083bd093e 0x33f65ec84410a0a 0x16c67e8a63190d 0x130c0a085050882) (w 0x2f6432f810b105a 0x128424f841f0586 0x84a32fc7c708fa 0x345414a8291155e)) (q (w 0x11f42c98cc50e1a 0x197c06c80df0586 0x130c02d8cf88427 0xe52531ccd70d6e) (w 0x7f411c827306a6 0x4dc09c8cbf043a 0x130c2208cfa8473 0x1d1467f847d105a)))) (q (q (q (w 0x36406f847d14c6 0xe5663a85aa86a7 0x1bfa5eccce30abe 0x1a421cac781072a) (w 0x103463a870d0c26 0x1c3438a4cf98f0e 0x182c198877f0c36 0x1c140ab85ab0cb2)) (q (w 0x19ba0abccf90dc2 0x86c309859f0686 0x1bc40fe8aaf0dfe 0x4e408786ad0d56) (w 0xa4414a80d901be 0x1bfc28f8a948663 0x194c338459f8e96 0x8ec42546e18a3e))) (q (q (w 0x2abe08786b319fe 0x33e606c80df105a 0x1bc411c8bd91095 0x1aac35987870e36) (w 0x43c66b8cbf0d5a 0xdc452b42398272 0x16c02188210436 0x8e426184410d5e)) (q (w 0x36406f80d508fa 0xb0c32f821319f2 0x37c1988cfe8473 0x55a198cac101b2) (w 0x50c1c883930dc2 0xa442cf86ad00b6 0x130c2208353052a 0x11f411c8ac10662))))) (q (q (q (q (w 0x84c67c80d901be 0x146c3a541578cbe 0x12fc20d857b0876 0x15fa109c47d0afa) (w 0x31cc60b82399212 0x335c35682130aae 0x24d2109c197021e 0x68c198c3710a8a)) (q (w 0x167e2f8866e86a7 0x12720abc1570f8d 0x1104357465f8776 0x299a38dc0d901be) (w 0x2a1c1c182f1051e 0x1e1e3f682fd06c6 0x187c38883291199 0x434161849f0a06))) (q (q (w 0x295e23e8593105a 0x140c2d489570c3d 0x1c424abc0d50936 0x301c197c617065e) (w 0x11f4161837112ae 0x1fb40d0878692af 0x194c197861e8f0f 0x4e44ab87870a3e)) (q (w 0x1c343598ac914ae 0xb0c23e85930396 0x43c086810b02ae 0x9bc669432f905a) (w 0x15f432c837b0276 0x198c295868f0d2a 0x295e194871092af 0x299e31e838301cd)))) (q (q (q (w 0x127c20f815712ad 0x1aac3928cd70ed2 0x1abc221843b0816 0x43408784a1077a) (w 0x11f425f832f105a 0x207453387ec92af 0x110c4ab886f14cf 0x55c25083bd0d5e)) (q (w 0x434085847d097e 0x255e197882d021e 0x86c10f826d03f9 0x70406a849897b3) (w 0x37c35586f117b2 0xcbc4ab8139021a 0x1aba669c82d021e 0x37c6698a671a3a))) (q (q (w 0x434087832f12ae 0x11f441684bf0216 0x15dc665432f82ae 0x130c09f80610882) (w 0x1414564810d1986 0x33141978157093e 0x11f42c9870d0396 0x3642ae8ac892af)) (q (w 0x33140e5870d12ae 0x255e197847d0b26 0x14ac6928d170ebd 0x127c250841f0a0a) (w 0x335c60b4ac988fa 0x1adc02d81409987 0x141ef4cc599ae 0x335c662873f0986)))))) (q (q (q (q (q (w 0x14142af840d0e2a 0x11f424f84a1083e 0x332e23e84a1077a 0x130c669c0430435) (w 0x2f6267cc10f00b6 0x1aac26186f10272 0x37c23e8cf90e36 0x1c3c546471b81b2)) (q (w 0x1684339861f064e 0x13fc283849d0b46 0x126c2d189188ce7 0xc94043866e99fb) (w 0x1c0c30585ab14ae 0x12740e2865114ca 0x1d1c531877f19fa 0x2b0406f840d0e2a))) (q (q (w 0x36438d81c50ce6 0x157c23e82c31996 0x70406a84990fda 0x255c0ab8ccb0e36) (w 0x1b2438d4157865e 0xcbc4ab81571996 0xd9434d8a3282af 0x55e0ab87c6865f)) (q (w 0x1c5a339c75f0a55 0x1a52364c663050e 0x1b2460b868f14fe 0x7c10d81f70b86) (w 0x4341ec8afd002e 0x128420f84bf021e 0x1b26416847d093e 0x43c38dc10d15f9)))) (q (q (q (w 0x17423bfc41f0ebf 0x7c10d85d903e6 0x18f42cb877f002e 0x11f425f83d70fce) (w 0x128436489578fca 0x1b26416847d093e 0x29fe341864f0d1d 0x170c364886f0fd9)) (q (w 0x2bf400b801f0436 0x20b4087810d12ae 0x127c250841f097e 0xe4434a46c988fa) (w 0x2afc10d821f0b86 0x255e57e8017003e 0x9b437982950dfd 0x7c10d8bd9043e))) (q (q (w 0x43c11d877f002e 0x33f632a8be69997 0x147c389888b0eea 0x255e20f89569a2b) (w 0x14ac68bc6550cdd 0x17d41ef86fb0816 0xa543a8875d0e86 0xe4c13686f10dee)) (q (w 0x86c5ec821f032e 0x1dfc00b801f157e 0x128420f86c912ae 0x43423e84bf093e) (w 0x2462364c82d021e 0x1d46293849d0842 0x8d40fe4957984e 0x2f6461681d7043a))))) (q (q (q (q (w 0x2abe0868aae846b 0x55c36480df0fd2 0xd9454346c9905a 0x283617e8a0c984f) (w 0x7c68cc21b03e6 0x127c250877f002e 0x348623e882d0216 0xf6454d89570f0d)) (q (w 0x1acc37886eb046a 0x35406f81390d56 0x43c364838b1a42 0x20b425f810b021a) (w 0x1b260ab82c308fa 0x255e2bb86630ec9 0x16ac2dfc5bf0c3d 0x30dc1928d21864e))) (q (q (w 0x1b8c0cd82971a2a 0x1fb42af8651081a 0x255c136857708fa 0x1c4c68a867292af) (w 0xe4c14a855f0ce7 0x9b42bb89571a2b 0x5c00f821f0436 0x33dc20f871b157e)) (q (w 0x127c0ab84a10a0a 0x1c524abc6c908fa 0x255c5ec86f10abe 0x107c38d8017003e) (w 0x1b242828cf7093e 0x255e23e84a102ae 0xc9419385bf10f1 0xa5c328888b0ce6)))) (q (q (q (w 0x1be43718bd90336 0x9b42bb847d081a 0x255a0cdc21f0436 0x1c6c00b801f1a32) (w 0x107c67b81570216 0x16fe23e849f0942 0x504220805f11f5 0x141420f85bf0986)) (q (w 0x55c23e849f0942 0xd0c67e45bf8d92 0x1adc2af8a2c8dc7 0x255e08780df01b2) (w 0x3c12180990129 0xa412f815b02ba 0xdc40bc849902e6 0x2663f187ed0346))) (q (q (w 0xddc32c8d210731 0x33fc616884b0436 0x149c2908099145b 0x154428c8957082e) (w 0x4dc08580d50d92 0x1acc375823508fa 0x4e406c86ab0de2 0x55c08785bf01be)) (q (w 0x15143f649578586 0x28b404cc7e30132 0x42c06a85511232 0x1acc3758235026e) (w 0x43c09c86ab0de2 0x105c21085590586 0x11f44ab849d0ebe 0x36406f86c902ae)))))))) (q (q (q (q (q (q (q (w 0x13fc66349578b7e 0x28b438d849c945b 0x1e1a516c10f08fa 0x11f43a8838b1536) (w 0x55c35b8957145a 0x36406f80d50d92 0x16fc09c810f0216 0x1adc6168cf88273)) (q (w 0x3a3a8c6ed14c6 0x49c096849903d6 0x149c04cc0990fda 0x12663f2840d082e) (w 0x86c32c85c30d21 0x1bac616884b0722 0x93434583968f0f 0x344c2e081d70c3e))) (q (q (w 0x1bac3c3821d043e 0x1e1e22086b30d5e 0x30b41c886e70729 0x33e467d82470522) (w 0x11040a1878707b6 0xe563a887450986 0x16ac1cc85bd1579 0xa544258ce30cb2)) (q (w 0x1a2c2e0861e8b57 0x16ac1cd8d011a26 0x4f435986af0dd6 0x126409ec39500b6) (w 0x3643a880d50aa2 0x1104161815701be 0x13fc23e81390986 0x110460b85bf0d92)))) (q (q (q (w 0x4e43a886c90986 0x55c2df80df01b2 0x2621cac47d0586 0x103420b84211232) (w 0x110406a85510aba 0x4e43a886c90986 0xb0c2df80df01b2 0x1f9423e8395093a)) (q (w 0x110409e409982ae 0x11f406f80d90986 0x16fc09c86c90132 0x1b2204cc2c302ae) (w 0x87204cc0990ab2 0x205a09cc21b185a 0x25d404c413d9536 0x107c57e40998b7e))) (q (q (w 0xe5600b8afc82af 0x504220801711f5 0x5c0a244998986 0x20b428284988b57) (w 0x11f424f84a1083e 0x26604c87c68b7f 0x1b2623b86a10b15 0xb4c1588c9106a1)) (q (w 0x23da3a8c7cd0392 0x212c38882870b86 0x164c30f87510476 0x14ac20585030d5e) (w 0xb4a3a8c6b30e3e 0x1e1e61a81c90cd6 0x147c4abcd1d0819 0x107c0878751145b))))) (q (q (q (q (w 0x33143b4849f0942 0x20b4086847d097e 0x127c250882d0efe 0x924677475188fa) (w 0x298e4aa82d30562 0x170c34a4abd8f9a 0x12fc1c88ccb198b 0x128424f882d157a)) (q (w 0x28a255ec26d08fa 0x1f344aa82f10c2e 0x331c1c8882a998f 0x86c10f81f3157a) (w 0xef400b801f157e 0x42c23e84a10ea2 0x2abc3e64751905a 0xc843a880e101be))) (q (q (w 0x190409a8099105a 0x94415883508ea3 0x30d40e4895505a6 0x1acc38f838b0fb2) (w 0x1dfc416810f021a 0x11f424f84a1105a 0x147c20f89568e3f 0x335c24f84a10e3e)) (q (w 0x1c7e23e84bf105a 0xc943bfc27706f5 0x255e46f886f1056 0x3843ec4aaf945a) (w 0xeca38fc71f157b 0x1f741c1869b06d6 0x298c61ac1910fa6 0x2f62531c28f0716)))) (q (q (q (w 0x28b437c886f0b86 0x28b610d847d097e 0x331e43784431115 0x298a665c3d91115) (w 0x86c10f826d145a 0x127c250841f003e 0x1c7c06f805f157e 0x11f4416810f0ea2)) (q (w 0x1c6c24c471f8132 0x1e1c3ec471b99ee 0x1c7c564847d093e 0x141438d47518132) (w 0x11f424f84a1083e 0x1c4238dc71f0ea2 0x30a420647518d66 0x1e1e2ae855f0ca2))) (q (q (w 0x1c6e38d80991579 0x1f32516c46b0829 0x157c0cd4a639a2a 0x4531838b186a) (w 0x107c38f8abf0a0a 0x9b414783bd093e 0x128400f821b043e 0x17c04c847d01be)) (q (w 0x17145ec419b8e36 0x222c37d84470de2 0x298e10d821f04da 0xb4c1588249186d) (w 0x87c136819b12aa 0x128420f801f0436 0x1c6c06f805f093e 0x2f620cdc47d0e3e)))))) (q (q (q (q (q (w 0x1bc4477843b175e 0x72466b86ab182e 0x20b4087810d077a 0x148428d84a1097e) (w 0x1c6e23e80e1093e 0xac4124826d19dd 0x2554169821b043e 0x5140cb875f003e)) (q (w 0x1484291871b072a 0x1f64070849f0942 0x11f4416810d021e 0x26604c819b0ab2) (w 0x66e1a381cf05a5 0x1a4c34a850319cd 0x1c7e359871b99c6 0x3841de819b19ae))) (q (q (w 0x1d7e087810d083e 0xbea5d7c0990f8d 0xecc31088a3125a 0x331a496c69b0d02) (w 0x30d6437882b04ee 0x348a663c51f069a 0x130c0a0813f0076 0x2b22673c6c119ae)) (q (w 0xf7c15985931656 0x130c0a0803b0d6e 0x10343a58cd70e82 0x141424f841f0abe) (w 0x11f407084a1077a 0x110c13b89669593 0x1ed41068bb692cf 0x4042c88593001e)))) (q (q (q (w 0x2e406083310c3e 0x181456f82b90346 0x1eec349828706ea 0x12fc02087a90f62) (w 0x2a8400743318b36 0x52c0bc806f1426 0x6d407b83710042 0x863f187ed10ee)) (q (w 0xf7c3a187850c15 0x2b7c060861f0b26 0x104349828706f2 0x1f322c8c40b097e) (w 0x147c19885910042 0x42c5d7847d0a06 0xef42cd8519105a 0xcc61a5859e8043))) (q (q (w 0x13dc4e88b7f001d 0x8622c8c3010352 0x1c6c42581fd038a 0x27da2cfc23b0dee) (w 0x2e42c8880b0602 0xf6462c837515be 0x42c5d787170886 0x11f425f8041083e)) (q (w 0xf7a2c8c3bd105a 0x1adc3a080c1090e 0x1944221840d0e96 0x1f62243c04110de) (w 0x843db84870b22 0x12fc24f841f175e 0x11f425083bd105a 0x1646075800e8043))))) (q (q (q (q (w 0x6d464c471b841a 0xbf4197487790ee 0x166c3d487b10f76 0x13dc6368ae6865f) (w 0x1c6a550c313037a 0x2acc31e82f7144e 0x1c6e40583130572 0x20b40858aa11019)) (q (w 0xcbe5d7832f0fb2 0xc4c07b83631455 0xcbc28f84869457 0x146425f882d0042) (w 0x12841de849f083e 0x16f430f402188fa 0x102c281828707be 0x1d8c243c52b065f))) (q (q (w 0x30439887350e7a 0x10420f8afd0782 0x14ae416847d097e 0x5c00f8cbd190d) (w 0x147c437844311f6 0x3dc18088ba8ec7 0x18f466287e69543 0xae417882f706ea)) (q (w 0x42c3e681f30602 0x332a595c47d097e 0x1bfc37e81fd065e 0x212c3a186fb0de2) (w 0x9b4595823b052a 0x5c00f821f0436 0x10420f852b0006 0x1d8c416847d097e)))) (q (q (q (w 0x11f425f8041083e 0xd0c339452b905a 0x1bea339c51f1116 0x1bc4371c75d0dc6) (w 0xa5433983d917b2 0x7c10f821b04da 0x12823aec41f002e 0x1edc23e849f0a56)) (q (w 0x4e2295cbaf0042 0x1cec30f86ed0b82 0x23ec1e080c10a06 0x1d8e020841f15fa) (w 0x2bf61db89fd1291 0x6f457e869b1041 0xa3c3ec880d0626 0x1d8c57ec01f043e))) (q (q (w 0x12fc1ec882d0216 0x16f4143476388fa 0x23ec06085030c3e 0xf643b18017072a) (w 0x11f425f8041083e 0x1bb411a4763905a 0xf04398873b0dde 0x107c0858afd046b)) (q (w 0xd9438d46ef8082 0x1c6e1c58a67112e 0x1f4c27b830710a9 0x165430f864f0e36) (w 0xe541e080c10e62 0x1d8c3778057002e 0x10420f85190216 0x1656416847d097e))))))) (q (q (q (q (q (q (w 0x1bbe1b2869b076d 0x1d0400f8cbd07bd 0x21bc221874b11f6 0x20b423e84bf0082) (w 0x1c6e2ca851f083e 0x1c6c00b8d1d11f5 0x1edc29585950a3e 0x127c250841f175e)) (q (w 0x86010847d097e 0x227a295c6b70e3d 0x1eec2b985190d4a 0x170c68d45958a46) (w 0x110c3a38c871096 0x8ec2ca864f0d1e 0x1ea43d5851b0c82 0x11f425f8041175e))) (q (q (w 0x2a843f6471b905a 0x15f41c88c588e3f 0xa44445843b0886 0x7dc44547638476) (w 0x2e5437f489787b2 0x110c62c8379113f 0x1d8c10e8897190e 0x10438f823b197e)) (q (w 0x146c416847d097e 0xa543b14afd8a46 0x32445c180628ec7 0x346c60b88970d82) (w 0x2e0e28d859307b2 0x18c36086bf0b3d 0x15f462c819906f2 0x2e0c643843b0886)))) (q (q (q (w 0x10438f823b0ec6 0x146c416847d097e 0x107c3ec8afd0a46 0x107c5d7871b077a) (w 0x1b6c00181108b3f 0x110c36dcc1711f6 0x107c2ca864f0d1e 0x190438dc51b0082)) (q (w 0x20b423e84bf0f52 0x146c20f86da95fb 0x8d45f0873a8db7 0x5c68542358782) (w 0x10ec2be8199046a 0x1043b186db104a 0x11f425f841f0a36 0x1c7c3e646db905a))) (q (q (w 0x167c57e85230db6 0x71450b459f975e 0x170c30489bb1a36 0x7dc1bd46db8b26) (w 0x196436d89af0d2a 0x1adc2c980c10c3e 0x11f460b8c870e5a 0x28aa36dc51b0082)) (q (w 0x1b6c21d857d0322 0xe2c28c847d097e 0x96c53f471f8b36 0x31641ba83ad0ece) (w 0xc1c41284430fae 0x11f425f810b0db6 0xdac0d9838b0a32 0x1edc38f85230fba))))) (q (q (q (q (w 0x28aa36dc82d175e 0xef436d471f8366 0x1d9a36dc59f083e 0x20943da87638706) (w 0xbc23ebc10b11f6 0x5c10d81f306fe 0x2b1c1b681c10fae 0x1ea43d987bb05fa)) (q (w 0x9ac15647d78216 0x29fc1d6837b04b6 0x2a40c88375065a 0x299c2be8c590d1e) (w 0x10ec2218723046a 0xf0447d8731104a 0x12fc1c580410216 0x8d60d983ac8153))) (q (q (w 0x1a5422185c3190d 0x86c147823506ea 0x2a400b801f043e 0x1043eb83630626) (w 0x167c36d87d9097e 0x146423e882d175e 0x84291851b083e 0x8623e849f0942)) (q (w 0xbd2054c20d0ba1 0x8d6310864f1452 0x86a196c37f05e9 0x20b4009801b1656) (w 0x11f425f804118e2 0x2ebc01087ab105a 0x4c00d821e8b3f 0x1f5e18087ba8db7)))) (q (q (q (w 0x1b6c42586b50221 0x8ec63880410176 0x1040108baf0b3e 0x167e416847d097e) (w 0x167c16189750041 0xa4c37f4a2b8586 0x12fc00e8d0494ff 0x2bf623e882d093a)) (q (w 0x2cae0e1834705a5 0xb4c10f838d1199 0x2e0e00b801f05a2 0x14aa5cac0e3194d) (w 0x1284595841f1706 0x70c12482d28a57 0x12fc0208ade9707 0x1c5a5f0c82d08fa))) (q (q (w 0x1a4c34a86570886 0x338c39c83c098b3 0x70c3f48c6d98b2 0x2f8415982d10392) (w 0x128420f8663097e 0x1fa264cc47d093e 0x127c64c80030a56 0x20b423e84bf0082)) (q (w 0x1045d7859f172a 0x3266416847d097e 0x24b2212c4251259 0x1a04315864f1452) (w 0x15141b581bb0d36 0xec2496c82d0216 0x24b464c4ca78706 0xb441598be0925b)))))) (q (q (q (q (q (w 0x11f425081c9077a 0x24b6496880c9933 0x35465ec30719c9 0x1ea43e9859f037a) (w 0x42c5158baf0042 0x31b43f6459f905a 0x127c250841f097e 0xd1461a4a2b88fa)) (q (w 0xb3c5158c358a3e 0x7240e18be10566 0x128420f84bf038e 0x1fb2515c47d093e) (w 0xacc158852b198e 0x10451582d105a6 0x128420f882d097e 0x542515c47d093e))) (q (q (w 0x7cc10e805709ee 0xe0c1d682f1051e 0xe2c3dd884f060e 0xacc167833f186a) (w 0x107c25f882d0216 0x28ac23e849f0942 0x170c437835098db 0x1ac4379871917b2)) (q (w 0xac41368b830dfe 0xb44169821b043e 0x12fc02081c7002e 0xd4623e84a1105a) (w 0x70c6368c351021 0x2f8415982d1059e 0x107c515838b06a2 0x11f425f849f0942)))) (q (q (q (w 0x11f425f8041172a 0x25c02a4719905a 0x24b438c859e9457 0x2a6c3d4459f975e) (w 0x295c22187468e33 0x24b630b88cd0d1e 0x1c5437a882517b1 0x2f6237ac6d30dae)) (q (w 0x86c37f88970de6 0x148437a811094af 0x7400d849d08fe 0x12fc0208d070026) (w 0x8441680bb08fa 0x23ea010c59f175e 0xc94349447f904a 0x146c64346598cb2))) (q (q (w 0x344438e46f58a42 0x11fc32c86f50886 0x70c5f082b3059e 0x20b425f8041038e) (w 0x3264290851b0942 0x11fe23e849f0a46 0xacc295835117c1 0x10424f847f05a2)) (q (w 0x2e54416847d097e 0x20b423e84bf0082 0x862cf8baf0042 0x5321a8c43b0af9) (w 0x147c3a5447f860e 0xa5c53f452b8a4e 0x9b4629821a8b3f 0x1bd635686ff0b3e))))) (q (q (q (q (w 0x349a38ec345196d 0x1bd410c4407880e 0x55c25046f59462 0xc4c1714157893e) (w 0x155c3b08406904b 0x2b442fb8aa50ef2 0x127c3b785051656 0x334a203c1c908fa)) (q (w 0xdc10d4a7f8076 0x29fe53f84c3007e 0x127c552ccdd0941 0x2f8607188fa9707) (w 0x105c20a84f7166d 0x20340da8be1166f 0x127459b871697c3 0x6d4131815f17c2))) (q (q (w 0x1edc406811d0a8a 0x157c5c180d50aa2 0x2ebc01085590aba 0x197a59bc82108fa) (w 0x36c35b840d15a2 0x7242038a7f01c6 0x11f42ae855f166e 0xc1c57744078042)) (q (w 0x1fa432fc1a70d36 0x156441087b7101a 0x101e0108baf080e 0x16dc568c029172d) (w 0x2e9c15986b695df 0x12843b782d1077a 0x323259bc1c9093e 0xef41598b978882)))) (w 0x11f425082d1166e 0xb378392 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,220453289377796),(16,6198650996004206845993),(17,7969952822025636069509),(30,8412530502476195242009),(34,9076838520244573429910),(37,65289927187891973176606855),(39,74357424264358696855126184),(40,1121518367436087431),(57,936832844864536709),(66,4706053881015607109936734733910148),(67,37782953708079925550268453),(76,6198650992155781570585),(83,113260906021007),(84,9076843046387410583687),(85,68723839295520),(95,67076719501344),(115,1107991623957389462),(126,8301994206005149507717),(140,127008022667411),(148,14429642884),(156,88255274414892394825711620),(158,8412584591855373484132),(169,1153058409308422337),(171,30226281806164425760096260),(176,122058341245070),(177,8191210156570895892622),(178,999920626063032462),(182,66800826099900788803485832),(199,486444289120182308),(205,454899300049461268),(229,454917444138770437),(242,101167217877125),(265,2048763556633712892450439201701892),(272,58337681405923517195878537),(274,1071984270166614182),(281,76171071437359852419358856),(282,1130504673486356574),(284,3726679202636424126496),(285,6308765755),(305,67103500276664964442407060),(308,8707709976289488437393),(311,6308634671),(323,7382720599),(333,108312969494662),(339,106115355779217),(347,1842004136921817106),(376,104465954029718),(380,1107989974287294614),(394,9187347846801680384148),(395,6678482550991082406036),(401,68726255132717),(405,120960709206164),(406,9076667380160198443158),(407,807165016497073259030002417670),(408,563017030409134125),(412,1108009767241474203),(413,8301863588420205617300),(424,436900846203625504),(425,9335079445719279796372),(426,1031430430090764457),(427,140750441873553),(429,12685058222),(431,16980091054),(432,1153027619828441104),(435,12953559214),(438,125906430894253),(447,12953575596),(458,3689691126247949672454),(490,71637415128356456358346950),(503,1035950524204638342),(515,50779459761328094678786089),(516,184724061036560),(518,224306412503116),(525,53332622811168),(530,5192923324204900820964112870932630),(531,9445872495206566863053),(534,972894631594926228),(536,108313439240333),(538,16913375373),(546,4058707082415199346758),(548,118210252128422),(549,125908847091925),(554,9076770979996205965462),(560,1071978770998018193),(563,563003284902903825),(575,7969862722541807911060),(579,473727223310031079913923618110876990980102),(588,16617276999079299553541270503644381204),(596,8006846303025088307334),(597,1031445275444158597),(613,999917878962077846),(616,123709488226454),(633,136903760969752),(642,52232909922324),(646,138555311235258),(649,67707742001203571661652110),(651,9224385468831423414426),(661,1783494178157273166),(662,12839492372788973043793),(667,14832804046),(672,633901773896604307323358773420),(698,302086689357514680561196957728),(710,9445746397715736682656),(712,815235655193903236),(714,5071216477207520902060521946783768),(719,1783457341564592145),(725,310765968152494085),(726,633901773896644844117984641221),(735,3689740674640413638676),(741,131404995559591),(745,1071984270166769830),(803,140754200363177),(812,6308732987),(815,139103321989273),(819,1148625865426468593108226421591424663969480708),(820,68725181653069),(825,20771215912812273885561248038315737132),(851,213856219611140),(852,869298094524989600),(853,216055242866692),(854,218254266122244),(855,3763487110841554223108),(856,213858904293420),(857,222652312633348),(858,3318039),(859,224851335888900),(860,7748447747163028619411),(863,3318025),(864,3350793),(865,4575283473772683313201),(866,4021840617514677665836),(868,623996741502682518803730137233),(869,3252501),(871,3318037),(872,3350805),(874,3252503),(876,1153060608666992819),(877,26391030702085),(878,999917878962077828),(879,3318043),(880,68725584339004),(881,118781573913557492344143916),(883,3252517),(884,3285285),(886,3350821),(887,76472859994754359898800288),(889,3252519),(890,2089231803520375968696202218749956),(892,3350823),(893,216057927548972),(894,1787960941393371154),(895,217707194990636),(896,1769946542883889170),(897,222105241501740),(898,224854020571180),(899,127008023158934),(900,37480722140567033904218156),(901,35737349513248),(902,454917444139106381),(903,1751932144374407186),(904,1819486138784964626),(905,213861052039244),(906,216060075294796),(907,4575224926977527496780),(908,9334921779597931872280),(909,22655416496557745183139212431101593516673801060375),(910,68723436593188),(911,8412706195644597207193),(912,3350845),(913,3187007),(918,3350847),(919,12953395335),(921,1071984270167023831),(922,3252549),(923,53332488675408),(924,3318085),(926,3187015),(928,3252551),(929,3318087),(931,222657145061452),(932,224307217989731),(933,217709342736460),(934,222108194734179),(935,14966300734),(936,2140056527769685770244),(937,1837529677708247086),(938,12953493652),(939,3285329),(940,3318097),(941,20771662115917615945649282286008549382),(942,1393932703807554750670756951150028399476523013),(943,137489696551489132399444381983768160968727),(944,3318109),(945,1040437629144105110),(946,37480242610808754581200972),(947,1040435979876663446),(950,569517707998579925212902785177),(951,486444288650321940),(952,84122774061188),(953,454900949786730537),(955,117111210000518),(958,117112149942406),(959,1432205708694642746),(961,1139534415078260870),(963,1837537373819953237),(964,18135842856281024290144260),(965,18135842856281025699545094),(966,68915560935102388437680265),(996,9150242661430939549736),(1003,1135008823070654488),(1042,7121289988698641997972),(1043,1139548160517644476),(1044,846777897163497605),(1045,8389378110),(1046,51682885672982),(1047,1139515171947372722),(1048,6308913214),(1049,382838957635182617),(1050,106115020243097),(1051,123710025089228),(1052,15101321420),(1053,51682885394454),(1054,117107988676740),(1055,118761551675526),(1056,1130524467246309524),(1057,77380587534779240031101076),(1058,50583374045204),(1059,10268893316),(1060,972894631594459269),(1061,1819489987478298665),(1062,833231906056503320),(1063,1134995625105686592),(1064,8302007711854148894856),(1065,833250047998459944),(1066,7969862735735947444360),(1067,60480052568134),(1068,977380083239649332),(1069,119305065463832),(1070,534845713204365852970920181800),(1071,201766424133708),(1072,1049444273005002792),(1073,977386682524008512),(1074,101715093749800),(1075,101709120864280),(1076,9076843046387410722982),(1077,968378385838784662),(1078,1040450275608510614),(1079,8389509214),(1080,60479448473622),(1081,60479448473670),(1082,1139529467276443853),(1083,68009161718282850805743680),(1084,8389509182),(1085,837769048171552933),(1086,122060287959175),(1087,9334908288592877338778),(1088,1112492474403037332),(1089,828746454143238280),(1090,106115355779241),(1091,990910679573176468),(1092,8302034716959037333646),(1093,3320765255823988736044),(1094,9076626844464413065351),(1095,140754199969945),(1096,103366442524819),(1097,16711491737),(1098,118210855846020),(1099,2089311044680134223620899460161575),(1100,855785095612776583),(1101,1044962122311188646),(1102,1044962122311188649),(1103,3763397025106856566790),(1104,109407715909714),(1105,9445872497403912134830),(1106,972861642084778119),(1107,972894627769270408),(1108,84122639433780),(1109,1139529467276443796),(1110,121510666346702),(1111,101715093651496),(1112,1841985443277717510),(1113,105015844151461),(1114,119307280253014),(1115,118761685926023),(1116,1126035161941188755),(1117,139100570427540),(1118,855785096015585430),(1119,139102516609205),(1120,9297843613625530097688),(1121,6641553030194527731764),(1122,1153060607592603709),(1123,1013428677844189334),(1124,6510305342),(1125,116010826121366),(1126,6308741171),(1127,16980353230),(1128,382843355748802580),(1129,1040432680804884615),(1130,51682885484566),(1131,968375086901149846),(1132,454896551270359060),(1133,9076816019291618558130),(1134,118761551667348),(1135,8389361724),(1136,8389492796),(1137,454896551270432809),(1138,972878685320454277),(1139,1044961022799683748),(1140,53332153090118),(1141,9187550532977523703905),(1142,4095636601008770613294),(1143,17115717215089039464917264092310323204),(1144,2140029502323630850052),(1145,9298203974172413624516),(1146,56631627014151),(1147,454892702644117542),(1148,76170886956420413016080517),(1149,3689754181594427990020),(1150,139102516584612),(1151,101167217803412),(1152,16980336855),(1153,9335097462319832735940),(1154,71334740861516985945653381),(1155,463926291520200745),(1156,55531042119757),(1157,1107986675550830740),(1158,12147925126),(1159,1126026915603955899),(1160,53332153114694),(1161,139100570427539),(1162,12013912236),(1163,139100570427525),(1164,8389492828),(1165,7674638263316085088398),(1166,486444289657053225),(1167,1153027619828400288),(1168,140750441873584),(1169,1153058409375654072),(1170,414377898519330836),(1171,563003285440184340),(1172,9445602263833815408807),(1173,91811972677640),(1174,28413077517189661157908498),(1175,999903583431557270),(1176,184665178586136593),(1177,563017029805154357),(1178,68916889132202542184530068),(1179,83015275585556),(1180,563017029805252677),(1181,9076653869361047896214),(1182,9445872513899271258316),(1183,103366442524836),(1184,69823804956923239918264470),(1185,990895284665188492),(1186,1031425481885761669),(1187,4612122914324849532953),(1188,106115557138606),(1189,1130506872711053460),(1190,1153060608130326709),(1191,382843355278901268),(1192,136901815607429),(1193,828761849185280148),(1194,382835108740366361),(1195,1432213407289540672),(1196,136901815607460),(1197,136901949825174),(1198,9335097462319832473764),(1199,108307600261140),(1200,4612122915425703338009),(1201,74356280566222827522080855),(1202,288265014660677676),(1203,33551012250551835955814458),(1204,13826097307),(1205,139100570427526),(1206,53332488675360),(1207,1153058410315186389),(1208,1121531562716471480),(1209,8560320698775009263749),(1210,12953493525),(1211,238708374114467845),(1212,990895282853150867),(1213,68725651243059),(1214,563000534983155732),(1215,945853788350218387),(1216,1745043),(1217,14295416979),(1218,136904701313177),(1219,136904768659609),(1220,1153058410315186329),(1221,16711360533),(1222,999917878962200729),(1223,136904768684185),(1224,83018967040070),(1225,292766963879641105),(1226,140754200363189),(1227,1013430876867526816),(1228,990910679572062229),(1229,77380587534781988810170516),(1230,563003286044188704),(1231,9445872477612233072813),(1232,7674638264415596716168),(1233,9445854497301537136824),(1234,1121523316177813670),(1235,9076811514592278274246),(1236,118761685827731),(1237,563009333827960868),(1238,995413179688255574),(1239,60480052568102),(1240,14295769269),(1241,1121531562515169464),(1242,633901773084789919550507647136),(1243,1107994922089595015),(1244,16040648878),(1245,4095641104608263618604),(1246,1071984270167023791),(1247,136904701567160),(1248,117108257235078),(1249,9445746396616225038496),(1250,9445872500154570481824),(1251,9445746396066469306528),(1252,9076870067985174544455),(1253,8523251547149223862359),(1254,1107986675349635095),(1255,28413077526199610064093228),(1256,7969822190145161576581),(1257,1121523316177961144),(1258,127005942497455),(1259,1139534413736378513),(1260,1071953480082833553),(1261,1153060609606820028),(1262,1139548159779283132),(1263,1126004373065261234),(1264,123709958054101),(1265,846777897163235461),(1266,9076843046387410083975),(1267,76472859994754359898669204),(1268,1022418282630906004),(1269,1040432680938946695),(1270,8191210148874247389329),(1271,8449437547608159715461),(1272,1108016912322150575),(1273,1107986675551035542),(1274,1040435979876712623),(1275,1040435979876737174),(1276,79169199677481),(1277,999900284091367574),(1278,9445602261634188050582),(1279,8117414159882596286597),(1280,56631627399206),(1281,1121520016770474165),(1282,6494006103054195196039),(1283,136901949825159),(1284,9335065929974743187604),(1285,139101174472878),(1286,106115020144790),(1287,972878685320454292),(1288,77380587570812985120686244),(1289,125355601207437),(1290,7121298999747664085137),(1291,250093509938992619872183500836),(1292,6789217068525546537093),(1293,92919940923524),(1294,65289927250955563173068932),(1295,216195324518277137),(1296,9445602261634255282336),(1297,121502545199136),(1298,990909030103941189),(1299,846777897163571333),(1300,12818792542),(1301,7305658333200229924999),(1302,123709689569484),(1303,130307430383781),(1304,31131979875570177766735876),(1305,633901773084911518939671339176),(1306,91812442480676),(1307,1139540462862188716),(1308,127008492937429),(1309,5132014196879643620484230245679249),(1310,9261373529272213880982),(1311,4575067281746565644332),(1312,14429888659),(1313,387322213545590788),(1314,16040018014),(1315,1107991623554711702),(1316,14429986997),(1317,4501496501875354673202),(1318,81919321194564),(1319,1121517267924459668),(1320,53332421550112),(1321,1153060605445120093),(1322,106115490029732),(1323,122516108987630942701159846844074198892550),(1324,67076719501374),(1325,7674638256168252850309),(1326,9187505472788638302376),(1327,222657614962764),(1328,217709812637772),(1329,133406474241062875926597158528618124607494),(1330,8187682863),(1331,9297974247153862492224),(1332,1026918033095172228),(1333,4575211414528975290444),(1334,105563921317904),(1335,609136625549340423124380074134),(1336,117658549403664),(1337,1139529467276443829),(1338,122609976590540),(1339,14967038156),(1340,67405289081771745413832844),(1341,936845490254913669),(1342,557140121031340012155456602132),(1343,391858250309730311),(1344,8043699247229109936261),(1345,6494033124651959386247),(1346,119861197504711),(1347,869298094323663008),(1348,1108007568553975958),(1349,563003285440167968),(1350,14314961665113761153068),(1351,56631425687559),(1352,1108004270019068111),(1353,972895730905170070),(1354,68725651284027),(1355,1044953874766020741),(1356,70126110225840185393381574),(1357,139101174407316),(1358,405368501919383568),(1359,959367887847833774),(1360,16980025497),(1361,16040730798),(1362,307038147393944827686363447316),(1363,463924644199129120),(1364,1468220762757849127),(1365,4501293816250408206352),(1366,4021840609817492029444),(1367,1010255186271639070863780274240),(1368,3099395315889445421062),(1369,106115490029716),(1370,2324523968508660645906),(1371,8560081976655523119113),(1372,9076653869361316356265),(1373,56631627227183),(1374,98961750958101),(1375,382828510462550021),(1376,68726255427661),(1377,1824002384541089808),(1378,59380540940324),(1379,139101174407332),(1380,30528919148021337955934233),(1381,10773389459995748507652),(1382,1459212464192790532),(1383,454914145603756037),(1384,98967322140813),(1385,2515249074903823188992562502352900),(1386,563017030878896181),(1387,981902380739747991),(1388,4021840609816753848364),(1389,68010194880076613185478804),(1390,9334921797192333541524),(1391,108099036648620036),(1392,1153045214162182304),(1393,9335174032859279851704),(1394,84122438541444),(1395,65288783476248604302295172),(1396,127008090284179),(1397,7969822201690503454853),(1398,9335065929974743072916),(1399,71335072983970160288530573),(1400,7969961819876021706900),(1401,855785096015429767),(1402,8117414157133347389573),(1403,7969961822626411495577),(1404,99517815898244),(1405,7969822190145161560199),(1406,28413151353713248478363669),(1407,68915560935102388437680260),(1408,990912328840544404),(1409,10268876934),(1410,1121526065091354820),(1411,6457112614906776092808),(1412,10134634628),(1413,1237124),(1414,9076770979996407218326),(1415,75263749797764388233715860),(1416,1121523316177813639),(1417,104465953898535),(1418,414377900465627161),(1419,1153058409308528824),(1420,1121531562716487864),(1421,136904567349432),(1422,1031448024491663570),(1423,557139516457641665558668968084),(1424,1035925232349929606),(1425,9445872506202488479932),(1426,8486470664935945076903),(1427,563003285842878496),(1428,9224493560170953719986),(1429,292763115857453076),(1430,990910679573217413),(1431,1153060609606779073),(1432,8818543570815791923350),(1433,120960776315013),(1434,8449455562006065258644),(1435,2048758604873555696894940236906502),(1436,1013430876867518624),(1437,7969714099905612644485),(1438,8523368657784919343254),(1439,1031443076219551892),(1440,70126147096801536703266948),(1441,1153060608667254977),(1442,7969862735735947427976),(1443,8449478083853298245780),(1444,1153060608197435573),(1445,8560329700476840345736),(1446,1121518367436087446),(1447,1153058409308528856),(1448,436884902143926289),(1449,7969822190145161576583),(1450,16040845486),(1451,1153045214564942040),(1452,139102651064525),(1453,1139529467276443801),(1454,7969714099905612644487),(1455,15101255815),(1456,1013428677710069908),(1457,8302034753247350726816),(1458,1031445275444158612),(1459,1031445275242569881),(1460,990910679572709523),(1461,125908376821907),(1462,1031423831812808851),(1463,1044962122512498852),(1464,8302025743848535875744),(1465,1013431976714764496),(1466,139102651064468),(1467,70126220762165797121491079),(1468,563003285440184388),(1469,9076798003793396162710),(1470,1108005919353659542),(1471,972878685320454279),(1472,8302007711854148894868),(1473,37480242588286357860892692),(1474,968378385436033174),(1475,1040432680939102358),(1476,7859141737249454194841),(1477,16711983257),(1478,292768063391211537),(1479,7969822195093433688214),(1480,8301863588420205617302),(1481,8301863579623441465480),(1482,3136185196506557620230),(1483,235234904626420696069659738116),(1484,103366241099924),(1485,125906229469332),(1486,8523224517305122979973),(1487,16040706225),(1488,436900847075663889),(1489,1040435979876712614),(1490,3800421139084214607879),(1492,71335183677961894102401192),(1493,10847149439983603220486),(1494,127008962560169),(1495,756671263690891289),(1496,1842018980395655174),(1497,123709689569486),(1498,15101280465),(1499,589329282504707858800415850583),(1500,563017029805056045),(1501,6789122479188201341073),(1502,230282539526668469289428901894),(1503,8560068465856640852101),(1504,1013431976379072665),(1505,309521885084379590869811314725),(1506,563000534513369133),(1507,1468229559052197894),(1508,53332153114646),(1509,9076667380160198467753),(1510,12953493657),(1511,14832083004),(1512,7859141737249454235781),(1513,139102516584617),(1514,101166815191190),(1515,130298906689572),(1516,10847144905045612494854),(1517,184665178586120209),(1518,950360688592978068),(1519,125908511531156),(1521,16040648881),(1522,68726859505751),(1523,110016861820443817507520556),(1524,563003285574426644),(1525,3468379737510098706453),(1526,1031445275242807444),(1527,109411541114962),(1528,8744801644812892143752),(1529,1107989974488645798),(1530,136904768684201),(1531,1153058410315186401),(1532,8744783632612264771732),(1533,828750302635262088),(1534,6789163015433339715732),(1535,17181909161),(1536,1130524467044843668),(1537,139105066983577),(1538,9445746396616225054880),(1539,53882177339442),(1540,436900847075991577),(1541,436899747228819481),(1542,436896998047211552),(1543,137451705696443),(1544,563017030140862524),(1545,92918531563652),(1546,1139516820744937641),(1547,1837521980522930254),(1548,77380587534779238151618708),(1549,454892702778204165),(1550,463893304023654407),(1551,140754200232117),(1552,9445746396616224669841),(1553,25390246427772384673071110),(1554,423386199231766547),(1555,1139516820744962208),(1556,563017029469773901),(1557,1918569481602930360324),(1558,10773348927599706152964),(1559,13429788187546262011972),(1560,1139548160517742780),(1561,106114214838422),(1563,3505273228957730586668),(1564,123709689569425),(1565,1022438075987951764),(1566,136904567357609),(1567,15435948111),(1568,37480131907821365780660300),(1569,1697280620208058318852),(1570,74357719601440899483353238),(1571,16711999641),(1572,1108016365720871081),(1573,1121527164602867925),(1574,8412679160296561352741),(1575,626468994619173852549026750614),(1576,9335183005970116976790),(1578,1475820599486753849348),(1579,2140029502325107515398),(1580,37480242606305154014175294),(1581,436899197473169440),(1582,122060287959187),(1583,454892702778335252),(1584,92918531563654),(1585,8560118009301034123397),(1586,1071983716921057446),(1587,1067474069577007252),(1588,1107985025880760470),(1589,3542193746401240399948),(1591,103366241099940),(1592,1918569482702643314692),(1593,1783478785128718412),(1594,1648378493358686257),(1595,1121500772364001430),(1596,1031423832416788613),(1597,990909029164458132),(1598,120960574496901),(1599,8117526774614708363397),(1600,130857387729065),(1601,68725987008574),(1602,9445746397715736731808),(1603,3763541157889266212870),(1604,3726656680787848798228),(1605,382835107062530056),(1607,9335065929974877429893),(1608,55531914371117),(1609,8228238753808459759764),(1610,1842007985816510510),(1611,31131795439656287464644612),(1613,123709555400851),(1614,37782252628212986168188974),(1615,436884902143983641),(1616,161082346160172),(1617,68726725238869),(1618,1112492474403037348),(1619,1153027620096901280),(1620,423386199433093139),(1621,3726625141846561857561),(1622,140213118581642789757407029574218696302598),(1623,309518561313305554164793163820),(1624,90713736257556),(1625,14966841469),(1626,810742502202318997),(1628,67077122302031),(1629,97925795604661681705484313),(1630,8301904115868579840148),(1631,454899299512557576),(1632,88859848225870223514075159),(1633,240188478356786131135161884676),(1636,382843355748802585),(1638,68726859210811),(1639,8302034753247350358161),(1640,8302034753247149031569),(1642,68726725271643),(1643,1842020078028251140),(1644,68726724976693),(1645,1107989974085869718),(1646,4575224926977527496773),(1647,9445746397716004733073),(1648,105007723020320),(1649,222105711403052),(1650,8301863583471933505684),(1651,1012661249297576467108089462788),(1652,139104060448961),(1653,815244452025278614),(1654,67627347927078),(1656,56631426015279),(1657,7932928706946014584982),(1658,115458788458643),(1659,391835709247488007),(1661,12027736546106338050089),(1665,123616465476733266517180420),(1668,252566972055261712116812529670),(1670,441403896880578610),(1671,2398360480549229871108),(1675,68726724984891),(1679,68725315878991),(1685,8389255239)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2678442,get4 s2678442 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2678442 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23ea5d3c2b10de9 0x127c2938be18abe 0x30d623e84a10a0a 0xd341368a5714c5) (w 0x86c10f861b0562 0x71c00b82d105a6 0x14142938c350002 0x295e23e849f0942)) (q (w 0x29fc3568b970a55 0x298e06d80e308fa 0x2e5e52b8bb10f0d 0x2e5c53f82cb11bd) (w 0x101c52b847d0936 0x4442614b978042 0x103436b8c358882 0x38c23e8bb1000e))) (q (q (w 0x19445f3400781b6 0x149c27f87470ef2 0x298c0e182cb0abe 0x2ebc52b8b97093a) (w 0x1b5e23e84070042 0x2b1430f85f1174d 0x141c26186af0b26 0x36c0038adf0816)) (q (w 0x2b0453f8b3701c6 0x2ebc23e86d70392 0x1f4a003c4070042 0x101e40887e3158e) (w 0x1d9236bc5590041 0x128420f80210a0a 0x1baa3b2c47d093e 0xfc09c83c10e72)))) (q (q (q (w 0x422084c3006e 0x1d9252bc00111f6 0x23ea3b2c0210ab2 0x189c2d84a63803a) (w 0x2e5e55087b6966f 0x2e9e08e81a919c9 0x32f25d8cb970fb1 0x1ea43e688c3023a)) (q (w 0x1f5c5d34be78fa6 0x1f5e3ee87bb1022 0x1c5d780d51762 0x1d9601085590eca) (w 0x1b5a5d3c5fb03d9 0x2ec56f46d78422 0xfc01b81389763 0x1c4c37484410986))) (q (q (w 0x407286c70d9a 0x1104643403f800a 0x30d2629cbb10986 0x1bc437b87150d6a) (w 0xc009801b17b2 0x30b237bc03f18a6 0x1b3453f8ba50dd2 0x1c23e80e51856)) (q (w 0x1ec2366c2110132 0x21da374c1a7035e 0x1d543d587e3023a 0x844003809917ce) (w 0x86a43bc6d701aa 0xd6c02b83891626 0x23fc16e81490382 0x15643f181a901ee))))) (q (q (q (q (w 0xae41808c79108e 0x1f9404c87ab0042 0x86e10880070f9a 0x7cc589c12d05e1) (w 0x3bc0e08219001e 0x25145598a55051e 0xae41b18383150e 0x1ba417e8bcd0f66)) (q (w 0xeb412c8af494ab 0x1341b38243001e 0x634141815d02b6 0x1361c182f10312) (w 0x29543d48307023a 0x26442285190dd2 0x86c43b8551000e 0x86e10880210ab2))) (q (q (w 0x1cf40fbc1f719f5 0x130c35e86bb0df6 0x86410f8bb100c6 0x7dc10e46bb94fe) (w 0x1405d80630986 0x1ac435f86cf01ca 0x75c37286eb0e7a 0x6641a583930d76)) (q (w 0x1064210857f0cea 0x155c003809914c6 0x148c54a80210aa6 0x2de400e821b0422) (w 0x1b8c36941f788fa 0x2f0c10c43938222 0xddc67182990696 0x4e443c806306f2)))) (q (q (q (w 0x130c30f85c10b7a 0xfc3668c71017a 0x30a437b855f0e8e 0x11f4003855d0ca2) (w 0x2643c386c10dda 0xfe108821b0042 0x1b6c14882950ce5 0x11f4531849d007e)) (q (w 0x842af855d03ee 0x84410d86511852 0xa4414a8392807f 0x5c3ae821f0986) (w 0x295c5f48003003e 0x141424f85270942 0x84003821b007e 0x2f8423e82110132))) (q (q (w 0x149c01085050942 0x84423e803f093e 0x130a01fc2110eca 0x292a031c21d006e) (w 0xd3a0fbc919056e 0x2aec10c421b9922 0x321c445834f912e 0x29fc63884c30882)) (q (w 0x19d432a85a30be2 0x1c01086e10ce2 0xef456082110132 0xe4e01f847d093a) (w 0x29fc30f80bd1855 0x141c66a85a30b3a 0x39405e861e8833 0x1e1c48c86d10b3a)))))) (q (q (q (q (q (w 0x11f424e83bd0ca2 0x84404c80070042 0x21e2282c845007e 0x86413ac27504e6) (w 0x321a283c65114ca 0x2f4261861f0b26 0x154e32880050176 0x6c0e5859317b1)) (q (w 0x4e07280010026 0x1e1c37c86d10aa6 0x8427f847d0abe 0x264003803f0a4e) (w 0x1c0a0e5c5050422 0x17c430f82b5069e 0xd3e2c985a70cca 0x2a322a9c6651495))) (q (q (w 0x168c1a745578d62 0x30410d84c30cde 0x86e2c9861f056a 0xc8c63a8ccd0e05) (w 0x168428381fd0432 0x3042a9861f0cde 0x1410d8c870986 0x7f63a387850ca2)) (q (w 0x187c3378327056d 0x1adc53f85a10b46 0x1e1c37c872103fa 0x12841de855f0ca2) (w 0x141427f85270396 0x844003802108fa 0x7d403141cb807e 0x1c4c358884b0882)))) (q (q (q (w 0x39461586c70d9e 0x1944525891880c7 0xd2c20c8063017a 0x127454a8393077a) (w 0x8404c847d108a 0x84401f8ac1000e 0xd3c04385a480c7 0x1bcc00940878b26)) (q (w 0xd3c64340138d96 0x19ba072c0050e8e 0x130c0608553193a 0x396328850701ca) (w 0xad406089bb1a11 0x1684671861f0d22 0x194423e80e5038a 0xfc560855f0e8e))) (q (q (w 0x14108802109fe 0x130c0438c8681cb 0x39425080bb017a 0x157c3a3847d000a) (w 0x18c27f803f1582 0x21e10881cb0042 0x187c33783430df9 0x1ab453f85a10b46)) (q (w 0x21c00984a1077a 0x13fc2af86510e96 0x1c010847d00c6 0x72c01f8ac10132) (w 0xdac60c40638422 0x1ea41a987b0810f 0x127c06a87d70b36 0x18c36b803f08fa))))) (q (q (q (q (w 0x3961088099000e 0x127c06a8aa10fad 0x1c03186d708fa 0x72e07282110132) (w 0x1ec00780b90025 0x6a427b814b00de 0x3940e587d3023a 0xeec2ae855f0e96)) (q (w 0x11f424f849d01aa 0xfc04c80070042 0x1f5a009c6d70422 0x1c3dd87dd01ee) (w 0x84436b80630132 0xeec526835281cb 0x11f43d8859b0e2e 0x1b5c031803f0132))) (q (q (w 0x842af801309fe 0x39455080e50422 0x1e10880070fb2 0x4e0038baf0f4d) (w 0x3641dd8d030819 0x11f4567849f093a 0xfe0d087e88043 0x130a031c1a114d9)) (q (w 0x22141d6409987ae 0x15020e5c37f01cb 0x221445183550cba 0xd94377829d133e) (w 0xec41be888483eb 0x221451041fd876e 0x7f60fe83591416 0x130a10dc5a303a9)))) (q (q (q (w 0x335c0a186b70076 0xade23e819701b2 0x4a191c6170599 0x1ea21a7c30105fe) (w 0x2dba1aac7bb1266 0xd1c38143598bb6 0x6d419d43938682 0xeee093800e876f)) (q (w 0x10663d880e10fa5 0x16a2191c3230ce1 0x2af43db45058b26 0x1f5407087b28a0f) (w 0x16861a3888a8a83 0x4742e0c19d17f9 0xade06f82b68cab 0x161a332c3170f89))) (q (q (w 0x19d627b8673976a 0x5ec1af829f0159 0x1aee044817102f2 0x226235ec09d0159) (w 0x57412146c18242 0xd7c0bc81730116 0x1b2e397800e8d8f 0x752366c7cb0fda)) (q (w 0x1a9c2d1824f0dca 0xb4c30b801f0cde 0x43c0868cc9059e 0x333a353c00701c2) (w 0x78463746cf89ee 0x22040ec832c8da3 0xe1c12146d385c6 0x164c5d546d78712))))))) (q (q (q (q (q (q (w 0x1b860dd81fc8db7 0x57407246e3860a 0xd3c18287cc81cb 0x335c2d584a08dd3) (w 0x1f9a15bc47d056e 0x21842f083bd11de 0x2e5442245ab88fa 0x20b423e84bf0082)) (q (w 0x11f457e849e8dd7 0x1bde0ce8cea8ddf 0x1ef2375c6eb0ddd 0x76463746ef9542) (w 0x80405080548dfb 0x8060208b948143 0x9743424721897e 0x1f4c5cd88088e7b))) (q (q (w 0x1d760ad82628e97 0x55a3b2c4f710a1 0x2c0c5fe47d5803e 0x19bc2d181568faf) (w 0x128430b82b3003e 0x214623e82cf05a6 0x21861a381cf0599 0xeb411082230801)) (q (w 0x15ec15b8c168443 0x2740574223832e 0x21de15c8b86856f 0x17845c3862f1139) (w 0x22662918afc912f 0xaf444c8add0f95 0x52403d806f001e 0x1564416810b034e)))) (q (q (q (w 0x1c3de8013175e 0x2bec3b8489981aa 0x24ce27b814d15d6 0x35444c87c5037a) (w 0x226600387bd0026 0x20d403d806f15f1 0x42c07b81b30292 0x267e0098559105a)) (q (w 0xb8c0bc81e70129 0x11c407b83630e3e 0x127c28c8a7d0d9e 0x6f427b8aeb08fa) (w 0x42c57346cf8026 0x2bac3678551105a 0x267c3e281bd09ee 0x1c3de80131132))) (q (q (w 0x1c00987bf10a6 0x1eac38c87ba8d9f 0x335c21d840c8e33 0x37c2be8a510836) (w 0x20b43db8559026e 0x1c7e23e88e90ab2 0xef44778a9b14cd 0x11f41b18b47027a)) (q (w 0x226645d87ec827b 0x4f60858719027a 0x313c2c981c117ad 0x1ed43d98ac7182a) (w 0xd8c36888770f76 0x299c65688168e33 0x89c1fe499f88fa 0x1a0c300842b07aa))))) (q (q (q (q (w 0x1c644cf8ac7182a 0xd8c15c86d1046a 0xee4416810b092e 0x3bc6098400844f) (w 0x1eac3f685ab122e 0x4f41dc8007044e 0x190425b857309fa 0x23a402083d7092e)) (q (w 0x107c5f48559105a 0x127c28d85190942 0x1b3c374847d0e3e 0x6841108c32827b) (w 0x1f343ee836b0706 0x13f436786e9027a 0x125c32084b70ae6 0xf5c2ac882d0216))) (q (q (w 0x12841dc8be911d2 0x2e8a09ec47d0e3e 0x335c3c34221840a 0xd6c414800e844f) (w 0xd443b89d5024e 0xae468186b70fce 0x1eac3c380d901be 0xf56367847d12ea)) (q (w 0xd8c0ae8885150d 0x1464367836302e6 0x13f60d0847d093e 0x1b3c07781010d95) (w 0x72a27ec3d509fa 0x4b44f941cb82ba 0x5740ad8243001e 0x2204414817303b2)))) (q (q (q (w 0xad468145ab85c6 0x154c2f88c370fce 0xd6c337826b13aa 0x1f941de85ab067e) (w 0x1464328847d1736 0x76465242b58572 0xe1c1ad82430b57 0x4b417b82f10712)) (q (w 0x3bc080800f0406 0x1eac0d182b9056a 0x127c3c384fd0fc6 0x1b3c23e83d50942) (w 0xad63288c29027a 0xeb415181cb02e5 0xf56063800e8397 0x1b3c37482b50fb1))) (q (q (w 0x13f654d884e856b 0x20420fac69b03e9 0x49c36647199536 0x77c4f382b9065a) (w 0x1c7e171888103b2 0x28340938a190d99 0xd944a481ff0572 0x13f438c86cd8e3e)) (q (w 0x32443f44fd800e 0xd940ef800f110a 0x1cbc1c182b9184e 0x2082203c811080e) (w 0x13f40d0840703ea 0x1b3c09e82b503eb 0x13f61b88b98880f 0x62238fc2031625)))))) (q (q (q (q (q (w 0x1c7c00780c70192 0x31bc51381d90dae 0x13f40d183710572 0x1b3c20387e30fda) (w 0x101e15a8551027a 0x1b863ee869b0dc1 0x1b3c20387d30f9a 0x1b3c37482b5027a)) (q (w 0x1c9c2958956856b 0x2ec3db80df0d5a 0x1a3c221882d0082 0x101e23e84bf0ca2) (w 0x1c6418881a10d99 0x4f420380d5000e 0x1d32203c6cf056a 0xca42a9861f0b7a))) (q (q (w 0x194434786591a2e 0x154e395877e8653 0x11f425f89670d1d 0x1a3c22187470652) (w 0x149c28f84a1097e 0x11f4328882b108a 0xc4409e81f48d9b 0xad420386cd0d9e)) (q (w 0x101e34d86e283eb 0x336c0ff835b1101 0x20b41ba810b05e2 0x1b8e06a88991056) (w 0x7fc064833d0485 0x314438f82f1001e 0x31bc51381d90dae 0x22f238cc4fd0572)))) (q (q (q (w 0xdc438c474d8dae 0x1b343f6882d0216 0x1b3c0fa86e90dc6 0x1c9c55741f5856a) (w 0x335c61486ad097e 0x11f4328882d021e 0x1b8c20387dc8dc7 0x1ea43e680d901be)) (q (w 0x1b8c36686e08dc7 0x7d43e987cd0dd2 0x4f6367813d056a 0x77c19d88470cc9) (w 0xd8c0d3800705c6 0x214c36780f70ab2 0x1d720fac007027a 0xedc3f14115822a))) (q (q (w 0x1b3c0fa80f70ab2 0x7d609e800710a6 0x1f4c00388530675 0x156409e88c30d9e) (w 0x13dc42e42b583ea 0x3a4007806d0236 0x7d43e982b501ea 0x1c42986cf0ab2)) (q (w 0x42c37b41f5827a 0x7d409e86cf105a 0x6a4499413d8fb2 0x15643e2801303eb) (w 0x13dc5bf42b5800e 0x4c07b82b48677 0xede27b8b5c856b 0x3c0d485450229))))) (q (q (q (q (w 0x13dc1db814b00f6 0x1c45782b4822b 0x1bbc3e542b58026 0x1c5d786eb0a46) (w 0x22bc0fa46658026 0xad433287c501ee 0x28620fac0070026 0xef467342b58572)) (q (w 0x1996003847d0936 0x16a406f85f103a5 0x164c33284a10b4a 0x2c2c43b880b0042) (w 0x11f43c386ed056a 0x157c2ae813d000e 0x15640fa874b069e 0x15640fa84fd1022))) (q (q (w 0x1ada0e9c5590f62 0x1262366c0d901be 0x157442284998cca 0x1944614847d0f0e) (w 0x23ec54a81f68ccb 0x199406c80df0936 0x11f43c3855f0aba 0x7de328813d1852)) (q (w 0x167430f80bd0e21 0x126c47d8a951232 0x2f63a38651003a 0x7d4367c2b5001d) (w 0x1b861a7812d024e 0x16a42d2801b1595 0x6e3d987b50b26 0x68c0b989fb06b5)))) (q (q (q (w 0x1b3401a86cf02b6 0x2f424e85190036 0x15742a8800708fa 0x194461481d30abe) (w 0x2e6c09e87870dda 0x1b8e0fa834f10ee 0xd6c36788811119 0xf6c35b89fb0172)) (q (w 0x1ecc3da83bd0346 0x7dc43b8b9b0572 0x15440fa86e30942 0x11f4261878703a6) (w 0x1eea05cc34f0dc2 0x22ec40e41f789fa 0x49c367c87709fb 0x340c370c035001e))) (q (q (w 0xad406c847d0d9a 0x1ba645d88168dc7 0x1c342c986e107bd 0x37c3718745081a) (w 0x11f40fb82b50dd2 0x2e6c1a7855f0aba 0x107c24c840c8dc3 0x157c2ae84a1108a)) (q (w 0x1b840fa449988fa 0x130c05c81f70932 0x2e60fa813d08fa 0x1e1c05e86ed0035) (w 0x157c2ae800708fa 0x6e328813d1852 0x2e6c00d80df044d 0xd3c05c810b10ee)))))))) (q (q (q (q (q (q (q (w 0x57443d401b83ea 0x27ec1ad817305c6 0x6c42285190346 0x2e408581d30aa2) (w 0x1c0200dc1f5069e 0x1a1c30f8399064e 0x215c2c986f10d1a 0x4dc37484fd1982)) (q (w 0xd3c25e800708fa 0x2a9442240bd821a 0x21dc00d81f7017a 0x2e4085834f1736) (w 0x15640fa813d08fa 0x16aa00dc55f0aba 0x27ec36b82f706b6 0x1c7c101812d0346))) (q (q (w 0x1ec448682b9069e 0x11f433284a08173 0x2024364879c817b 0x179c2dc41d3877a) (w 0x1b4419f866f0bda 0x6440c981d303c2 0x2f466b8017028a 0x190433186510172)) (q (w 0x14642ac85510716 0x211420f840d0772 0x354250855f0aba 0x107c2ac871708fa) (w 0x12842af855d108a 0x4f400d847d01aa 0x47418b401b83ea 0x6c05cc1f5033a)))) (q (q (q (w 0x74e1b886d0817b 0x1d9218bc813103a 0x3dc05e43278106 0x14ac3ad401b8036) (w 0x20ac08883790daa 0x12fc020823b0ca2 0x2e205ec82d08fa 0x37c66b40b981ee)) (q (w 0x30a405e851f081a 0x128405d849d0ca2 0x21bc221882d08fa 0x169205ec47d097e) (w 0x199c2c9832f0d86 0x1d44374874507b2 0x21dc06f86cd09fa 0x8ec0038b9b03ee))) (q (q (w 0x127425f80410216 0x11f425080bb01aa 0x2e40fa834f105a 0x2f609e801b017a) (w 0x44605d849b0eb5 0x16f430f80c11259 0x444422851f190e 0x21bc61483790886)) (q (w 0x10411d86511056 0x4f4416847d097e 0x164c60380208183 0x2e6c36786e907b2) (w 0x1040858bb108fa 0x7424d834f01aa 0x1d44416847d097e 0x8ec0fa80bb003a))))) (q (q (q (q (w 0x20b423e84bf0082 0x6c05e80c1027a 0x44643b83168043 0xef43dd81d30f65) (w 0x1dd42f9825283a7 0x16f430f870f156a 0xe3c1c88657050e 0x51462c871706f2)) (q (w 0x6408883d903a6 0x11f400b83bd003e 0x121a00cc41f0476 0x1adc3a887450ed2) (w 0x11f425f80410476 0x12fc00c81f48223 0x44405c810b08fa 0x3040108845083e))) (q (q (w 0x2f409e801b105a 0x4343db4019869e 0x6c05c882d0032 0x55c1098ade8033) (w 0x65c0a240c188fa 0x190400b83bd0e36 0xd3c11a41118716 0x42c1c582b90b2a)) (q (w 0x3020e9c641105a 0x640e9810d0222 0x2e405e8021108a 0x20b423e84bf0082) (w 0x663ec813d0036 0x18f45d689b91891 0x88c0cb83508037 0x220a010c47d097e)))) (q (q (q (w 0x20c08e84a101aa 0xe5a05cc30b08fa 0x1eda05ec69118ea 0x128400c80c181c2) (w 0x19d205cc0b908fa 0x35428c826302be 0x4740d484a1093a 0x11f405c80130f8a)) (q (w 0x2e62ac8551000e 0x44636b892f0485 0x3961b380e50311 0x4745c8413d8706) (w 0xe5a0e9c1a90616 0xd2442841f594ca 0x2c0c01a872f0fc6 0x640ce8bfd01aa))) (q (q (w 0x15640e9811d0616 0x157c2ae8cdc83ef 0x3542e042138ab2 0x4740fb8213108a) (w 0x3920fbc0b90616 0x2b2400c40e593f6 0x3a111c7b70ab2 0x49c11183c10022)) (q (w 0x30a43898731025a 0x88e2ae855f0ca2 0xb4c127801f0435 0x1eaa10dc3490cde) (w 0x206209ec9fb027a 0xabc30d8b871756 0x400f84bd1976 0x4f456483c10b7e)))))) (q (q (q (q (q (w 0x1be42ac85510446 0x157c61487130e62 0x1bb424d821b0aba 0x2e40fb86510f0e) (w 0x4f60d180070032 0x2b242df810b01c9 0x1f8c3d883830342 0x1c24d821b027a)) (q (w 0x19440fb85590aa2 0x2e43c386ed0032 0x39458a87b681cb 0x39623e801903ee) (w 0x9ac5d5801b0fcd 0xd1465d8c370c36 0x1a9c087801f069a 0x16fc3f284bd044e))) (q (q (w 0x1c10d88671592 0x1be437685590032 0x30a438987310f0e 0x2e42ae855f0ca2) (w 0x1eaa09ec0e5060a 0x4f4070849b06aa 0x198c32880e5060a 0x7dc05c80190586)) (q (w 0x39410980b881cb 0x26e41c48b3081cb 0x211209ec89d0b9e 0x7dc00c80e50182) (w 0x219402687be81cb 0x47428c849b0436 0x187c2ce88fa809b 0x246424f82c701c6)))) (q (q (q (w 0x1e1c376804d11be 0x6423e86511852 0x2e42af855d0aa2 0x15643e280130352) (w 0x452026c00701ca 0x1f2c109849f01aa 0x1f140d4811d009a 0x156405c80e50026)) (q (w 0x4e003847d0aa2 0x36c07186ad0a55 0xdea026c4a1093a 0x1b9c39283290436) (w 0x147c29587150e8e 0x9dc3288c290936 0x1044378443009a 0x23c2026c47d097e))) (q (q (w 0x2ee432c80db01c6 0x9dc02688df093e 0x20b425f886f0082 0x1c23e86511056) (w 0x329a026c0130032 0x38410040b986d6 0x20b425084bf01b7 0x396009801908fa)) (q (w 0x20b4085830b064d 0xe3c16941158026 0xe540ab8145003e 0x126c23e875f021a) (w 0x1edc0fbc041083e 0x642b9841f18b2 0x4c416847d097e 0x1fa420388208403))))) (q (q (q (q (w 0x454072804d0402 0x8062be880a822b 0x84e67189bb0d29 0x1d1c10983471779) (w 0x1b043eb4213883e 0x146c62c8375033a 0xf64109421b8616 0x81410042138082)) (q (w 0xdd416782f1071e 0x110c34786950c2e 0x86c1098c870876 0x4d420f849b0476) (w 0x806020810b0616 0x2ff407a80e90d95 0x42c3f4830b0366 0x11f441684bf0402))) (q (q (w 0x39402680130032 0x7dc62c4201822a 0x2ef20fbc41f0f62 0x110c2be8695071e) (w 0x841098c870876 0x107c11d81f70a36 0x20b423e84bf0082 0x2334678837a8043)) (q (w 0x7c4aa861b0562 0x305c39687b711de 0x42c44b881907b2 0xf5c406851b0082) (w 0x84416847d097e 0x107c1008115009a 0xc1400c801301ca 0x6407280210fd2)))) (q (q (q (w 0x4c02681150402 0x4c390882c8043 0x8423e849f162a 0x1c3e340138032) (w 0x3a400740078026 0x660a689d10027 0x242a010c11d1701 0x1b5c55c404d823a)) (q (w 0x18e416e895306b6 0x1b5c17c40e58572 0xd6c17181d91102 0x45615a8b0b13f6) (w 0x7de2f484f50c95 0x7da100c9b90b9d 0x13e40a641f78c72 0x68c08a4213836a))) (q (q (w 0xbe41ad8c92822b 0x1d341ad421b93e6 0x150c10d888112a6 0x2c2c2b58565082a) (w 0xae40d182b5022a 0x86e14489b8822b 0x225c5c38c6505e2 0xf1c1fe4223840a)) (q (w 0x9442ab422788e2 0x65c291896c84a7 0x19543dc8115101e 0x45600388bb1046) (w 0xe2436b835b0df9 0x80c58582f104c7 0x4540778101001e 0x3bc0808b08822b))))))) (q (q (q (q (q (q (w 0xb1e08a80e5056b 0x454163826312b5 0xd8c4148b0a822b 0xb1e15c86d284c7) (w 0xbc465281d906fd 0x3bc007820305ee 0xd8c4148263058e 0x98e15c80070fd6)) (q (w 0x40415a8a1b05ed 0x98c31c80e501de 0x2272072c1150572 0xbc42ef82250436) (w 0x45631c82f70c5e 0x2e3a072c0e50fb1 0x7744ae421b89f6 0xc3417f87da83bb))) (q (q (w 0x1052072c00701ca 0x1a454142638ad6 0xad62fd824280d3 0x2172163c5e116ed) (w 0xd6c17143178236 0x1ab4639432781ee 0x1acc3bc85f68653 0xb1e03882c6865f)) (q (w 0xb7417182bb10f5 0x1a615280688577 0x148447783bd0941 0x65c23e8c5b0ab2) (w 0x14cc2a18414869f 0xd561b587cc86a3 0x7d21cac54516ad 0xe2c35041f586f2)))) (q (q (q (w 0x45610281148877 0x1032243c1f70875 0xc34243449999ae 0xc340fb443b8876) (w 0x78c1e685b883ef 0x7c46844878bce 0x127636b8c76803f 0x1a8a234c19908d1)) (q (w 0x86a21dc43b0716 0x26dc007421b833a 0x4fc087834e897b 0x15ec0cb80e501c2) (w 0xa8c1b383ac869f 0x5ca27ec49d117a 0xff20bec1cb02fa 0x1c40f41cb88b2))) (q (q (w 0x7de40681f708b3 0x68418d838309f9 0x7dc0858bc889fb 0x2ff406a849e8a3f) (w 0x208c29181b308fa 0x7dc108884d0f72 0x147c003843b0fd6 0x208c2918b148a57)) (q (w 0x1c072852b08fa 0x42c10d452b83ee 0x1c42687ab1792 0x39423e8b150422) (w 0x10ec3f685230a56 0x147c27e41f783ee 0x2fca0fbc52b03ee 0xbea10dc8850742))))) (q (q (q (q (w 0x81400d83a18712 0x11640fb8bfe8877 0x65c2ac834e83ef 0x22741fb8230869f) (w 0xa24178451f840a 0x14ae1028c810036 0x1a0c627862703b9 0xb441a381d483bb)) (q (w 0xa7c1214557859e 0x75665081d48b2b 0x4fa21dc63d0875 0xaa4354459d832e) (w 0x169602e89768553 0x16ae46887d505a5 0x17e41e28b370cf9 0xc140d081fc8b73))) (q (q (w 0x7dc34b880c8b7f 0x17ce2ac85c188b2 0x4522fbc8930f6d 0x17dc22c4115861a) (w 0x17ec51181dc8bef 0xdcc2f4834f102a 0xc3408a849d1032 0x4fc08581f708b2)) (q (w 0x3842e081970be6 0x1fa2072c0e50bee 0x3940fb81dd8d32 0x189406940e588b2) (w 0x3945ff845883ef 0xd3e1af868081cb 0x23aa24ec37f0761 0x9ec45145c1948a)))) (q (q (q (w 0x17744c445f38762 0x17cc48f45f78c6a 0x1956187888e8be7 0x2f6a332c1951261) (w 0xfc05c4667832a 0x2fda05cc6990612 0xcfc16946758bba 0x1a9e03081408d0f)) (q (w 0x1dba05cc0b90fd1 0x90a354c2d3118a 0xa2c28946c193be 0x1b261b589da8d87) (w 0x1b2e2d88ba70b69 0x1b361e681eb0b69 0x8c2367c2bf1745 0x78c1ac46d3910a))) (q (q (w 0x189c3654359879a 0x1c05c881e8dab 0x1b8632e8c0e8173 0x1b8e24f8a530edd) (w 0x1742374c27f1379 0xa9c04a46eb8402 0xbec10586c08ddb 0x1b0c2e846c18c7a)) (q (w 0xafc17282250486 0x1bbe1e289028d87 0xd7a360c6d70d81 0x18f462246f78416) (w 0x1bf603d8ae48df3 0xb42380cc0f0485 0xd0437a870d8566 0x7242d483bd068e)))))) (q (q (q (q (q (w 0x11f437146f58b26 0x1c3e5478bb08dc7 0x28c4359884b11ed 0xd1c1a0810f021a) (w 0xef40cb8cab027e 0xef62c981c90b52 0x11f447480410de9 0xef40e482d30172)) (q (w 0xef62ac882d0172 0x16ca37ac70f1059 0x1a0a387cba904aa 0x1912388c65b0a72) (w 0xddc4dd47138c72 0x1eda38ac6930d1e 0x19222fbc0e10bee 0x1ed238bc639061e))) (q (q (w 0x164c37a47198caa 0x38407185590e32 0x106442d87168deb 0x150237ac0e10dea) (w 0x2ba2a0c6f50caa 0x1b5c022465588da 0x72434386e2808b 0x189c32785c08d0f)) (q (w 0x1a1e34388148b83 0x150634385f70a81 0x19d22fbc1a30b1d 0x271441b46758c6a) (w 0x13d40d1839515c2 0x20da2a0c5410d0f 0xe561ca89c5180a 0xaaa2a0c5410f8d)))) (q (q (q (w 0x2dc13ec0af04fa 0x4421c8cc28557 0x3240af8109082a 0x1804633826702ea) (w 0x180628c8135092e 0x1802371c6d70ecd 0x170434146018bfe 0x180628c85590c02)) (q (w 0x1b8c36b862f0d85 0x19dc1058a368d87 0x1b5c36186c105f6 0x146434b84b70c02) (w 0x15f2300c6350216 0x199c3d0467788ca 0x32ac19f8601033e 0x30240cb813f102a))) (q (q (w 0x422300c0b90ab2 0x5d4064815f1502 0x67c2ff825b04ce 0x18062ee86008d83) (w 0xef640a83bd1031 0x311c1de46018c02 0x4740a843bd8f6e 0xef630083bc82a3)) (q (w 0x51211ac62b0469 0x2032300c0610326 0xef62a08697077a 0x13ec0ce830f141d) (w 0x13022a0c0d50a0e 0x1564070847d172a 0x1f1c2a083bc8deb 0x10e4135888a877b))))) (q (q (q (q (w 0x197415a45418486 0x17ec36b8700856b 0x153433e47018d06 0x1c5440c47178bf2) (w 0x10522e0c64f0b82 0x196c32e85fb0a82 0x146c2dc86810d0a 0xd0424f85190a42)) (q (w 0x2e423e833f068e 0x16e602088e88a83 0x11f4260847d0b56 0x1c662a085590b36) (w 0x1c6438dc2b3059d 0x1a022a0c5e30a82 0x14641dc80110daa 0x11f424f84a102ae))) (q (q (w 0x20b20abc33f0b36 0x178c0ab46d5821e 0x16aa0abcca90daa 0x55c38d859b08fa) (w 0x15745c141578daa 0x198c23e81570abe 0x178c38941578a82 0x15040ab871390b6)) (q (w 0x16e42604157877a 0x15062ac847d0dea 0xef40ab80e10e26 0x16e655f86b282af) (w 0x1704380826b0726 0x148428c833f068e 0x4342d581971812 0x65c36a8bc918b6)))) (q (q (q (w 0x166c23e8b8b0f6e 0x1f1c05c85e30ab2 0x1504135c697101a 0x15045c584188a83) (w 0xef40ab869704d6 0x9ae02d814282af 0x1a120abc1570fb1 0xad61af8681056a)) (q (w 0x25721d0c20b0741 0x16da1dec5fb0e7a 0x23421b425d84ba 0x17e41e2854d08e6) (w 0xb360e182cc8833 0xef415a86c30089 0xe82022c63d0b2e 0x145424a43a18c7a))) (q (q (w 0x243c19e851581a2 0x136c4c6433d857e 0x16ae15c8c788a83 0x1c222e0c4d5191d) (w 0x18ec53746c38496 0x7f618281fc8dab 0x147a10dc3a90435 0x6840be451f8bc2)) (q (w 0x10bc2d6864c82fb 0x19f42758623095a 0x1a5c4d186210a7a 0x1bd65a4894c8b5b) (w 0x1c02034c19f00d1 0x67c35d470186be 0x19d634b86748d77 0xbda384c4f515c5))))))))) (q (q (q (q (q (q (q (q (w 0x22ec486820d025a 0x1c4e15c86390606 0x55a38cc5dd1329 0x8d431947138e26) (w 0x29741308711092a 0x24fc2ac84b70b32 0x83c24b800d06e2 0xc0c4f982b905ee)) (q (w 0x79c36b400d8c72 0x256c1b8893f001a 0xc0c0cb813f0216 0x2032006cb970172) (w 0x2e631c83030e12 0x1c261b885451465 0x55c389800d0171 0x2dfc00c400d81ca))) (q (q (w 0x2e60ce8019823a 0x4f6102863d0279 0x1c46310862b05f5 0x1842006c00d08b1) (w 0x28420185d308a6 0x1561f5820700aa 0x28636b89ed0221 0x3406a83031175)) (q (w 0xdc451d400d82ae 0x55e04f86548223 0x162a103c1a30b15 0x3440f446f88de) (w 0x22842e8400d81ca 0x19562358b7081cb 0x3a006c0070019 0xdd434a471387d6)))) (q (q (q (w 0x174c317860505f6 0x13041eb810b0ba2 0x1c6e2ac863d11d2 0x1aba390c6270d01) (w 0xa2400d47278abe 0x1cbe04187b68e5b 0x1b0a39ec35f0d05 0xac4361474b8682)) (q (w 0x1aa60e486a88e9b 0xd1c4258ce3193d 0x17c35947518682 0x23640a2875100b6) (w 0x20540cb81c90e1a 0x1d6e246897e8ea3 0x66c16981d10f11 0x2f1c28084be8ebb))) (q (q (w 0x13023afc7430e8e 0x1d7c2808765821e 0x1d443e3475f8e8e 0x19d440647518fb2) (w 0x338c1cd4775903e 0x1edc3a887748eff 0x19e40168b0e8ea3 0x25bc2d886cb04c2)) (q (w 0x1fdc33cc3c911ce 0x175c31a8597001a 0xb457647518ea2 0xf2447384e90d96) (w 0x27523bac5970bb2 0x1d4440f47878c62 0x1a6418489228ea3 0x123445547b58fbe))))) (q (q (q (q (w 0x1ac51547cb81e2 0x1ed40ee896e8fab 0x1d4431a85dd001a 0x1f4c18485ac83bb) (w 0x2d0a2d6c7cf0f9a 0xb44ff47518a96 0x17641e488e70d96 0x12d2365c5970a96)) (q (w 0xf4c4b987b5805a 0x7760ee881e8faf 0x228a3eec8390b11 0xdac409c3b30542) (w 0xe7410b82d29053 0x21162ac8234906f 0x211434082650cf9 0x42c3718c0b0a32))) (q (q (w 0x19041c58321027e 0x17641de484d83ba 0x1aa43f286e30b2e 0x1f34190813f0216) (w 0x268450543bd8c82 0x1e840d58813074a 0xda4340484f8706 0xe0c4278767108a)) (q (w 0x42c2ac857d08c6 0x199c0a2813f00ae 0x21344b68519077a 0x120c474484d83ba) (w 0x213642687c6909f 0xad410583891395 0xc842a586a90fca 0x190400687df0f9a)))) (q (q (q (w 0x1b841534851832e 0xe0c3cb836b0766 0x1e82370c00d0a96 0x15645db48539052) (w 0x1a0413f820b0c56 0xdac39083b31146 0x64442886e10706 0x152c41446e1832a)) (q (w 0x1f043df87910706 0x65c0c8800d0dc2 0x1b860ee884d032a 0x2052414c6410d49) (w 0x20a2426c7d90ede 0x77437088518ae6 0xe4c148877e90b7 0x1dfe59586b3106e))) (q (q (w 0x1fdc42ec6cb1099 0x9141974865801a 0x1a0c31583a1146e 0x68443285ed0846) (w 0x91628c866306d6 0x25b2197cc0d0af9 0x17c085810d048a 0x1f1c67b8145027e)) (q (w 0x1e1c259424590b6 0x40c0bc83cb06be 0xa9c05947878112 0x614231815d02d6) (w 0x10542ac809f0af2 0x152c2a685390f2e 0x1fda29cc00d0a32 0x24ac388485b801a)))))) (q (q (q (q (q (w 0x17b440a86830392 0x21963ec885d0d96 0x1f5610683eb0fa9 0xbea432c19110c9) (w 0x219442d4867855e 0x644085813b0a72 0x21441b58383032a 0x4ee0ee86e1048a)) (q (w 0x21c424284430d5d 0x16ec2ac84c1098a 0x33dc09d814100be 0x1f54007413b8f8e) (w 0x219a122c1790206 0x282c167837f0416 0x14e631e833f06d2 0x1f7a09dc13b0f6d))) (q (q (w 0x17ec42646e18efe 0x18ac2f682f71282 0x1a04342877f8c52 0x20dc19f863d0e42) (w 0x17c370854b077a 0x4340858321001a 0x1f1c3208145021e 0x17b40d1885c877b)) (q (w 0x33423eac2350d06 0x1544426c7a10346 0x152c19086a50faa 0x1f56320800d0dc2) (w 0x1f8c0e487750fc9 0x1f5419f883705a6 0x34030805f0dc2 0x514087810d0216)))) (q (q (q (w 0x77409d87c7077a 0x1dba1dec13f0fb2 0xad434287f30bda 0x1b8c11e854506e6) (w 0xad440446e18fe2 0x1b8c2a5823d0d52 0x1c843bf86808fab 0x1dfe29e863d1646)) (q (w 0xb3c15786f705ed 0x18f43ea877f067e 0x1b8632083210dc2 0xb4438081c91029) (w 0x83417b82af0c56 0x22c0bc8103001e 0x18f4371823d0f42 0x1b8c1b986f79306))) (q (q (w 0x6440c988290a7a 0x1fdc3f486410642 0xef4006813b0dc2 0x9123bfc1dd0216) (w 0x9164c183730116 0x64c29e86e30f26 0x1dfc3e787cd0fa6 0xc84006813b0216)) (q (w 0xef40c881dd0c82 0x2240c180ae8eff 0x49c2a2800f19be 0x1e5c23b86e1025a) (w 0xef40c8813b0fe2 0x1dfc0a0806100ae 0x30820c1c1dd001a 0x152c3c347cd89d2))))) (q (q (q (q (w 0x319a3c3c79b1616 0x2754121800f0206 0x2c8c340862b0cba 0x1c9c26147d58a7a) (w 0x1c9e30e82b31076 0x49c3ea833f059e 0x1b843c385bb025a 0x644190813b0306)) (q (w 0x17c0308cf7077a 0x1904006877f0282 0x241420a418383ba 0x56c360809f0212) (w 0x5d40bc80af02be 0x29ea084c3730116 0x49c007808904fa 0x151408486e3025a))) (q (q (w 0x343f8879708ee 0x18437b41098322 0x20a437183730a7a 0x9f60c886410642) (w 0x1b0600781030f05 0x1b86044810302f1 0x1b0609681270d81 0x60c084827d0f0e)) (q (w 0xef40c883210276 0x1dfc0a0806100ae 0x21d2084c1dd0c82 0x154441c84c108f6) (w 0x14f427484770b0e 0x4243e787d30f26 0x4ec3bf814100c2 0x4261de8191001a)))) (q (q (q (w 0x60e29e82450dc5 0x57c0bd8c39015d 0x15c122c17102f7 0x2c2c0a080890206) (w 0x14f43c881830216 0x1f043df87c50326 0xc84006813b0212 0xef40c881dd0c82)) (q (w 0x60e04f818c8213 0x176447341dd8ad6 0x113c05a427d8b2e 0x1c421dec09f031a) (w 0xecc34088a30416 0x4ee09d880c8def 0xe0c3bfc5390ded 0x1e1e34d853d0216))) (q (q (w 0x7243e687750f39 0x18402f872705a2 0x14f42dd87870282 0x1bda393ccf70d36) (w 0x14f4085838306d6 0x1f343c946f78d36 0x1c9c37b814100c2 0x2cb237bc69b0a7a)) (q (w 0x14f4340862909d2 0x1dfc585836b0d36 0x1ef429e869b0706 0x216c09d81af0dee) (w 0x88a084c7b70212 0x1f7c1868197126e 0x4ee00687f90fe2 0x1c42111c5df0c8d))))))) (q (q (q (q (q (q (w 0x193c102810b1452 0x88c2ce87ea8c8f 0x167634085590c8e 0x191e2ef830d12e1) (w 0x1a942ce46f78c7a 0x42409d854b0dee 0x24dc67082fa8b3b 0x8b2393c2cf055e)) (q (w 0x9ec121477f973e 0x81431e872684f7 0xcfc37b87eb032e 0x1676084813b0b3a) (w 0x4ec2ce8647101d 0x2fd209dc1090c7a 0x4ec3ed85df10b2 0x88a09dc109001a))) (q (q (w 0x21d420a42238d2e 0x26e22cec6290cb6 0x18ac2e7889d0742 0x81431e86810e42) (w 0x1bde08184b28c8f 0x40c00787c900a9 0x19542ce8c3117f2 0x88c10881a31306)) (q (w 0x1c4a393c4e90a7a 0x18c4160889d165a 0x10ec39347878c5e 0x1c9e29e84e90f0e) (w 0x101424583e31765 0xf2c03e8b2d0802 0x14f427487271616 0x1c9e00682230ff2)))) (q (q (q (w 0x173a3c8c3a106bd 0x1b043c847939546 0x1c9c29e84e90f0e 0x88e00682230ff2) (w 0x5e4341802b1801 0x14f40d1810317f2 0x4ec2f082228d83 0x1784631413b8212)) (q (w 0xbcc58582bf110a 0x18f418283831866 0x9841154223840a 0x18ac1cf837f0cfe) (w 0x8141828b8705e2 0x88c09d439f83fa 0xde42d0413b8212 0x120c41882cf017e))) (q (q (w 0x8ec20d861d0c2a 0x1f7c0cb85590e36 0x88e00687cf0fe2 0xe740a2828f156d) (w 0x4fc1c786908b43 0x26e414487110216 0x193c2e7889d0c0a 0x18f42a586810e42)) (q (w 0x19fe1028223040a 0x1c8444e8bef0c8d 0x19fc167861d0a96 0x2c2a111c2050446) (w 0xa7c1d0822d00ea 0x65c0c9879b06be 0xb4c15781c10b42 0x814111833f059e))))) (q (q (q (q (w 0x168203ac7e90fb2 0x78c4b942239962 0x20a403a41e38b2e 0x258a03ac1090276) (w 0xdd430285d3044a 0x1c6c30a88310d1e 0x276209dc63d0ab2 0x189c09e45a1853e)) (q (w 0x9840ba86830302 0xa3c11681f104be 0x10ec1ba86c10736 0x68c102863d05f6) (w 0x70422b877e827b 0x18bc11282d1113a 0x1fda0c0c205055e 0x15c0c08545027a))) (q (q (w 0x5140858223067e 0x4f6102800d027e 0x1a0c05b86270f25 0x18f4116826104be) (w 0x1b5c04082a5040a 0x18f417d83a10f42 0x3182040c545040a 0x18bc160818113ca)) (q (w 0xd7c04041818c7a 0x1652040c1810742 0xb40ba822d02ba 0x3c5df86bb0112) (w 0x78c36041f18f2e 0x7c4093812d001e 0x49c0968545040a 0x174c13f835e83e3)))) (q (q (q (w 0x704261822d07ae 0xcfc16782d30c3a 0x42c0a0805703e2 0x206102800d0102) (w 0x2020f8c72d1901 0x1f6409e81910326 0x1d603a81090fd2 0x20604481a302f5)) (q (w 0x1d7209ec3930eb9 0x1d20bdc379071e 0xe7a03ac1090bc2 0x64409f810b0a72) (w 0x27340a0422383fa 0x86c11880570302 0xc14102863d0446 0x60409d87d28303))) (q (q (w 0x1d42f08407040a 0x5c2d440758212 0x4b403880548303 0x1f2c00740558bc2) (w 0x13a402a87830206 0x42403a800d0f5a 0x8142f0813a80ab 0x88e15882ce8437)) (q (w 0x42402a821b0f61 0x18bc5d1405580ea 0xf5c30283750baa 0x130426288711062) (w 0x272425f40758c7a 0x42634a88310c0a 0x269210dc0f112f1 0x91c1ce42018402)))))) (q (q (q (q (q (w 0x25c2112c34705a6 0x17744b7422d8bba 0x152c1a7427f8c6a 0xd3e274899a854b) (w 0xd3c1cfc4e916c9 0x10ee02a80d50a7a 0x12ca261c54b1085 0x189c314889d07e6)) (q (w 0x26444e45398bc2 0x12cc61d8cd708f6 0x24f420b83c3081a 0x152c26185e10a72) (w 0x191c0b180448133 0x6c0f88b0b0516 0x2642ed81e31902 0x15742af843b0a96))) (q (q (w 0x37406a84b70aa2 0x29145db401b80aa 0x28a4313862b0c9e 0x3541a740458c9e) (w 0xf5c30288728133 0x2c720b1cbad1902 0x3921a7c53d0c52 0x12cc61d85e108f6)) (q (w 0x152c33e893d085e 0x814022816301cb 0x6c02a80d50c7a 0x58e0e4818e8037) (w 0x2620c7c3cf0829 0x6c40680550eea 0x39204cc00d0fee 0x814022813b0bb6)))) (q (q (q (w 0xa92072c5590c7a 0x156402289cb0712 0x12cc09387768877 0x82c1528629046a) (w 0x152c2ac843b041a 0x6c19080d5054b 0x343fb809900aa 0xfac316889c8037)) (q (w 0x13a42f087831156 0x6c35280d50133 0x2644465443b80aa 0x16ec01a820d0d5e) (w 0x3543c144c388f6 0x105421c84c28a73 0x28241e1848b0a72 0x37406a84e9096a))) (q (q (w 0x154352854501ae 0x1fdc21d801b0642 0x213c296401b801a 0x10ee3a28769178e) (w 0x130e27487751335 0x2fb41dc891d1011 0x1a042f686290966 0x1f141b5854b0ea2)) (q (w 0x15406a85bf0986 0xfcc2e644c38036 0x22ac347860507f2 0x1a04314864f0966) (w 0x18f41b5854b0e42 0x6c261855901aa 0x130e00687f700aa 0x319c218837f1025))))) (q (q (q (q (w 0x30ca218c36b02f2 0x5f6102830502fa 0xfcc2cac0a9001d 0x12cc455802b07f2) (w 0x2fe434186270c52 0x68410d81790d96 0x5f42a5836b0c7a 0x343f8836b0a96)) (q (w 0x130c34d805501aa 0xe8c633402b8036 0x1144e5882706fe 0xdac2ac8205060a) (w 0xd425443f98a96 0x110c35784b31156 0x131443887a108f6 0x152c2ac86650982))) (q (q (w 0x25b421d857c8953 0x12a4087813719ae 0x3433183f90f8e 0x35c06e80d50b76) (w 0xac3fb836b0ab2 0x6c2618055001a 0xae19082a48037 0x2a72135c10f04d5)) (q (w 0x130443884430906 0xa962ac84c50cca 0x33a434084311801 0x152c1b5869b0376) (w 0x6e00d87d887f3 0x12d21fcc0d507f1 0x266a218c7cb0eee 0x203434b84eb169e)))) (q (q (q (w 0x10ee00d805501aa 0x4ec106854b0861 0x4ee06a85dd09de 0x101425783eb0ef9) (w 0x100e2ee84ef0806 0x18b424689e5001d 0x100c25784b5004e 0x9e31a85dd09de)) (q (w 0x10ec00d813b00a9 0xfc42ca401b90b6 0x9c1e5862d091a 0x177431a84b5095e) (w 0x4ee1c28812804f 0xe741cc83771095 0x9e27780268807 0x10c62ae84830981))) (q (q (w 0xf0c20a81a30ca9 0x13a42578aed0916 0x1ec429e805501aa 0x10ee006801b0f5a) (w 0x15406a80e50055 0x1a9400d800d0f5a 0xae21d85730716 0x114259820d0eed)) (q (w 0x1b2c5fc88270c52 0x6841b5817d0436 0x1eb402a80d50a96 0x10ec2ac800d0036) (w 0xae00d802b0f56 0x9a022c19f0d8d 0x343d6802b0a96 0x9e00d805501aa)))))))) (q (q (q (q (q (q (w 0xedc3c1402b81f2 0xac013811d036a 0x25c057402b901a 0x39606a8a2480ab) (w 0xb4a0bec6a90ee6 0xede0e487731332 0x1fda21dc7050ea5 0x2ac2015c00d0056)) (q (w 0x12b2221c2d30566 0xbca254c5350916 0x2472261c6230c62 0xee448e40e581ca) (w 0x16dc65a84b28b2b 0x3540dd80868b7f 0x175640a80878d52 0x17542edc6f50fb1))) (q (q (w 0x16122eac53d0f8e 0x191e274858588d6 0x192631c83090c91 0x744258a7f0d65) (w 0xb4c30e82b10566 0x19fe0e488e30ee6 0x1874357c86118ad 0xa441cd46bb91ea)) (q (w 0x52c2468ae48d8f 0x1c6e2788c7d095e 0x2b12390cc7d108e 0xe743ae86c30592) (w 0x1c9e02f8cbe8593 0x1bd43d488a90e41 0x3e42a587208e5b 0x6440cb87b30e43)))) (q (q (q (w 0x67407c871a8ea3 0x1b1e1bc86c68ea7 0x1f923bac36b0f7d 0xcfc0b1877786d6) (w 0x58e2f6877506aa 0x1f6419f817d0eed 0x58c33e86290f8e 0x29fc56f416386e2)) (q (w 0xacc41d8137003a 0x72447182d30c3a 0x152c0b1401d8ee6 0x1f6407286a882c7) (w 0x18a434285ed102a 0x1f1c072c6f50d02 0x1f620b1c54b02c6 0x1bd40bec8150cfe))) (q (q (w 0x1e9a1aac39d0f8e 0xd540cb81910e42 0x1cb400e87508cff 0x65c0c88559001a) (w 0xcfc33f8355003b 0x3921aac1630a96 0x15643e3857b0a32 0x1a4c1c7801c81cb)) (q (w 0x152c2ac86810c9e 0x58c1aa87c701ca 0x39606a82d2803b 0x12b20b1c36b0fd1) (w 0x1a0431483c909e2 0x214a1aac57b0a32 0x2fb406a86670342 0x1a042fd862906fe))))) (q (q (q (q (w 0x15642bd85190d0a 0x1f1c2ac83550f6e 0x17ca1aac01d02c6 0xe3e0c883070a96) (w 0x1e842a5813b0569 0x6441c787b7032a 0x1fa41aa8163003a 0x338c6068ac28277)) (q (w 0xa641cc857d0836 0xcfc2ac839d052a 0x19c00741638f8e 0x15c42278073015e) (w 0x260c0c2815f02d2 0x27408e80a10dae 0x1e842a58373056a 0x6440cb81990f6e))) (q (q (w 0x4ec00e84b702c6 0x58e2788b3e803b 0x15ec28c811d0ea5 0xc8442242b58ab2) (w 0x1edc152810b0dea 0x15f428c8681056a 0xe2c320857b0836 0x4ec00e85590f8e)) (q (w 0x65c39087b6803b 0x203409d801d0322 0x2fe46018826803b 0xdac2a580f90366) (w 0x284c4a588268277 0x4141d5817917f2 0x169420442a5917e 0x238c2218772856b)))) (q (q (q (w 0xafc50a43558392 0x19e033814886e7 0x1a921c7cbf9104d 0x15cc00e86410276) (w 0xe3e2a5838e8757 0x215a204c05f12ed 0x414088444387b2 0x15e40ca8a9c8223)) (q (w 0x4422d2ca6b0af6 0x30fc22141118a96 0x1e8408880271032 0x1edc1978191032a) (w 0x241c2108ac48887 0x9c3ec88190392 0x6440ca87a10222 0xeac3db87c70836))) (q (q (w 0x187c3a688f68223 0x7242c98ac50b86 0x26c401387d91032 0x232414388e904ee) (w 0x4442d284830cae 0x3433187b70886 0xa92088c7c70756 0x1a92152c36b0a96)) (q (w 0x15cc00e86410222 0x15e2088c559102a 0x287a1d5c57b08d2 0xdc449a44438532) (w 0xcba234c54b020a 0x9dc30545a58ab2 0x6cc38d45f38d1e 0x1024355464f81f2)))))) (q (q (q (q (q (w 0x187c158837b0e4a 0x1b2c3ec88190b7a 0x1edc08681a11362 0x42c13b836b0c9e) (w 0x3e425a464f8082 0x1a061e4867f89e2 0xa1c25f864f0981 0x310424186571192)) (q (w 0x15f428c832f0d4a 0x190400686630af6 0x15cc00e81110f8e 0x156420d464f8ab2) (w 0x11b420a464f8c9e 0x152c34046cb88e6 0x42c1de46818222 0xe1415084c1082a))) (q (q (w 0x12cc022847b0916 0xa9c50240458a96 0x144c515816702ba 0x1141c1812d030a) (w 0x1064007806b012e 0xdac3d086e10436 0x1edc2ac81950a96 0xf242b98191096e)) (q (w 0x1a9432786810222 0x1162b9801d0c82 0x72088c19d0e41 0x1141c585731052) (w 0xe161e48c7a808b 0x53a1dec3011215 0x13c463e80f9108e 0x146409a872f0616)))) (q (q (q (w 0x2d6a289c0450af6 0x52c08584c108f6 0x3e402284f10106 0x144e2ac85130322) (w 0x193e06e80d70d6d 0xffa340c5130f6d 0x171238dc5e70792 0x315225cc6190972)) (q (w 0x4fc0a1848501ba 0x1c8626283db0982 0x4fc24180dd15a5 0x1cb620d857b0982) (w 0x1ca435587570569 0x187c158837b0e4a 0x9dc2de810f021a 0x232414384c1097e))) (q (q (w 0xcbc62084830a06 0x342be857b0836 0x20643ec86810cc6 0x1cb215ac513004e) (w 0x50c26284650076 0x3182197c57d0e42 0x2a9c620446580e2 0x602281c6190906)) (q (w 0x30ba0c0c97703a2 0x1adc39d877b159a 0x1c6a289c5930302 0xf5c40a898308ca) (w 0x434289810b08c6 0x114108832f021e 0x34340857d0836 0x198c28184bf0cc6))))) (q (w 0x15ec2be841b001a 0xde4305432f8fb2 0x1e1462088c9050e 0x106c19785a50ebe) (w 0x198c15a857d0af6 0x2f4c2ac8681001a 0x2b5808a 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,8120885333),(6,16979255381),(9,84122639843460),(12,118759605141657),(13,9335092931777203462169),(14,77380587516760990008942679),(15,3136216737647807332357),(16,1013428675763445908),(17,7969952822025636069509),(19,1139537711398584407),(21,1139537711398125655),(30,8412530502476195242009),(31,1318976),(34,9335011860384760733783),(37,65289927187891973176606855),(38,1107986675550855316),(39,74357424264358696855126184),(40,1121518367436087431),(42,7674566190327542120583),(49,10805051408),(51,55616491349509745386070151),(52,95119098388615),(57,936832844864536709),(58,8523224515651023069206),(64,8301732974134400450693),(66,4706053881015607109936734733910148),(67,5192923325111779774714655214575657),(76,9335092956520309399700),(80,999893686014886033),(83,113260906021007),(84,9076843046387410583687),(85,68723839295520),(92,14497022105),(94,110621213959702601924067388),(95,67076719501344),(96,83568588398613),(109,382845004546236437),(114,81917643235364),(115,1107991623957389462),(126,8301994206005149507717),(132,74357461319966529617059902),(136,16980287641),(138,136904701190294),(140,127008022667411),(148,14429642884),(156,88255274414892394825711620),(157,1139536064346071193),(158,122105234316143551899140102),(168,972878685320454280),(169,1153058409308422337),(171,932333093527847048),(176,122058341245070),(177,1031441426750316692),(178,999920626063032462),(182,66800826099900788803485832),(189,30527775305754884700274694),(190,68915412937749304132902953),(192,3726683684792017559557),(193,8191286718314249896081),(199,1031444175731146949),(205,454899300049461268),(229,7969930302377627345032),(233,15100879001),(234,30225285519868054475153412),(238,8301967182756507205777),(241,8560329707623531487365),(242,101167217877125),(248,127008962502825),(250,67074571862063),(251,9113637413006729183379),(254,1153060605781156000),(256,616568497062355384218412236966),(259,1153045214564942032),(265,9187491959788853706900),(269,990909028627644563),(272,1040435979876712617),(273,32989308690452),(274,292763115857379348),(275,8302007723402040770693),(278,1121531562649362616),(281,76171071437359852419358856),(282,138001058545758),(284,3726679202636424126496),(285,6308765755),(290,557139514502138156813596590216),(297,4021678471983831351342),(302,8707894651363545030829),(305,123710025187532),(308,8707709976289488437393),(309,391835709717291015),(311,6308634671),(314,8388993063),(317,105015844151468),(318,127008962683044),(319,140754200355029),(323,7382720599),(333,108312969494662),(338,77682818989679047490314408),(339,106115355779217),(340,7121289990348245041297),(341,515041091128496350622567727240),(346,9335011834544626786336),(347,7674633752568625463432),(349,6936804533563708219540),(355,1040432680335081607),(356,1382786415427115132286943000059930974710136838),(358,270245118056177705),(376,104465954029718),(380,1107989974287294614),(394,9187347846801680384148),(395,534845713204302802026381180968),(401,563000534983155748),(403,828761848916770969),(404,29319956398883712532529156),(405,120960709206164),(406,9076667380160198443158),(408,563017030409134125),(412,1108009767241474203),(413,1013411081966788743),(414,619039843447665090482360778939),(423,1139548709803794645),(424,15101305038),(425,9335079445719279796372),(426,30528476340580330452099078),(427,140750441873553),(428,127008962322565),(429,12685058222),(431,16980091054),(432,1153027619828441104),(435,12953559214),(438,125906430894253),(441,7121298999747529826449),(447,12953575596),(450,1031445275242340500),(455,76473782489599975722582164),(457,1819489987679658030),(458,9445872500154839007392),(463,1031448024491663508),(464,127005539819670),(469,101553347939368098071150657),(475,66498890031566697129222185),(477,10134536324),(478,1107985024404340884),(490,83023128215684),(503,1035950524204638342),(508,1139534415078629397),(513,1819489987612450848),(515,139103321989289),(516,238713322386694149),(518,224306412503116),(524,139103590523025),(525,53332622811168),(530,5192923324204900820964112870932630),(531,9445872495206566863053),(534,972894631594926228),(536,6107619350),(538,16913375373),(541,4095636594410358423596),(545,292756518183575569),(546,4058707082415199346758),(548,118210252128422),(549,125908847091925),(554,9076770979996205965462),(556,16643711061),(560,1071978770998018193),(563,563003284902903825),(564,9335079439122210029728),(567,77379554490089513927573649),(575,7969862722541807911060),(579,129757741392005),(588,27204041026120535947534340),(590,9445602263833815384224),(596,1139531116745236676),(597,1031445275444158597),(604,495452590235639891),(606,9076694401757962453124),(609,116011228922022),(613,999917878962077846),(616,123709488226454),(633,136903760969752),(638,136902151053462),(642,56631627382820),(643,98966247743509),(646,138555311235258),(650,117661972979867),(651,9224385468831423414426),(655,8523413694878959665321),(661,1040457420353380502),(662,12839492372788973043793),(667,14832804046),(668,1139534415078146069),(672,122060220833945),(681,1819515276648505402),(683,722987208486467894123423760388),(698,302086689357514680561196957728),(706,9445746397716005191887),(710,9445746397715736682656),(712,815235655193903236),(714,887268506998317097),(718,1139548708931281102),(719,1783457341564592145),(720,1071952929924366481),(722,53332153065504),(725,125906229338245),(726,76473745379874717779361844),(732,122406875367138913148878854),(735,39216871107069651019518920144064970920),(736,1139534415213011077),(741,131404995559591),(745,1071984270166769830),(746,77380587534781988608680104),(749,140754468642868),(761,13503566157191332872255),(763,1153045214430691536),(768,292756517445337105),(803,9445746397716005167311),(804,140754200232129),(807,1842001386330562566),(810,1013430876934627488),(812,6308732987),(815,139103321989273),(818,436871705521209361),(819,436871705521192977),(820,68725181653069),(825,8302034753247485034656),(826,139104932913377),(827,436900846203306001),(828,5132066198220934963634023593050280),(831,120960574849177),(832,9335011834544626786328),(835,140754468937953),(851,184661330094096401),(852,77380587498685011130130452),(853,216055242866692),(854,218254266122244),(855,2048684319705305776743618332385286),(856,213858904293420),(857,222652312633348),(858,3318039),(859,224851335888900),(860,7748447747163028619411),(861,17115859174618454388352226552843657239),(862,6494042131851214160008),(863,3318025),(864,9335079445721427443845),(865,4575283464424686755886),(866,4021840617514677665836),(867,35737282355232),(868,1153060609606820033),(869,14631444625),(870,1044961022799421573),(871,1040435980078088358),(872,125906699329705),(873,70124818818631641123307656),(874,70126220933327874010955926),(875,1564844),(876,1153060608666992819),(877,10847149441632870662150),(878,999917878962077828),(879,3318043),(880,8117526762517664243845),(881,127005942448278),(883,3252517),(884,1044962122512343215),(885,9076843046387410387110),(886,61662338081325388810788996),(887,1139538264443338957),(889,3252519),(890,140754468642997),(891,990909030104334469),(892,8781695141205238923414),(893,216057927548972),(894,10268852361),(895,217707194990636),(896,1139548160047939758),(897,222105241501740),(898,224854020571180),(899,127008023158934),(900,77380587534781986662424744),(901,35737349513248),(902,29139474219027),(903,71335183677961894102442152),(904,138001461330070),(905,127006948868228),(906,36876037950913222093053996),(907,1153060609606852813),(908,140754200354997),(910,68723436593188),(911,104465954054279),(913,3187007),(915,3726535061606871801861),(921,1071984270167023831),(922,3252549),(923,53332488675408),(924,3318085),(926,1139548160517701806),(928,3252551),(929,3318087),(931,222657145061452),(932,224307217989731),(933,307042075775556673538286297134),(935,14966300734),(938,12953493652),(940,3318097),(941,959364587232329875),(942,30527775292244086690578438),(944,3318109),(945,1040437629144105110),(946,423386199231766535),(947,1040435979876663446),(950,569517707998579925212902785177),(951,486444288650321940),(952,84122774061188),(964,18135842856281024290144260),(965,18135842856281025699545094),(966,68915560935102388437680265),(986,8117540287062857785477),(997,139102718173331),(1003,70126147164368727669645445),(1006,9445746396616225030304),(1033,633901772789642017670159401105),(1042,7121289988698641997972),(1043,1139548160517644476),(1045,8389378110),(1046,51682885672982),(1047,1139515171947372722),(1049,382838957635182617),(1050,106115020243097),(1053,51682885394454),(1054,117107988676740),(1055,118761551675526),(1056,1130524467246309524),(1059,10268893316),(1060,972894631594459269),(1061,1819489987478298665),(1062,1013431976714739728),(1066,7969862735735947444360),(1067,60480052568134),(1069,16980279383),(1071,201766424133708),(1072,454899300049502253),(1073,977386682524008512),(1076,9076843046387410722982),(1077,968378385838784662),(1078,1040450275608510614),(1079,8389509214),(1082,1139529467276443853),(1084,8389509182),(1086,122060287959175),(1088,1112492474403037332),(1089,828746454143238280),(1090,106115355779241),(1091,990910679573176468),(1092,8302034716959037333646),(1093,3320765255823988736044),(1096,103366442524819),(1098,118210855846020),(1101,1044962122311188646),(1102,1044962122311188649),(1103,3763397025106856566790),(1106,972861642084778119),(1107,972894627769270408),(1109,1139529467276443796),(1110,121510666346702),(1111,101715093651496),(1112,1841985443277717510),(1113,105015844151461),(1114,119307280253014),(1115,118761685926023),(1116,1126035161941188755),(1117,139100570427540),(1118,855785096015585430),(1119,139102516609205),(1120,9297843613625530097688),(1123,1013428677844189334),(1124,6510305342),(1126,6308741171),(1127,16980353230),(1128,382843355748802580),(1129,1040432680804884615),(1130,51682885484566),(1131,968375086901149846),(1132,454896551270359060),(1133,9076816019291618558130),(1134,118761551667348),(1135,8389361724),(1136,8389492796),(1137,454896551270432809),(1138,972878685320454277),(1140,53332153090118),(1141,9187550532977523703905),(1142,4095636601008770613294),(1144,2140029502323630850052),(1145,9298203974172413624516),(1146,56631627014151),(1147,454892702644117542),(1148,76170886956420413016080517),(1149,3689754181594427990020),(1150,139102516584612),(1151,101167217803412),(1152,16980336855),(1155,463926291520200745),(1156,55531042119757),(1157,1107986675550830740),(1158,12147925126),(1160,53332153114694),(1161,139100570427539),(1162,12013912236),(1163,139100570427525),(1164,8389492828),(1165,7674638263316085088398),(1166,486444289657053225),(1168,140750441873584),(1170,414377898519330836),(1171,563003285440184340),(1172,9445602263833815408807),(1180,563017029805252677),(1181,9076653869361047896214),(1183,103366442524836),(1185,990895284665188492),(1186,1031425481885761669),(1187,4612122914324849532953),(1188,106115557138606),(1191,382843355278901268),(1192,136901815607429),(1193,828761849185280148),(1194,382835108740366361),(1196,136901815607460),(1197,136901949825174),(1198,9335097462319832473764),(1199,108307600261140),(1200,4612122915425703338009),(1202,288265014660677676),(1204,13826097307),(1205,139100570427526),(1208,1121531562716471480),(1211,238708374114467845),(1213,68725651243059),(1214,563000534983155732),(1216,1745043),(1218,136904701313177),(1219,136904768659609),(1221,16711360533),(1223,136904768684185),(1225,292766963879641105),(1227,1013430876867526816),(1230,563003286044188704),(1234,1121523316177813670),(1235,9076811514592278274246),(1236,118761685827731),(1237,563009333827960868),(1238,995413179688255574),(1239,60480052568102),(1240,14295769269),(1241,1121531562515169464),(1242,633901773084789919550507647136),(1244,16040648878),(1245,4095641104608263618604),(1246,1071984270167023791),(1247,136904701567160),(1248,117108257235078),(1249,9445746396616225038496),(1250,9445872500154570481824),(1251,9445746396066469306528),(1255,28413077526199610064093228),(1256,7969822190145161576581),(1257,1121523316177961144),(1258,127005942497455),(1259,1139534413736378513),(1260,1071953480082833553),(1262,1139548159779283132),(1263,1126004373065261234),(1264,123709958054101),(1265,846777897163235461),(1268,1022418282630906004),(1269,1040432680938946695),(1271,8449437547608159715461),(1272,1108016912322150575),(1273,1107986675551035542),(1274,1040435979876712623),(1275,1040435979876737174),(1276,79169199677481),(1277,999900284091367574),(1278,9445602261634188050582),(1279,8117414159882596286597),(1280,56631627399206),(1281,1121520016770474165),(1282,6494006103054195196039),(1283,136901949825159),(1284,9335065929974743187604),(1288,77380587570812985120686244),(1289,125355601207437),(1290,7121298999747664085137),(1291,250093509938992619872183500836),(1292,6789217068525546537093),(1294,65289927250955563173068932),(1297,121502545199136),(1299,846777897163571333),(1301,7305658333200229924999),(1302,123709689569484),(1303,130307430383781),(1306,91812442480676),(1308,127008492937429),(1310,9261373529272213880982),(1311,4575067281746565644332),(1312,14429888659),(1313,387322213545590788),(1315,1107991623554711702),(1316,14429986997),(1319,1121517267924459668),(1320,53332421550112),(1324,67076719501374),(1325,7674638256168252850309),(1327,222657614962764),(1328,217709812637772),(1330,8187682863),(1332,1026918033095172228),(1333,4575211414528975290444),(1336,117658549403664),(1337,1139529467276443829),(1338,122609976590540),(1339,14967038156),(1340,67405289081771745413832844),(1341,936845490254913669),(1346,119861197504711),(1348,1108007568553975958),(1349,563003285440167968),(1351,56631425687559),(1352,1108004270019068111),(1353,972895730905170070),(1355,1044953874766020741),(1356,70126110225840185393381574),(1357,139101174407316),(1358,405368501919383568),(1359,959367887847833774),(1360,16980025497),(1361,16040730798),(1363,463924644199129120),(1364,1468220762757849127),(1365,4501293816250408206352),(1366,4021840609817492029444),(1370,2324523968508660645906),(1373,56631627227183),(1375,382828510462550021),(1376,68726255427661),(1378,59380540940324),(1379,139101174407332),(1384,98967322140813),(1386,563017030878896181),(1387,981902380739747991),(1388,4021840609816753848364),(1389,68010194880076613185478804),(1394,84122438541444),(1396,127008090284179),(1398,9335065929974743072916),(1399,71335072983970160288530573),(1400,7969961819876021706900),(1401,855785096015429767),(1403,7969961822626411495577),(1405,7969822190145161560199),(1407,68915560935102388437680260),(1408,990912328840544404),(1409,10268876934),(1410,1121526065091354820),(1411,6457112614906776092808),(1413,1237124),(1414,9076770979996407218326),(1416,1121523316177813639),(1419,1153058409308528824),(1420,1121531562716487864),(1421,136904567349432),(1422,1031448024491663570),(1423,557139516457641665558668968084),(1424,1035925232349929606),(1425,9445872506202488479932),(1426,8486470664935945076903),(1427,563003285842878496),(1428,9224493560170953719986),(1429,292763115857453076),(1430,990910679573217413),(1431,1153060609606779073),(1433,120960776315013),(1434,8449455562006065258644),(1436,1013430876867518624),(1437,7969714099905612644485),(1438,8523368657784919343254),(1440,70126147096801536703266948),(1442,7969862735735947427976),(1445,8560329700476840345736),(1446,1121518367436087446),(1447,1153058409308528856),(1448,436884902143926289),(1449,7969822190145161576583),(1450,16040845486),(1451,1153045214564942040),(1452,139102651064525),(1455,15101255815),(1456,1013428677710069908),(1457,8302034753247350726816),(1459,1031445275242569881),(1460,990910679572709523),(1461,125908376821907),(1462,1031423831812808851),(1465,1013431976714764496),(1466,139102651064468),(1469,9076798003793396162710),(1470,1108005919353659542),(1471,972878685320454279),(1474,968378385436033174),(1476,7859141737249454194841),(1477,16711983257),(1478,292768063391211537),(1481,8301863579623441465480),(1486,8523224517305122979973),(1488,436900847075663889),(1489,1040435979876712614),(1492,71335183677961894102401192),(1493,10847149439983603220486),(1497,123709689569486),(1498,15101280465),(1501,6789122479188201341073),(1504,1013431976379072665),(1506,563000534513369133),(1508,53332153114646),(1509,9076667380160198467753),(1511,14832083004),(1512,7859141737249454235781),(1513,139102516584617),(1514,101166815191190),(1516,10847144905045612494854),(1517,184665178586120209),(1518,950360688592978068),(1519,125908511531156),(1521,16040648881),(1522,68726859505751),(1524,563003285574426644),(1525,3468379737510098706453),(1526,1031445275242807444),(1527,109411541114962),(1528,8744801644812892143752),(1530,136904768684201),(1533,828750302635262088),(1536,1130524467044843668),(1538,9445746396616225054880),(1541,436899747228819481),(1544,563017030140862524),(1549,454892702778204165),(1550,463893304023654407),(1551,140754200232117),(1553,25390246427772384673071110),(1554,423386199231766547),(1563,3505273228957730586668),(1564,123709689569425),(1566,136904567357609),(1569,1697280620208058318852),(1573,1121527164602867925),(1574,8412679160296561352741),(1578,1475820599486753849348),(1579,2140029502325107515398),(1582,122060287959187),(1583,454892702778335252),(1585,8560118009301034123397),(1588,1107985025880760470),(1589,3542193746401240399948),(1593,1783478785128718412),(1598,120960574496901),(1599,8117526774614708363397),(1601,68725987008574),(1602,9445746397715736731808),(1604,3726656680787848798228),(1605,382835107062530056),(1608,55531914371117),(1610,1842007985816510510),(1611,31131795439656287464644612),(1613,123709555400851),(1615,436884902143983641),(1617,68726725238869),(1623,309518561313305554164793163820),(1625,14966841469),(1628,67077122302031),(1639,8302034753247350358161),(1643,1842020078028251140),(1644,68726724976693),(1649,222105711403052),(1652,139104060448961),(1654,67627347927078),(1656,56631426015279),(1657,7932928706946014584982),(1658,115458788458643),(1659,391835709247488007),(1670,441403896880578610),(1671,2398360480549229871108),(1679,68725315878991),(1685,8389255239)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2678442 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e82197c311117d 0x6441b583050552 0x6540cb80450fd2 0x1002022c681056a) (w 0x20c5b583c90e26 0x1b3a0f1c1e309e2 0x9a154c6d306fa 0x78e13e81e303c2)) (q (w 0xd4a12ec25d0b7d 0xa40f642b5820a 0x1196022880c86a7 0x12a4281cbb50809) (w 0x241c10f83b900ae 0x1fa2289c4e90392 0x1fa22dec4650baa 0x16f623285bd0d36))) (q (q (w 0xa440be84210e95 0x7244838513158a 0x17ac3e386630586 0x20542de84650c82) (w 0x5f415a87d882fb 0x4b417d417d88ca 0x1c0400783890412 0x18a4318848d0956)) (q (w 0x5f415acb1d0c46 0x2064232853d09d2 0x2d1418b89c082fb 0x1143f183190422) (w 0x1143d884f10106 0x1bc415986aa862f 0x33c434581fb0c3e 0x13a40d7839483f7)))) (q (q (q (w 0x1fa4232853d0d36 0x11408887b0835f 0x5f40e987b68633 0x185c35741d38632) (w 0x26bc42b868f07b6 0x12fa18cc37906ee 0xe562e184c50d76 0x7ec62b80dd0335)) (q (w 0x26bc42b84b907b6 0xde41bb85930d1a 0x23d408688f083f7 0x233446a860910c2) (w 0x233460d86950476 0x12144308d0e8957 0xb2225cc4c11076 0x4dc2d48ac50842))) (q (q (w 0x338c1c9813d039e 0x43425d86b30c3e 0xe542e483db0972 0xddc2c983190d12) (w 0x3740bd41cf86f2 0xf6c621417b8302 0x1312164c9af10ae 0x309218cc10f07b6)) (q (w 0x18141644395890a 0xa7c06b80dd13b2 0xcfc1af875d03fe 0x6e4667429f8422) (w 0x73c18c817a8973 0x1e820bdc59303f6 0xa7c1cc81cf8326 0x43406241fb867e))))) (q (q (q (q (w 0x56435980c5890a 0x1b7c1a081d1058a 0x17b409e875d0b4e 0x7ec1c7882701aa) (w 0x16841af413d8b26 0x3540c9838f0f42 0x7cc01c81410286 0xf6c1648a010c0a)) (q (w 0x4f40028001021e 0x64c42640058422 0x31209ecabb0736 0x1acc16582c502b2) (w 0xd041c98a170dbe 0x64c0c0839b0732 0x1c4436b80690f42 0x86c0078203025a))) (q (q (w 0x14f42c981fb0d82 0x502002c1a3000a 0xf6c50080390a72 0x4f40028035021e) (w 0x157c2a884650a7a 0x8440bd84ab0aba 0x2f4c3ec40058cc6 0x6bc0be8815000a)) (q (w 0x13a415a400583a6 0x206400284650a7a 0x11409d87b0800b 0x4d4152801a818b) (w 0x1f8c002801d018a 0x31618b801d808a 0x31409a832f0035 0x11400287e3003a)))) (q (q (q (w 0x1140158004803b 0x704221879a8057 0x9c23488fd033e 0x143e281110f62) (w 0xaa00ec01d008a 0xb8200ec01d17a6 0x11a2022c683145e 0x7401586f50b06)) (q (w 0x1142178682818b 0x2bb4314863106e2 0x314015853d1412 0x3160158105003a) (w 0xac06281050131 0xb8200ec01d000a 0xf4c2db40998b5e 0xfac1fd40c583d6))) (q (q (w 0x12a4079800f176a 0x119429e84e915b6 0x78c2fd802b03d6 0x9f41e485d90b62) (w 0x16002801d0b2e 0x18c4413842f0089 0x190c53984b50c52 0x152c08288bf06e2)) (q (w 0xae08389ee803b 0x11624484d50991 0x134209dc1991325 0x4c4265413d8262) (w 0x5ee34e864882b3 0x13f20bec309148d 0x17742e641818262 0x74e31c817c835f)))))) (q (q (q (q (q (w 0x22f20f1c53116ad 0x14c459741fb860a 0x33a210dc69b0cb6 0x1fd40e48ac50bda) (w 0x7f417e89b484fb 0x16b400287da853f 0x1a6c36442a58f9e 0xad41a787f6856b)) (q (w 0x1f0413e87f2858b 0xa7c152802703fa 0x15cc1c5869b058a 0x13a4602859c83fb) (w 0x1a6c15a81fd0a7a 0x18844ee41fd8376 0xebc156892905e6 0xd9434d81e706fe))) (q (q (w 0xbf44eb8ac70572 0x1a6c17e870904fb 0xa961f084c8853f 0x22dc54289a9001d) (w 0x122426a85c116b2 0xfe435442ad8436 0xab43e887c30ffe 0x21a156c69b0a7a)) (q (w 0x1f3c2a287f30d36 0x7f414f82ad0f82 0x28441b48352810f 0xf142fc84370d0a) (w 0x1612156c69b08e2 0x1a6c15684150ace 0x1fbc10d854509ba 0x7f604381fd053e)))) (q (q (q (w 0x1a6c2b5853d0c8d 0x189c314825c855b 0x10542fc867d1646 0x7f429e82ad031e) (w 0x86c34d829f010e 0x2a6c3e84087880e 0x63e00680d501c2 0x26d43cc819117b5)) (q (w 0x1a6c17e827d13ae 0x1ebc0c784070f86 0x2ea20fec087001a 0x105212ec5b304be) (w 0x17ec2fc837f03ba 0x4fc085821b19d2 0x5140308799037e 0x101c3e187af031e))) (q (q (w 0x24920dfc087001a 0x31343d7818f0a32 0x7f43e88407037e 0x1ffc3548087001a) (w 0x101c3e1869b037e 0x7f43e887af031e 0x1a9a0dfc087001a 0x204c21287990216)) (q (w 0x17ec1bf854506d6 0x1f443e1876f0ffe 0x33a42f681bf0322 0x343d7818f03fa) (w 0x21e34d8087080e 0x63e2b384dd0549 0x21f462e8a97001d 0x159c26e846b07c2))))) (q (q (q (q (w 0x13742b3858c837f 0x6ec4e2841503fb 0x21c26e821b0d36 0x188451e40878cbe) (w 0x21aa12fc67d0437 0xd34166427d8706 0xa9628e840c853f 0x2fc2ac8c0b0836)) (q (w 0xab60cb87050ca2 0x50c01c803b0b91 0x18c426442b591ea 0x1c3f042c58c4a) (w 0xb2e2eb85b48593 0x82c3b382890df1 0x12400742cd847a 0x215416089d105e2))) (q (q (w 0x18e40be81a70706 0x76c1144317861e 0xd3e1b383b0865f 0x1fc21a9c079001d) (w 0xaea1b2c00d000a 0x86215dc3111292 0xc460e28ac50496 0x31aa100c5d70401)) (q (w 0x150c5b1438f8846 0xec6220888a875f 0x270a1edc481093d 0x2aa42e243f98a76) (w 0x14fc25a44078b8e 0x80631a8200884b 0x1d92221c52f0b11 0x14a435984830aba)))) (q (q (q (w 0x1d8406e80e101ae 0x11a601c814088cb 0x11dc0d68545132d 0x12ae23b8996890b) (w 0x1aca25dc1310141 0x184206cc0d901be 0x13162e885cd050a 0xc5226ac4d90961)) (q (w 0x133a18ac2b91292 0x178c47945138262 0x14e627784ac8a63 0x13e1208337009d) (w 0xffa212c4ed0849 0x98421581ed004a 0x2e4a2c1c8f30b62 0x1b41a9458581ee))) (q (q (w 0x162606b86aa86a7 0x2a622c6c06b00a9 0x238a2cec5dd07c6 0x18d411645a192f6) (w 0x169e01887b4845b 0xcb226ac48909a9 0x116c265432d922a 0x14bc20a45a988ae)) (q (w 0xe722d3c5a70a76 0x12a2d6c2510496 0x158c5bd404b860e 0xb2e2cb82ca8b5f) (w 0x8ca212c0f90849 0xf34243840508e2 0x92412382d28467 0x148c334857e848f))))))) (q (q (q (q (q (q (w 0x103c228859c890f 0x2cea0d7c1af098a 0x3a4109445181ea 0x11b40e580728427) (w 0x2a14267407380f6 0x12245ac8a890ada 0x1a6432441cb8262 0xb344dc86f8899f)) (q (w 0x4c40be44c7898e 0x13d40a9417d8c72 0x3c425941538d3a 0x16762a484ac8adb) (w 0x16f6098863f09a5 0x16fe09881a10311 0x13222e0c13116f5 0x132631b84d90912))) (q (q (w 0xfea0b2c45302c9 0x135c5ac83c9150a 0x18c417684d288a7 0x176414285d085db) (w 0x184431d83e70b2e 0x137446342858c1e 0x17561538a7a89a7 0x181603b808902ad)) (q (w 0x10da230c5a908c1 0x2802305c3c70122 0x12442de460f83e6 0x17ce2f986928c33) (w 0x2cf225dc19f0975 0x4ac17b462787da 0x15b2321c63f0582 0x16722b6c3c9091a)))) (q (q (q (w 0xfa42658a770786 0x4be097848909ae 0x26a428585491509 0x3c076832b0a82) (w 0x229c26d812f00f6 0x20f203dc4db023e 0x136e097832b8206 0x14602883d51699)) (q (w 0x29da1eac54914ed 0x7da1eac3d5110e 0x4a454284cd0a1e 0x4bc1e5800f0dba) (w 0x122425783d50912 0x122421684890962 0x222c1a5837a825f 0x1a4c43782770cb2))) (q (q (w 0x7de3a3872b0ca2 0x2ca097c4db025d 0xd9c0b943d5812e 0xa9c1b3894282e7) (w 0x135c09742a18542 0x2cb40288a4e825f 0x1842028c48909b2 0x3742c442a78512)) (q (w 0xccc12b827a885b 0x9ee239858c84af 0x57417d80a70309 0x2bbc21b40a7857e) (w 0x5e00b83be89b7 0xefe31e83eb0151 0x173a1f5c49311b5 0xcf416e82e7054e))))) (q (q (q (q (w 0x1ae2287c2b90c7a 0x150615c82dd05d6 0x82c4de828905f5 0xccc28742898c7a) (w 0x18f444d82fb08ae 0x123431482b90b2e 0x143e06780cb0922 0xae419982e705b9)) (q (w 0x16cc217860285cf 0xd7416b83338b6a 0x8fc2cb833d13ee 0x33c248848d0c52) (w 0xb9c28785ce85af 0x165c31e80cb05ae 0x18f42cb86ea85af 0xb6419942418482))) (q (q (w 0x9042a080c713ee 0xce432e8335066e 0x18f411f82d70c66 0xb82120c2b90b2e) (w 0x79c2d9826501de 0xae42cb820b0486 0xa9c17d42d78482 0x226c22b82b9018e)) (q (w 0x18f42cb82d70b9e 0x16cc13282e0818f 0x49c14442a783ce 0x90406382a70486) (w 0xefa063c2b90b2e 0x1b34063800f0b2e 0xfb405440c78b2e 0xf442db40a98c7a)))) (q (q (q (w 0x1764063424183d6 0x57c2b28888818f 0x198420986108513 0xb5e09089ea854f) (w 0xb663d6800d0f5d 0xb9e3e0800d0f85 0x94a199c2bf1165 0x10442b84253864a)) (q (w 0x108c42f4325881e 0x194446f866f017a 0x111c328867109fe 0x19a05ec8791056) (w 0xc145e540678236 0x20ac13b886e8237 0x2de15080b6866b 0x7ea19bc56913c1))) (q (q (w 0x6b40ee41fb8702 0x9f6098827c83bb 0x12a0d6c1ad0955 0xafc027404b8242) (w 0x4861c185be809f 0x802050c19f0141 0x113c0b242018b2e 0x6de0db82a082cb)) (q (w 0x8ca150c0d70e19 0x18d40d7423380fa 0x3c0668ba2835f 0x14ac10281f1077e) (w 0xd6400740cd8b2e 0x1594103433d8582 0x343f942078a66 0x2a8c1fd435d8ffe)))))) (q (q (q (q (q (w 0x177447583e30c1a 0x17a42778bf487a3 0xb2616487de87db 0xf342da44578fd6) (w 0x176443444ab8bb2 0x9ea27fc63b0b2e 0x3c45b4427b811a 0x17c06f81408a1f)) (q (w 0x3400287f480bf 0x13ac2a287dc81bf 0x1fd406f881b0d2e 0x28b2295c801001a) (w 0x109c295858103c6 0x37c40d84eb0d2e 0x17dc400800d0fea 0x206c27585450d2e))) (q (q (w 0x200400687f501be 0x562213c56903c7 0x24042c38415089a 0x5660f185450346) (w 0x5642b385630829 0x68c1d7415983c6 0x78a0acc159084e 0x21ba0acc15909ba)) (q (w 0x110a0f1c43f087a 0xae44a244278aca 0x10fe08581d2887b 0x14c400584110929) (w 0x10462f1862d1682 0x2cca221c5630b81 0xee4483452b8a7e 0xae417f8a188a63)))) (q (q (q (w 0x57e0af85168a67 0x145e245852f1639 0xafc5fa88850a3d 0x208a297c30d0c5e) (w 0x153c0b94541800e 0x5ce20784130c1a 0x6322a4c33f1429 0x13945a94325864a)) (q (w 0xae446b454f8246 0xaa610282a88ac7 0xdf41bf8885065d 0xa541a5839c865f) (w 0x17c464888e086fb 0x15c62ac833486ff 0x90a13fc6a304fd 0xbec05385818412))) (q (q (w 0x2d3a053c12d0dae 0x76c5ce45898d46 0x16762d688e083b7 0x106c156851d03ee) (w 0x2ac2b880bf0af6 0x94c33841f7832e 0x132a129c6511232 0x13a429542ad89ba)) (q (w 0x15e420e866c8b5b 0x57450a45798a4a 0x107c49c45bf82de 0xef631183bc883f) (w 0x17061b381b70d79 0x3a2fbc19f04f5 0x7c45d1460d80ee 0x189c00741f1840a))))) (q (q (q (q (w 0xae41808b888c4f 0xd8e1b187d88c77 0x3a18bc4fb062d 0xc5c08b864791ca) (w 0x13ec18e81b316fe 0xc762c88afe862f 0x24322c8c2b903a5 0x1fdc5e488030266)) (q (w 0x16443aa810b020a 0x1fda2c8ca03101a 0x196e40688031792 0x13d427184ef087e) (w 0x16463ec85910572 0x191232ec4f502f5 0x2fa4410465f8bc6 0x1fdc0708661801a))) (q (q (w 0x192427184ef1006 0x3a324c80d0f6e 0x13c2868b330a1e 0x40c1e584d4809f) (w 0x22dc02788b9001e 0x18e44d985990912 0x2122027c22d09de 0x14c425844d58206)) (q (w 0xabc21f883a8963 0x206425880d518be 0x18e44d98815045a 0x200c2ac87c709de) (w 0x10fc26044b1809e 0x1564258863108f6 0x1a643fb804f1006 0x197440686490612)))) (q (q (q (w 0x9f2027c591062e 0x2c6c40a8c5f055e 0xdcc3d044b181c2 0x20b40ca843f0706) (w 0x12c44018559133a 0x384291897d067e 0x1edc3e38309009e 0x192434c8821101a)) (q (w 0x13e2c883170cba 0x200a1b9c34d1375 0x200a0c0c5590302 0x13f40858131105a) (w 0x18e44b887f70302 0x203402785e90636 0x15940af404f8cba 0x606002885a82bf))) (q (q (w 0x12d218dc0070fed 0x12c628c866b0b2a 0x52a260c4390829 0x97a27ec45115ca) (w 0x221a12fc4290856 0x1c401450d8a76 0x1c4d887f68a1f 0x164629b8b328a63)) (q (w 0xb0408c84910ed9 0x153c67989d1001e 0x153e09284e50233 0x13c45bf89c108fd) (w 0x474401831b0b2b 0x166640f81a70a9e 0x150213ec27d0a1d 0x150640f818117d2)))))))) (q (q (q (q (q (q (q (w 0x199c16785490f41 0x1f1c406838301c2 0x207c13e82bf055e 0x1edc13e82b90fb2) (w 0x27f213ec599103e 0x1c1c0e58b250d3e 0xe0c178863f09ae 0x1a7c4fe834e8a93)) (q (w 0x200c1a7c81f0302 0xe0c13e87f70a92 0x72a13ec38b007e 0xda434f41cb89ae) (w 0xcb415183ad076a 0x7ec1a788030c7e 0x7ee1c1827d0342 0x9f615c8bd10635))) (q (q (w 0x25241d38a130d79 0x41c0158a2705be 0x1e841b080770636 0xae413e87c70cca) (w 0x1502015c81f0f6e 0xe9c35e427d8a0e 0x1dc04485bf06ce 0x31cc33b431b86ae)) (q (w 0x16435b86ad081a 0x2c9c09f814301ae 0xc6c3d0819508ce 0x1f6413e87f70206) (w 0x443db83830056 0xfc40f81811042 0x4b40938803001e 0x16640fd810b0262)))) (q (q (q (w 0x2ab2015c80d0716 0x128c62f81c7083e 0x18545e2866d124a 0xfe49385230c3a) (w 0x196413b872306f5 0x156c52c87310d1e 0x16f202cc8fb0782 0x106420a8a850ade)) (q (w 0x11ec62f88151202 0x16416740d78c3a 0x1064260405998be 0x2aaa0fdc81511f6) (w 0x7cc0fd88f7048e 0x16415782b10892 0x154a02cc9010f42 0x1ad4349868f0cb2))) (q (q (w 0x71c089857705a6 0xc000805f157e 0x1484333880300b2 0x71c0fd40598a36) (w 0x16430b895518be 0x1284290851b1202 0xfc41080d7093e 0xe2c28386670f42)) (q (w 0xc143ec87c70f6e 0xbf418388030706 0xfe027880d0056 0x122445b8455107d) (w 0x4c401f87f709ae 0x1bda01fc8030c7e 0x25a40c240598796 0x247202fc09704f6))))) (q (q (q (q (w 0x20542bd83550cd6 0x3543568bed18e6 0x199c05d89771846 0x654332806108ce) (w 0x1f1c01a805f0f42 0x1fdc0c088210a6e 0x35c02c800e81af 0x260418281a10706)) (q (w 0x207c3db87d90a6e 0xbf401f827d0fee 0x13c406802b060e 0x1dc04485c080b3) (w 0x199400787a10dc2 0x35e4c0810b025a 0x71e1b382830649 0x199c007805f0f41))) (q (q (w 0x3a0fdc0d50206 0x5e404880930b02 0x10540e389df03f6 0x18a4318848b05f6) (w 0x14dc06b80590c46 0xc143e381a10706 0x1fdc3db8981096e 0xc1c17e803f04fa)) (q (w 0x166027880d0056 0x1a7c1d982590dd9 0x120c2844091881e 0x10342a8851d0ca6) (w 0x119c0528cd7031a 0x1e8412181950cca 0x24400886e1011e 0x604410815502ba)))) (q (q (q (w 0x23e21c881f101a 0x2460c4845d0309 0x1ac51581b71409 0x199c00787a107ca) (w 0x23c0bc80d50206 0x1262047c091101a 0x3c332851d0022 0x8243d085790ce2)) (q (w 0x113c14680b30ca2 0x2940c6855108b6 0x5a419f8367074a 0x60441083050f8e) (w 0x24421c83070f6e 0x2ec19440938706 0x119c333826b0af6 0x1e82052c1950cca))) (q (q (w 0x4600880a50baa 0x6343d085511741 0x4400780a30b1a 0x23c28c816b02ca) (w 0xe0c048815d0126 0x260418287c70342 0x207c3db81811042 0xc1c17e827d0fee)) (q (w 0x18143d04011901a 0x42c0968665001e 0x1fdc4c080590022 0x1edc0d0803f04fa) (w 0xbf418283070f8e 0x46027880d0056 0xae00385ad0fed 0x17f4053403f903e)))))) (q (q (q (q (q (w 0x188c318862d09b6 0xf2458e8415176a 0x20aa02cc53f0a2e 0x241c1bd841f186e) (w 0x1bcc37d8bd90e4a 0x87c2cf82970526 0x16440a81c90e3a 0x4b402f87a100c2)) (q (w 0x260432a800f006a 0x1f64108838b0706 0x13a40dd86510a7e 0x21c41080070fee) (w 0x14c02483fc80b3 0xfc298805880bf 0x183c40a403f903e 0x14ec1ba844b170a))) (q (q (w 0xf5c54288191056 0x26a443685af0aa2 0x2084160812b18ba 0x166244863f09ba) (w 0x16400784dd0a55 0x13740438489116e 0x3364651837280b3 0x15442f6886f11c2)) (q (w 0x6ec1d785430c16 0x10f2030c471082e 0x1374030408f85fa 0x206404780618fb2) (w 0x23e3fb80871042 0x23c1f385d9152d 0x1052047c4dd08e2 0x13740478443027a)))) (q (q (q (w 0xbf42b1408f8c7e 0xf5c50081f300c2 0x105423883c707f6 0x17ac0df81310b5e) (w 0x84404388211032 0x20543fb863f09ba 0x134a030c059011e 0x184047c3e70262)) (q (w 0x24626e8c9a80c3 0x39c02f850712bd 0x19443498375170a 0x21f4318847b0aa2) (w 0x11c4048800f116e 0x4a426885af082a 0x18fc02c87f700c2 0x208401f880309ba))) (q (q (w 0xbd201fc135010e 0x3c1608c5d1966 0x18fc0948a1d07d2 0xc14043882109ba) (w 0x123407880d280b3 0x17c0648b6080bf 0x80c00782c1091a 0x1fdc274830505e2)) (q (w 0x1644018383000e 0x200a02cc7c71616 0x25543fb402b8056 0x221411481c10b4e) (w 0xabc15c82bf0fb2 0x28040f9832f05e6 0x1f418283d707c2 0x128202fc63f09ba))))) (q (q (q (q (w 0x46c3fb82bb0a0e 0x11423d83b9005e 0x159c0c783fd058a 0x269c113841508d6) (w 0x18fc26e807d026a 0x1162f38232805f 0x205440c805f005d 0x21c18284dd008a)) (q (w 0xc142f082a8805f 0x114017802a808b 0xfc3e3805900fa 0x3f43b8402b903e) (w 0x200c00387f70b2a 0x6f4183833b0a9e 0xbc01587b6805f 0x46027881f0022))) (q (q (w 0xae024804705e1 0xbe10685cb0109 0xb4a01fc4e90a19 0x1161a688e1049e) (w 0x29aa023c8350fb1 0x37c400404f8836 0x17e1b287fc80b3 0x5a030c63f0395)) (q (w 0x5e56285050842 0x20ca042c525195d 0xe4c20140918682 0x138c57440938d8e) (w 0x2960cf80ac8147 0x2c12053c0e5095d 0x1f5c47c83d30866 0x22e400785d70b2e)))) (q (q (q (w 0x1622056c5970c6a 0x2ea205dc38b0ae6 0x251c3fb40c98c06 0x13bc069c7b71042) (w 0x31c3ec80bb09f6 0x35e2718b4a8177 0x11e4374828b0149 0x101420089b907a2)) (q (w 0x2ec37788eb0ae6 0x29c2052c5d70b2e 0xfd415580e10c02 0x38430087990716) (w 0x11b430840df8fde 0x37c2e883ff0416 0x38405286010f32 0x35c17382d90fde))) (q (q (w 0x12ac56881e9004a 0x9c4758635079a 0x1f642cb80bb0bae 0x67c05940a5818e) (w 0x37c300879881bf 0x90c4ae8ad104aa 0x2a8c22d845f02c2 0x38409383a10c22)) (q (w 0x165c17382d90fde 0xb0406387d9004e 0x23ac052800f0146 0x165c2eb83bf0176) (w 0xc341ac80cc8147 0x131a051c5d70146 0xbac2d440a58b96 0x33658d84ff050a))))))) (q (q (q (q (q (q (w 0x19e2051cb8b0145 0x18d405184ef187a 0x2ec2eb8597018e 0xb042488b288147) (w 0x175c2cb80a90536 0x9c2b9827e8153 0x1f7a05dc0c7026a 0x9c3f680bb12c2)) (q (w 0x2ee06387d9026a 0x1fdc58b800d0d45 0x2ec3d5830f130e 0x1f8205dc5730bae) (w 0x23ac06680bb09c6 0x175c05d87e10b2e 0xc2411640a38146 0x1f0433287968177))) (q (q (w 0xfdc0e080b112aa 0x10bc21584350596 0x3244d282af0216 0xa2c4f882cd1752) (w 0x18d411e86e90416 0xc2458b869913a6 0x23ac05d80c70fb2 0x5ca058c5d70b2e)) (q (w 0x32e06582f50746 0xb0431980cf01a2 0x15cc31a83cd001e 0x23ac1848b170d32) (w 0x8fc15385d70b2e 0x103c58880c911e6 0x2ec05886111372 0x175c2cb88eb018e)))) (q (q (q (w 0x28c1848b170d32 0x175c29781f08163 0x145406540cd8612 0x18cc0be849515ae) (w 0x104c064823f054e 0x18d44f88611081e 0x33405d8573018e 0x2c5c34c859711d6)) (q (w 0x160a065c5d70612 0x24441e684ab07ae 0x2e2c1df87af001e 0x3342eb80c70b2e) (w 0xb041848b170d32 0x116c17640cf8196 0x33c05285d1098a 0x2ec05880cb0fee))) (q (q (w 0x28c18489d3019a 0x175c2cb863511d6 0xce401681768147 0x10d42fe824303da) (w 0xb2c47984110866 0x17341b383f3160a 0x175c2cb8635137a 0x2c5c34c89d3018e)) (q (w 0x2fbc3b1402d8612 0xb2c47985fd0b06 0x1a642eb8597160a 0x2960638309162e) (w 0xa9c3198ad703a5 0x8f411f84130582 0xf3406484c5001e 0xb405283c507e6))))) (q (q (q (q (w 0x18d43f8847d077e 0x1a644e985d70b2e 0x2c5c34e87fd018e 0x2c6c184822d0612) (w 0x9406b402d8612 0x31c582826103da 0x1cca052c5d70596 0x26e410d40b18bae)) (q (w 0x16cc5d480a9047a 0x2a606385d70b2e 0x10bc05dcb7d0829 0x2c427185a90152) (w 0x29631a80a50262 0xbe01781b90165 0x2b431984950016 0x2c44172841308be))) (q (q (w 0x8043088aa3054e 0x8f411f825b1372 0x18d434b84350192 0x175c4c789d30b2e) (w 0x1a8a005cb4f018e 0x2a054c7fd004e 0x117c017400b885e 0x8f410086111546)) (q (w 0x16cc5d4825d0062 0x165c054800b0e1e 0xb42eb898f169e 0x185c56a400b818e) (w 0x165c5f888f2805f 0x9840f680250bae 0xc616580c7160a 0x2b601386970ff9)))) (q (q (q (w 0xfac594851116e5 0xfc400784150926 0x18d41e283cd07c6 0x83417280a90b2e) (w 0xc400585cf0b9a 0x263c5a789d3015a 0x31c2eb85970c6a 0x13d4406400b805a)) (q (w 0x2e05180a50016 0xc340f883bf0679 0x2e2cb85d70016 0x22742e78be30a3d) (w 0x81418685df0c6a 0x95416383ba805b 0x88436b820503b6 0x234c1dd40318c5e))) (q (q (w 0x454102803118c6 0xc342ef8bf5005a 0x1dbc06a84b0805b 0x1c12018c1c91356) (w 0xbc16740a38696 0x296275817a805f 0x72418780e50041 0x1fa41a484f5102a)) (q (w 0x19d441087d902a6 0x8428382d28043 0xd243fb88150392 0x20843ec81530fd2) (w 0x3a010c7c70cea 0x18b424683bf0a56 0x13ac2ee853f014e 0x29605287e90692)))))) (q (q (q (q (q (w 0x29e1db85190b41 0x208401081c90149 0x20543ec87c70cea 0x3c09689ea8043) (w 0x27541ad89511122 0x2c01083030572 0x3ec0264021805a 0xc0c15c82d7063a)) (q (w 0x27d2026c7b70c6a 0xf440640a58702 0xc52026c04d0f8e 0x10fc052865b020a) (w 0x13425b82b90606 0x2a63518718814b 0x2b6006822d0fed 0xc0c02680a50152))) (q (q (w 0x29600887e8809b 0x443f4898501a5 0x1f6440680ad045a 0x2c0168021009a) (w 0x2cb409486268153 0x200a056c54b0f96 0x144a054c0a9137e 0x138c1f381af0c5a)) (q (w 0x34c01388030bba 0x1fa418787d90c6a 0x116c20a40b18612 0x28e462580230a16) (w 0x122426c8b2d07ce 0x8c094886c8047 0x9fa011c4d90912 0x2c401188030036)))) (q (q (q (w 0x2a418783090f6e 0xb4005880d009a 0x25ac3ec400b8042 0x8601e87d88037) (w 0x8e410834905a5 0xb624484d90959 0x1f6201ec11f1525 0x129c04c404d81ee)) (q (w 0xd6c3ec40998c62 0x14d42a384148153 0x2ce34b86448163 0x3261e485170a05) (w 0x32e542856f08c1 0xf2066ca270fb1 0x338a01ec3e109ca 0x10e41ee40cf8b3a))) (q (q (w 0x35e08287d881a3 0x1f6206fc34912f9 0xaf43ec40e592b6 0x3c628e857a81cf) (w 0x1f6207bc9510fb1 0x7643ec40fd8626 0x41616d87d88207 0x1f6208ac2df0fb1)) (q (w 0xbe43ec411b83ca 0x54e16e87d8827b 0x1f620aac3030fb1 0xb843ec40ff81fe) (w 0x58617187d882bb 0x1f62080c1010fb1 0x3ac3ec40ef81de 0x3ce07987d881d7))))) (q (q (q (q (w 0x1f6207dc0fb0fb1 0x77c3ec4107820e 0x5a617f87d882cb 0x1f620b9c3010fb1) (w 0xb543ec41778572 0x5f60f087d882f7 0x1f620c4c1e70fb1 0xb0c190418d83d6)) (q (w 0x65616181ec831f 0x1f620d7c3710fb1 0x22ec3ec41bd86de 0x71e49f87d8837f) (w 0x1f620e5c9590fb1 0x245c3ec41d39216 0x76e4f187d883b3 0x1f620efc9530fb1))) (q (q (w 0x27bc3ec41e193e6 0x79e4f487d883cb 0x1f620f5ca490fb1 0x1e343ec41ed9482) (w 0x7ee54f87d883e3 0x1f62100ca070fb1 0xdb43ec420b96ce 0x88658f87d8841b)) (q (w 0x1f62113cb350fb1 0x23fc3ec4229928a 0x8ce5b687d8845b 0x1f6211ecc7f0fb1) (w 0x16ac3ec423f98d2 0x93e55087d8848f 0x1f6212ac9f70fb1 0x22443ec4259921a)))) (q (q (q (w 0x97636887d884b7 0x1f6213ec8810fb1 0x22fc3ec427f864e 0xa2e48987d8850b) (w 0x1f62062c0c50fb1 0xb0c013428d983e 0x7600e87d8804f 0x1f62149c8250fb1)) (q (w 0x9043ec42978b0a 0x31e06387d88483 0x1f62153c5630fb1 0x14cc3ec42a997ba) (w 0xabe31d87d88557 0x1f62158c3bd0fb1 0x2c3fa40998132 0x7c16942b98ff2))) (q (q (w 0x34400401f81c6 0x1dc05740e38572 0x9e414180b48573 0x163a0dcc0a90372) (w 0x13741a889c71766 0x10cc2db41fd83fa 0xf3c318817b0966 0x28e1a180a282f7)) (q (w 0x1fc2141c1730279 0x3441042bb80c2 0xaf63128114801b 0x1bc27281230295) (w 0xafe1a489ac8247 0x17d2161c349014d 0x16c10f42c58846 0x54c3188162858f))))))))) (q (q (q (q (q (q (q (q (w 0x1f8407e82cb81fe 0x211a166c7e106c6 0x22d400c42d5848e 0x66402830f033a) (w 0x3c42380e70eb5 0x4ec3cc42d981fe 0x5340d481a50ffa 0xb2c19f82cd01fe)) (q (w 0x69403382d8829b 0x13b43fe813b0f32 0x3fc0c68847029a 0x19e165833f059a) (w 0x3fc03382a902c5 0x53633d860280cf 0xf4c062823d04ca 0x79c08a817b0552))) (q (q (w 0x211c441417b82fa 0x89c119835302f6 0x19e07f80670f86 0x54a0bdc0e702a5) (w 0x6a619f804d02ee 0x79e0be804d0459 0x7cc14b80570439 0xe5c3fe837505e2)) (q (w 0x2eea02bc2990276 0x15c3cc804d0362 0x6a40f387c305aa 0x6a6423814880af) (w 0x6340f3c00f00de 0x11c1b180e70526 0x6cc02b87e1009a 0xb12023c0570fc2)))) (q (q (q (w 0x8dc38e8cd90392 0x39e07c816280af 0x7a42db82670065 0x70419188208067) (w 0x200c00286030b6e 0x7a615f87e082c7 0x89e1a4853f1021 0x23a411384250fc5)) (q (w 0x14640b181e9000a 0x103c1eb847b103e 0x3c3168033070a 0x10142f183e51382) (w 0x2dac37e83c907fa 0x2d120b1c4f10912 0xf944e08163060e 0x2dac37e84f107fa))) (q (q (w 0x5340ae41638792 0xcc0b1818d018a 0xf944e0800f070a 0xff43168631081e) (w 0xf245b586fd09e2 0xf2433f848b115a 0x5362268414818b 0x70419183490149)) (q (w 0x201c39b881082c7 0xcc30185b702c6 0x129428c84630dfa 0x10a41e4862d176a) (w 0x12240628b6b0916 0xcc452800e8067 0x2dac37e84f1094a 0x532019c3c90cfe))))) (q (q (q (q (w 0x53631684010dde 0x207c0b1c0051005 0xf24019814d0bc6 0x31437e848909e2) (w 0x2032019cb6b0916 0x53628c84630e6e 0x82c0a6817300cd 0x12240628bb50066)) (q (w 0x17a019c0e70916 0x35402240678a7a 0x39e2458414818b 0xe7a017c349005d) (w 0x325c168414d81ae 0x214605418d842a 0x33e067839883d3 0x92c105c0ab0ae9))) (q (q (w 0x7d41ce85250a3a 0xd2446f8ad5032e 0x155407842158ca2 0x10e0218c5681e3) (w 0x5e2113c3410445 0x482119c0890202 0x33b2090c3af12d2 0x21e211bca6504da)) (q (w 0x18dc059423d8c12 0x11ba059c4dd0bc6 0x1acc049424b8ad6 0x33400742658812) (w 0x5dc5ea80a904b6 0xaaa066c1690e3e 0x3360668b0b0202 0x78c303855f0889)))) (q (q (q (w 0x8241c48b8483c7 0x9743e342098266 0x99e60e826484bb 0x196089800300c9) (w 0x33c0518a650e15 0x119c0788747081a 0xff2067c6510332 0x1f1a136c42f0856)) (q (w 0x3ac0bd417d82fa 0xa4e092823e82f7 0x5ec07e81a703cd 0x76c5fd417b81fa) (w 0xd8c07e81a702f6 0x1b43e340fd809a 0x5ee0bb82d680db 0x1f1a0d3c4fb0171))) (q (q (w 0xa5438241e7845e 0x32541cc839d06ee 0x111c21d422f8d8e 0xbcc0ff80a8852f) (w 0x1e5a154c16902ee 0xaae3cc87a3000e 0x5dc01581df0dad 0xaf411f827e857f)) (q (w 0x64407d8149004a 0x3a11fc11d02e6 0x52415882bf19ea 0x74a15fc173009a) (w 0x64415f42c58c72 0x88211fc23f023a 0x4b457942218552 0x12cc15e83890536)))))) (q (q (q (q (q (w 0x14fc06b81fb1302 0xada14dc62302ee 0x1e5c61c8089004a 0x1edc0038193001e) (w 0x49c096823f0322 0xa412282aa8553 0x1ebc0078193004a 0x64409681270552)) (q (w 0x862014c641047e 0x15440f9882b0722 0x22f44fd82f10f8e 0x2f3c01442458322) (w 0x2a40e086d7048a 0xaf40ef8821067e 0x57c0bb81bf04fa 0x18fc14d86230c42))) (q (q (w 0x59c23a80548053 0x1240ee8185082a 0x188c310815f05de 0x11dc2c64049812e) (w 0x12417886d70116 0x9643db81930556 0xa6c01481011616 0x190411f81910c7e)) (q (w 0x76c040816e8053 0x143c3fb40558112 0x54c1c482208103 0x20429f80d703f6) (w 0xab2040c02902ee 0x4f436b811b097a 0x204098856903da 0x1e6a014c1770052)))) (q (q (q (w 0x1ec2040c78f032e 0x20320b3c1930332 0x8fc01487b7032e 0x72c4598a048053) (w 0x3bc054808b001e 0x78436b83870202 0x18e407282c505ee 0x5be0bb880f01df)) (q (w 0x5bc0cb80ef0f71 0x204014819102ee 0xbca077c23f02ce 0x1b5c0548025160e) (w 0x77c0a981150112 0x9640078639004b 0x920b7c1770f72 0x203c58586390202))) (q (q (w 0x4b4093816f032e 0x5dc0b3808101de 0x96014823f0322 0x3c04e847714b5) (w 0x49c09682790053 0x2240f880ae8103 0x30e4066810103ca 0x130c310815f1616)) (q (w 0xe2404e808105e6 0x40402a408182ee 0x49c09680a9001e 0x1560c880250102) (w 0x73c040c23f0f6d 0x3a02ac0550113 0x1b5c054811b04b6 0x33d4014409d8712))))) (q (q (q (q (w 0x334311820f1642 0x27409e825505e2 0x6e413e402984b2 0x4f4178802b0092) (w 0x246c53481048093 0x1b5c054820d00d2 0xa2461c80490712 0x2240148009012e)) (q (w 0x6440bb802500aa 0x200c0d687a08013 0x240aa881f0302 0x962a280810326) (w 0x61a014c08b0b19 0x1832024c18b05d2 0x56c0b580af0b1a 0x15ac04f824b0092))) (q (q (w 0xae4007404988ee 0x9640b8815b02fe 0x10542c5808d04f6 0x11dc103804906a2) (w 0x240aa86a10322 0x64c3d0838b004a 0x2040cb880d0102 0x2fc07889ce8013)) (q (w 0x1261f687c6804b 0x5ea02ac05901c5 0x49c67a406982e6 0x22627483f88103) (w 0x176a04bc99d0019 0x9c411b401d803a 0x2be0d580b6813b 0x78a05bc65103e9)))) (q (q (q (w 0x164c15a40cd87b2 0xc601880a681c7 0x3be326831f0f8d 0x1f1a078c2a30f8d) (w 0xa743e341038206 0x4f62f287c6820b 0x1f1a0adc5e90f8d 0x17843e341678bce)) (q (w 0x5be18687c682d7 0x1f1a0b8c3050f8d 0x1e43e340838106 0x1c603887c680f3) (w 0x1f1a0b2c1650f8d 0x5a43e3417b8616 0x5fe0ff87c682d3 0x1f1a0c2c2050f8d))) (q (q (w 0x80c3e3407d80fa 0x62e11587c6830f 0x83a0c8c2310f8d 0x8440f741ab8422) (w 0x6561088194835b 0x6520c7c211031d 0x6562d885b504c2 0x9920dcc04512c9)) (q (w 0x5416841bf84d6 0x322a00ac0dd0282 0x1aca0e0c8f50072 0x2bda0e7c0d907b6) (w 0x15a43f741db830e 0x61c58582f083bb 0x45c076847e83c7 0x1eec00287ac81db))))))) (q (q (q (q (q (q (w 0x9c002805483cb 0x18bc0844055896e 0x42c17882f706ea 0x1d631e818500ea) (w 0x4a084c06d001d 0x6cc57889d10096 0x502009c125060e 0xaba01dc03b0082)) (q (w 0x2254586404b82ca 0x3ec0b2816083df 0x5bc0ad864a81f7 0x656316819483e3) (w 0x190c17a82810355 0x6420fac2c10256 0x64617882f70666 0x8b20d3c30f034d))) (q (q (w 0xd1411141fb82fa 0x6460c881e683ff 0x14e2101c3790479 0x6562f183c9032a) (w 0x215c4378cf10761 0x19442c989bb0d22 0x81e2ac8318840b 0x3212107c42704c5)) (q (w 0x146439e421189d2 0x1b403c800e8443 0x1e608181c680db 0x3ae08b80eb03a5) (w 0x5a40c38133054d 0x5a40de8078822f 0x4ce2808d0c80f3 0x2072040c4910101)))) (q (q (q (w 0x22bc023415982b2 0x23404d8414808f 0xba04dc3d5016a 0x54205ac1ff15b2) (w 0x13dc0da808302f6 0x38c1ee8baa82a3 0xfdc62e40e38b26 0x1dc035800f0c32)) (q (w 0x165c2ec86ee80ef 0x4044ff815c837b 0x6242fd82688203 0x14841e0415d835e) (w 0x12820c4c4a118be 0x49414141c78782 0x19bc2938ad88447 0x944336422b8ce2))) (q (q (w 0x15bc25d422d8ce2 0x17e42fd8901082a 0x6ac02985bc8463 0xbd417b85510712) (w 0x18fc314862b046a 0xa7c4718ad880a7 0x56c0b78b188357 0x24ea11ac81f0c7e)) (q (w 0x26040f742378dae 0x135c59981290c7e 0x2a4453a41298ff2 0x1224028802d0786) (w 0x1fdc016c4e30c6e 0x14628c85230252 0x3a094c0f90f65 0x13f2091c12308a2))))) (q (q (q (q (w 0x2060ce811f0102 0x466273830f0231 0x7be40f800b1031 0x240420c80cb0829) (w 0xb628c802c8197 0x241a11ec81f0fee 0x49408c423f8936 0x2e2c40a4119833a)) (q (w 0x8fe07087b7047e 0x2afc0a2818d11ed 0xa44361876e831b 0xb4c1a38341031a) (w 0x1eda0c6c1c9032e 0x14840c682458232 0x138c065418d847e 0x32e09886670f42))) (q (q (w 0x20840c68815048a 0x14411a823d047e 0x2034028c1ef103e 0x2cc3548814831b) (w 0x2ed20f7c6970182 0x161c31b81310b5e 0x8f60d1856909be 0x19ca0c6c18d0a32)) (q (w 0x8fe2b481a31202 0x63428c8051101e 0x634028880f09ba 0x1a840d181fc848b) (w 0x914028880f0716 0x18840af4051831a 0x133a0c6c48f0b5e 0x7f602887e909c6)))) (q (q (q (w 0x91641085230fed 0x2032125c8c10f59 0x207c0fe802d048a 0x137459c8120805b) (w 0x1443f581bb0a32 0x8f40168569005a 0x1bfa016c519005a 0x1052028c345069a)) (q (w 0x48626e84d1031a 0x137426885af0829 0x13742a2823e831b 0x684078849c8377) (w 0x113c26440f19242 0x12a40588453150a 0x122443a83c90896 0xcac5ef40b189c6))) (q (q (w 0x1fdc06080ca83fb 0x197c2f186a30162 0xe2c2b984e30c6e 0x30464440b18f6e) (w 0x2c440a812f0fee 0x29440f8235005a 0x2cc06f88208163 0x15140f740b3901a)) (q (w 0x72401183370fee 0x1fdc06080b3102a 0x294016880d066e 0x8e058881f046a) (w 0x8a016c19d0a9d 0x2592011c81f0232 0x2c62ae882b066a 0x194446f838f0cdd)))))) (q (q (q (q (q (w 0x3c408283668167 0x522060c69f1242 0x17ec04a406d80da 0x5ec03a40958bf2) (w 0x6744c0806c80eb 0x1b607c817b023a 0x32e3dd8033102d 0x1a8c27d815b01dd)) (q (w 0x1fa418b87b681df 0x416024881e81e3 0x15ea08ccb330329 0x1243fb404f809e) (w 0x207c0118803001a 0x656150826682b7 0x13bc08c88150392 0x20842a5800b1032))) (q (q (w 0x200c0cb800d0fee 0x20340528023103e 0x4443db415b82b6 0x3441087f702b6) (w 0x1a1a088c0231006 0x44440f88210d2e 0x1f4038800e8223 0x13bc511811880e3)) (q (w 0x8c2ac880280fb 0x1f4053881482b7 0x2941a4819702b6 0x207c082880d09de) (w 0x29c077407d8222 0xe2c1a48033102a 0x1f407887b709e6 0x125c0888663103e)))) (q (q (q (w 0x4641db881480fb 0x14fc05283490092 0x44440f807d09d6 0x34c4c580de80fb) (w 0x207c4068245014a 0x29e03e81110cc6 0x207c31c84f503e1 0xfbc1fd40d3814e)) (q (w 0x159420a83c50bee 0x19542f184770972 0x180440a87a109ea 0x14640d180d311b2) (w 0xd24070800b12fa 0x8c03e87f7014a 0x2e40f8111014e 0x239400788470425))) (q (q (w 0x6d427c830f16fe 0x29c40f800b0f6e 0x8e05b878a8017 0xb4a02cc0591039) (w 0x171a03ec83303aa 0x21e2021c5c50086 0x29e4b2882b052e 0x15c21184650ef1)) (q (w 0x1c0f2405799b2 0x3be0ac880a81a7 0x3c61a685f111c1 0x4163c08a610be5) (w 0x27604e8379193d 0x2a3a088c0050fed 0x4663c582cf0c36 0x1944532827511ed))))) (q (q (q (q (w 0x4fc01b814482b3 0x4fc0a2806502b7 0x6d600887e080cb 0x1b5431783a116a9) (w 0x61444d81310ba6 0x2064401816b07ce 0x79600887de83ab 0x2c0ea80551041)) (q (w 0x3845ba87f480ab 0x15bc0c141d581aa 0x6dc53c80768307 0x11cc04680af02ea) (w 0x24040c188cf082a 0x6841b581310706 0x21c40586670f3e 0x2360ea80550fce))) (q (q (w 0x73c15980c30311 0x1ad439c80370226 0x102409f81450fea 0x3bc0cb80610126) (w 0x12dc02a81d5011a 0x122426b80ac811b 0x29dc03b8156815b 0xee44a74077882a)) (q (w 0x17fc3f284370392 0x22c03b81bd0a9a 0x240403186e30d96 0x38433387950262) (w 0x1904008818f0fbe 0x21c40640638016 0x1dc04787e280ef 0x14b2031c0ad00c6)))) (q (q (q (w 0x15f420d857b038e 0x327c30f86570d16 0x30c62f82170e92 0xdc13282b30542) (w 0x8bc204813f028a 0x65c04987610e72 0x1de07087f6806f 0x15403180ad006e)) (q (w 0x12143d04037811a 0x1dc043c601101a 0x23403180ad006e 0x200a01bc82100aa) (w 0x2c01b8059004e 0xe540df40279042 0x38a01bc559032e 0xacc2ab8593154e))) (q (q (w 0x1bcc032811300ba 0x1afc35a87430dce 0x5140ad87030dfe 0x65c1138225027e) (w 0x15406a8b7480ab 0x9c05284b7013a 0x27403b805480b3 0x9c0528059096e)) (q (w 0x1760b1800a80b3 0x6043f780e100a9 0x294005805d013a 0x1b6202ac059004e) (w 0x20543d086a50462 0xcfc1cd837505ea 0x5140858119042e 0x15cc3208601027e)))))))) (q (q (q (q (q (q (q (w 0x70c00581970716 0x18403b863f0392 0x19041c5818f032a 0x29401381970d8e) (w 0x200a02cc00b00aa 0x1540528059006e 0xec0e08a00806f 0x181c1ee405581c2)) (q (w 0x186c021c0431756 0xc0008113002a 0x1bc438187430d6a 0x1722000c2270df6) (w 0xe01d8a8f08d2 0x155c30d82b30d66 0x1c0c35886e50002 0x31540a04001844e))) (q (q (w 0xacc0e680031486 0x64c16782d30c36 0x60008225068e 0x1bc438187430085) (w 0x6ec15d40038df6 0x1d043b54015806e 0x171422084070ac2 0x1a4434a86130cae)) (q (w 0xa01dc60906f2 0x164c02a80038336 0x384000c0910002 0x29425b803b002a) (w 0x32200ac027006e 0xa021c4e902ce 0x1b6a001c593044e 0x1bc439f80e701a2)))) (q (q (q (w 0x3542168a0911ba 0xd402187ff0006 0x1f2c2d68071001e 0x2c02f87ef09d2) (w 0xe0058111014a 0x29400181110075 0xec00040038016 0x54001800701c2)) (q (w 0x9c01b80a50016 0x13540fa800e8003 0x135c244863f116e 0xe0dd85bb0fe2) (w 0x29400180e1010d 0xc08888028007 0x63c001850f0016 0x2941c586410002))) (q (q (w 0x60058027006e 0x135c24488b703f9 0x600088208007 0x13a41088089041d) (w 0x26a00ac1a30d42 0x9e53d800f00d6 0x169201bc1ff0371 0xee2ac8d2b17d6)) (q (w 0x4021c2150149 0x14428e88de80ab 0x37432786ad081a 0xe544158579006e) (w 0x32e42b88559042a 0xa9201bc651040e 0x57c20a40518a4a 0xfc32a884101ce))))) (q (q (q (q (w 0xfe0d1853f09d2 0x10c425f810f07bd 0x166205855d0906 0x1fdc02ec0d5007d) (w 0x14a202fc00b000e 0x1c143a2876900b2 0x1c02f8227008a 0x237c4708423016e)) (q (w 0x294406800b0692 0x1e22030c00100aa 0x744445855d0632 0x89c02282d315b2) (w 0x238421180cd0406 0x2032031c34911be 0x154030806300be 0x63202fc001014a))) (q (q (w 0x1860d18131075e 0x1fbc0ee84dd0c7e 0x17c070805d00c7 0x1ff409787f080cb) (w 0x154070806500e3 0x2dc03e406580be 0xbc46882d30b46 0x7e1a4801f008a)) (q (w 0x198c320801500c5 0x17c00f800b0716 0x1c400080a500ca 0x40528055003e) (w 0x200a00ac06500be 0x72405a401f866e 0x149c02282d3016e 0xbe1a480e101be)))) (q (q (q (w 0x15a4030405580c6 0x6d402fc63f09ba 0x400a801f00aa 0x85409787fc803f) (w 0xbc0524055814a 0x5402180550fe2 0x81200fc01f0002 0x1c7405380b10bde)) (q (w 0xb0c0ac80f10062 0xd24011402f8392 0x17402280b48047 0x237c56a80b70846) (w 0x194401780a50692 0x114011402f89d2 0x347c059403199ee 0x6ac09b861d0862))) (q (q (w 0xc423280570126 0x237c56a80b70846 0x15cc32881e50692 0x7c017800b000e) (w 0x292017c001002a 0x1d0402c40318062 0xec2bc810511da 0x15c45f28559006e)) (q (w 0xbc018880d0ca2 0x600a8001003e 0x1eda00ac6cb004d 0x4c409040018002) (w 0x9e0a8880c803f 0x18f40c2811d0321 0x40b5808302f6 0xc60368000805f)))))) (q (q (q (q (q (w 0x156433080db1059 0x47c01e80ba806f 0xdc488403b89ca 0xb2400540378fea) (w 0x1c5406281488087 0x149428e819d023a 0x20c021834911be 0xc40178559006e)) (q (w 0x9c328800102f6 0x60441040278002 0x200c008800b004e 0x3c44a81da804f) (w 0x20c0a780e901ea 0x4092817b09ca 0x2040004027804e 0xd7c4678682805f))) (q (q (w 0x97c3d240318ff6 0x118c2be86a50332 0xc425083b907fa 0x18c423d85510412) (w 0x17dc10d826d0046 0xd403788b710fa 0x3a407a8b03112a 0xf4092800b0c82)) (q (w 0x2cac000863f0076 0x4bc017802701aa 0x127c11087ec8063 0x18c423d8209124e) (w 0x1bc45b821b04da 0x3a407a8b03112a 0x431f803b024a 0xc43ef802f01aa)))) (q (q (q (w 0x153439e4031825e 0x8c31888110412 0xd445b821b04da 0x3d45818147112a) (w 0xec09280b901d2 0x35459580010c7e 0xc43f1802f004e 0x202011c00109ca)) (q (w 0xbe000802309c2 0x3a407a8b5f001d 0x8e0008023005e 0x401184e50025) (w 0x407c803e8027 0x10445880508047 0xacc41d88e91a3e 0x15e41bb81ab0c3a))) (q (q (w 0x320c2ac88df11c2 0x409a85710ca2 0xfa017c349004e 0xc609a80330252) (w 0x1642009c0131005 0x52c42383cb00e6 0x6c407c84f100fe 0x142cd80ca806b)) (q (w 0x409a800b0026 0x227c39a8016806f 0xd0413980390dfe 0x2d4447b821f068e) (w 0x4c00382990276 0x5e01381c90016 0x205c00b80350f49 0x4c002880d006e))))) (q (q (q (q (w 0x5e01180010016 0x5c009802f1019 0x13b416180308047 0x8c00b80270002) (w 0x3b457d8646802f 0x6cc18380f909e2 0x4744c084fc8047 0x8c0ce80f910c6)) (q (w 0x2c00980070002 0x4c00387f7002e 0x1a942ed40018016 0x209a005c0010ae6) (w 0x2a009c001035e 0x40404a400b8c82 0x5e400980150c62 0x2c0460083a917da))) (q (q (w 0x35c2ed856d0342 0xdac1e4854b050a 0x2e410800b0002 0x1ff403380010299) (w 0x208400280030016 0x26425a4003903e 0x35c0d788ab0026 0x35c42080010a96)) (q (w 0xc27780010a96 0x11c3d740039042 0x1074362400b8002 0x5601987b68027) (w 0x62c0f382570055 0x5e000818702d2 0x40b480d703f5 0x35c5ef88028047)))) (q (q (q (w 0x2ac0f440278002 0xdf4063881917ca 0x9c00080030012 0x2032001c0150046) (w 0xc00080d7007e 0x3f43f04003814a 0x4a00ac0010f5e 0x2fc2bd857f0aaa)) (q (w 0x8e00688028027 0x452013c06b0c19 0x408d402b8002 0xc60008152805f) (w 0x35a019c00102c1 0x407940358002 0xe60008106806f 0x75a01ec00102ed))) (q (q (w 0x40d740418002 0x11600081ca8087 0x762023c00101c9 0x405440518002) (w 0x15e00080f680ab 0x78202cc00103bd 0x40f5405d8002 0x18e00081ec80c3)) (q (w 0x28fa032c0011569 0x401040678002 0x1ae00082008043 0x8a2036c0010419) (w 0x4123406f8002 0x1de000824e80e7 0x74a03ec0010271 0x412c407f8002))))))) (q (q (q (q (w 0x21e000827e8103 0xa2a044c00104b5 0x400d408b8002 0x236000828c8037) (w 0x90200ec0010039 0x4063408f8002 0x24e00082528123 0xac204ac001055d)) (q (w 0x40b940998002 0x27600081548137 0x3fa026c0010099 0x411940a78002) (w 0x2b6000817c8153 0x592034c00100d1 0x400440af8002 0x2c600081688013))) (q (q (w 0xa4a059c0010205 0x412e40b58002 0x2e600081fa816f 0x3aa05dc00101f5) (w 0x403c40c38002 0x316000811680f3 0x572025c0010095 0x411140c78002)) (q (w 0xd0c1a582968003 0x2f605e882b10f2 0x1fda03ec05b00f9 0x5fc02a40038006) (w 0x2e406280808193 0x1c00540cb8162 0x4f400b80808017 0xc065800b103e)))) (q (q (q (w 0x2c405c80b7015a 0xdd406482f08017 0xcfc09f810b0732 0x2c405c80d5016e) (w 0x2e052800b0012 0x246200bc09d1635 0x14c38b40138026 0x1a943db809b0076)) (q (w 0x24431f838b0262 0x28201dc8210016 0x71a029c0c70aa2 0x73c35985210902) (w 0x1f2056c73901b2 0x212c37f80ad0dce 0xc005859b052a 0x9340568ce280fb))) (q (w 0xe7410e821900b6 0xddc22481f300fa 0x1b1c01e859b06ea 0x2c0048003157e) (w 0x1f40fc80ac816f 0xc005859b1096 0xfb 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,135254360178841),(1,1876052),(2,139102516093015),(3,8120885333),(4,532513),(5,1876008),(6,8322211925),(8,193),(9,37783433318924442065535008),(10,117653516058648),(11,16711983319),(12,117658012811350),(13,16980050054),(14,139104932888789),(15,15101255884),(16,1026874047126118425),(17,14362312789),(18,2535603287145963891630405574819872),(19,9799082121),(20,936843840987472007),(21,101167016476820),(22,14429913241),(23,12349448325),(24,103366442500244),(25,103366442385556),(26,1745045),(27,14295408787),(28,14295408773),(29,74961850433817290159431704),(30,179),(31,15101239444),(32,1315106069726666756),(33,2072765),(34,16711647396),(35,16711663766),(36,16711852072),(37,117108257103912),(38,1253525),(39,37480279499791652702765088),(40,16980050053),(41,9335083922378791723103),(42,1548462),(43,16711647365),(44,101167016550548),(46,135252279681174),(47,1843415),(48,1761473),(49,1761427),(50,283754817158217746),(51,558479892791279660),(52,15503401095),(53,16711663751),(54,15369437357),(55,125906430869637),(56,123151745466452),(57,15369183365),(58,1040415632871055400),(59,2072729),(60,16979959848),(61,14430150809),(62,4644926844203174779040609002004484),(63,135252279476372),(64,1220742),(65,10268778536),(66,37783027504065619404734508),(67,101166748041369),(68,12617973907),(69,16980050067),(70,17181909208),(71,1062975421309100165),(72,1892581),(73,563000535251673134),(74,14295531673),(75,436900846740611104),(76,116008745615508),(77,1515673),(78,2039993),(80,122057334636689),(81,1842040971433844782),(82,64),(83,14295441557),(84,990895282853126277),(85,68723839295520),(87,11074052136),(88,1515560),(89,11611185192),(90,135254360055961),(91,8449577113009535836185),(93,846777895284154408),(94,563006032876912686),(95,67076719501344),(96,9298276029015457726504),(97,135252279500947),(98,14429511720),(103,563003284970283025),(105,684615321202122776),(108,1824004580007124998),(130,14610370801614107295820),(132,689131016531509288),(145,65289927079801733627674770),(151,1761493),(153,53882311630898),(157,436884902009708561),(182,66800826099900788803485832),(183,16711622696),(184,12953526312),(189,12416393256),(191,11745419304),(211,2039961),(212,6789122479188067025028),(214,1026915284114505769),(227,97926681120450758465191940),(231,14942277077601376845828),(241,855785093330927656),(248,136905708208168),(251,37783433305411993580609561),(260,118209446797447),(261,2535603287145816317677815898406944),(277,309521885748574968614087933996),(278,68727664771117),(283,1107986675081248918),(284,3726679202636424126496),(285,6308765755),(293,9298113859840010592280),(309,391835709717291015),(311,6308634671),(323,7382720599),(355,216195324518277127),(392,463926289976598566),(408,563017030409134125),(424,15101305038),(430,1139536064413335652),(446,562985690569449504),(447,68726255534125),(458,51682885181459),(469,101553347939368098071150657),(518,224306412503116),(525,53332622811168),(541,4095636594410358423596),(555,1117010369560707136),(556,16643711061),(579,563003285440143392),(604,1013431976714764433),(606,9076694401757962453124),(613,999917878962077846),(679,118209849327769),(696,68725987008559),(700,563017030140936269),(722,53332153065504),(732,122406875367138913148878854),(854,218254266122244),(857,222652312633348),(867,35737282355232),(869,14631444625),(875,1564844),(883,3252517),(895,217707194990636),(897,222105241501740),(915,3726535061606871801861),(922,3252549),(935,14966300734),(940,3318097),(1045,8389378110),(1047,1139515171947372722),(1059,10268893316),(1079,8389509214),(1098,118210855846020),(1124,6510305342),(1135,8389361724),(1152,16980336855),(1156,55531042119757),(1230,563003286044188704),(1276,79169199677481),(1306,91812442480676),(1320,53332421550112),(1327,222657614962764),(1349,563003285440167968),(1358,405368501919383568),(1375,382828510462550021),(1376,68726255427661),(1413,1237124),(1448,436884902143926289),(1474,968378385436033174),(1478,292768063391211537),(1504,1013431976379072665),(1541,436899747228819481),(1544,563017030140862524),(1550,463893304023654407),(1582,122060287959187),(1598,120960574496901),(1601,68725987008574),(1615,436884902143983641),(1649,222105711403052),(1658,115458788458643)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2678442 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (w 0x27e403e80530475 0x1b1c05b8c9f051e 0x4c40048003157e 0x2034410803b0016) (w 0x90a01dc0911032 0x18c0078209105e 0x23c44a4053807a 0x132c62e85f90c5a)) (q (w 0x18fc26e801f099a 0xec41085690262 0x19442918012803f 0x26c026807e8027) (w 0x166c09880130f62 0x24001837d0c7e 0x149c0e340138016 0x36435981cf0902))) (q (q (w 0x166c4058c1d0077 0x267203ec00b0122 0x10403e848714be 0x1b9c39a8013157e) (w 0x2ac36386ff0e06 0xc004859b06fa 0x12f45e040138016 0x18fc01e80730136)) (q (w 0x406183750e9e 0x4c3db863f0136 0xee2cd803a8027 0x3074163838d0179) (w 0x10439a87030076 0x8ac55f86ff0dce 0x2ac1be86510b36 0x2400180130d8e)))) (q (q (q (w 0x1b5a005c01f0016 0x2a009c04700da 0x274009400b802e 0x116400588028027) (w 0x1bc00740038006 0xf4009812d024e 0x14a001c003013a 0x1fa2005c0430dae)) (q (w 0x522001c0110006 0x2ec00740138212 0x26c0598086802f 0x153a00fc63f016a) (w 0x7c5a88797034a 0x26c00083750dae 0x20401940018c7e 0xdd41cc80b3067e))) (q (q (w 0x31402e82f5046e 0x43d680210162 0x2401e8131025e 0xaa000c0030c7e) (w 0x200a00fc039015e 0x4ac03f40018002 0x31400f800f006e 0x7e31f803d0162)) (q (w 0x1eaa000c00100e1 0x1f8403d801f0042 0xc00087df0fc6 0x18c02681228003) (w 0x7e0ce84e5023e 0x19a015c5210471 0x15400b40338492 0x2d4026809919ea))))) (q (q (q (q (w 0x2c431f87b7024a 0x9bc0194017818a 0xe6c1cc823b1056 0xf409882f506ea) (w 0x28d2019c0090c7e 0xdd40338b85038a 0xf414c8b510276 0xa6014800e806f)) (q (w 0x1e3c0cf80a90016 0x1ecc0218063006e 0x1464291824b08c6 0x8ec2bd857d0136) (w 0x1b1c09884970066 0xda005c0030012 0x243638b5106ee 0x28436580288067))) (q (q (w 0xcc3c7819f0152 0x10c3d980631202 0x1464291882100ee 0x1eca014c0030262) (w 0x19c200fc003003e 0x2a7201bc6510146 0x242420680370066 0x156c014857f003e)) (q (w 0x1b1c098800b0aa2 0x2e00b800914a2 0xbd4007802f0dad 0x18fc01e813100c6) (w 0x5e01080c50162 0x203400180010016 0x26c01687aa8017 0x2c3f180170f56)))) (q (q (q (w 0x211c009400b8006 0x5ec021808b0176 0x2ec0d44013809a 0x1944608833f0106) (w 0x1340ce80131042 0x82a009c7af02f6 0x29443288523045a 0x7e03b8820802f)) (q (w 0x4c363802b002e 0x1ff400487ff0f5e 0x1b5c0f140138006 0x5e03c80510036) (w 0x33c54e401b8162 0x19445608a8b017e 0x4c010801b1042 0x1ffc3fe800914a2))) (q (q (w 0xc000800b0fc2 0x2e0b880c08003 0x2a009c0610001 0x1ff41c580150042) (w 0x6c00180130002 0x4c00a87fd0042 0x600180010716 0x2cc58586d7008d)) (q (w 0xbca005c04500ae 0x2c02a817f0712 0x40b7803d0c72 0x6401087ae8017) (w 0x4c3fe800b0c82 0x34a000c0030002 0x1ee2005c82100ee 0x4410800b00ee)))))) (q (q (q (q (q (w 0x2143ac83aa8017 0x181c1bf857919c6 0x164c415886f06ee 0xc40a86510ab2) (w 0x12c061800e8027 0x5ec40c80690c7a 0x156404b87f4801f 0x3c2ac800900ea)) (q (w 0x2c3f480130f6e 0x5c410400b8002 0x15640fb400f8162 0x2c3f486510002) (w 0x74410400b801e 0x1fdc024800a801f 0x4e00084b70046 0x148c2ac80090af5))) (q (q (w 0x320c00040158fee 0x5fc02a8030802f 0xdd403582f30102 0x18e401e816f002e) (w 0x207a005c00b0026 0x164108001000a 0x12fc2e1831100c9 0x120c46482870266)) (q (w 0x1ab2009c5930ab2 0x4c082843b0e4e 0x106c0278657050e 0xe5460586c70b4a) (w 0x7c3d6819704d6 0x20841ae87df0476 0x156425b800d000a 0x1600180010016)))) (q (q (q (w 0x15e42b8837d0049 0x24009c5590ca2 0x31f40d640178002 0xf404d809500b2) (w 0x21bc13b80930a32 0x5c3d580a71056 0x14000800b0ab2 0x4c00040198006)) (q (w 0x2c00c87e9032e 0x5c22b4013800a 0x425b80050026 0xc00740058016) (w 0x1a8c046400b800a 0x2c002866309de 0x12dc01187f6800b 0x1fa40008005002a))) (q (q (w 0xfa000c80d0022 0xc40a4005806a 0x402f88028007 0x1600280008017) (w 0x16e2007c82b0019 0x362008c10f021a 0x440a1813f00b6 0x34328833119c6)) (q (w 0x1fda001c0030016 0x2c40f8007000a 0x5b2008c1a7000f 0xcfc0448031004e) (w 0x14641a888df013e 0x1e842a884770972 0x7c40018b8d001e 0x2404e803d09ea))))) (q (w 0x40d180070c72 0x2c00287f7001a 0x5280110f6e 0x0) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1.H1 := by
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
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
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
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
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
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
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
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
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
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
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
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
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h14 h15 h28 h44 h52 h56 h58 h59 h63 h64 h78 h79 h91 h100 h120 h122 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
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
  have u17 := (R (R Z4009 u56 56) u120 120)
  have u81 := (R (R Z4010 u56 56) u120 120)
  have u33 := (R (R Z4095 u56 56) u120 120)
  have u97 := (R (R Z4096 u56 56) u120 120)
  have u53 := (R (R Z4154 u56 56) u120 120)
  have u117 := (R (R Z4155 u56 56) u120 120)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u131 := (R Z3340 u205 205)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2678442 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4126,(R u1 Z3 1),(R u1 Z3 1)⟩,Z968,(R u100 Z1868 100),(R (R Z2802 u117 117) u120 120)⟩,⟨(R u100 Z186 100),(R u85 Z1166 85),(R u57 Z2074 57),(R Z3207 u122 122)⟩,⟨(R u78 Z502 78),(R u91 Z1423 91),(R u37 Z2281 37),Z3522⟩,⟨(R u79 Z766 79),(R u91 Z1584 91),Z2470,Z3821⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4163 u56 56) u120 120),(R u65 Z62 65),(R u65 Z62 65)⟩,Z1021,(R u37 Z1911 37),(R u121 Z2935 121)⟩,⟨(R u79 Z343 79),Z1216,(R (R (R Z2141 u44 44) u58 58) u170 170),(R (R Z3312 u120 120) u127 127)⟩,⟨(R u91 Z546 91),Z1446,Z2340,Z3604⟩,⟨(R u79 (R u78 Z806 78) 79),Z1641,Z2551,(R (R Z3914 u56 56) u120 120)⟩⟩,⟨⟨(R u1 Z103 1),(R u85 Z1066 85),(R u37 Z1969 37),Z3052⟩,⟨(R u1 Z420 1),(R u121 (R u91 Z1277 91) 121),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3359⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),Z1501,Z2369,Z3645⟩,⟨Z883,(R (R Z1735 u33 33) u36 36),Z2610,Z4023⟩⟩,⟨⟨Z158,(R u85 Z1109 85),Z2009,(R (R Z3155 u117 117) u127 127)⟩,⟨Z475,(R Z1339 u122 122),Z2256,Z3449⟩,⟨(R u79 Z656 79),Z1537,(R Z2404 u15 15),Z3743⟩,⟨Z924,(R u100 Z1796 100),(R u100 Z2683 100),Z4069⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4133,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u91 Z979 91),(R u37 Z1875 37),(R u63 Z2824 63)⟩,⟨(R u78 Z284 78),(R u85 Z1170 85),(R u121 Z2093 121),(R u63 Z3226 63)⟩,⟨Z509,(R u91 Z1427 91),(R Z2299 u173 173),Z3546⟩,⟨(R u79 Z773 79),(R u91 (R u79 Z1596 79) 91),Z2484,Z3854⟩⟩,⟨⟨(R u65 Z67 65),Z1036,(R u101 Z1933 101),(R u121 Z2940 121)⟩,⟨Z353,Z1225,Z2154,Z3318⟩,⟨(R u79 Z551 79),(R u21 Z1458 21),(R Z2351 u14 14),Z3610⟩,⟨(R u79 Z810 79),Z1650,(R (R (R Z2565 u52 52) u58 58) u178 178),Z3923⟩⟩,⟨⟨(R u65 Z117 65),(R u21 Z1078 21),(R u37 Z1974 37),(R Z3101 u122 122)⟩,⟨(R u65 Z437 65),Z1296,Z2217,Z3413⟩,⟨Z612,Z1513,(R u78 Z2373 78),Z3663⟩,⟨Z898,(R u100 Z1752 100),(R (R (R Z2618 u52 52) u59 59) u179 179),Z4031⟩⟩,⟨⟨Z173,Z1128,(R (R Z2034 u36 36) u56 56),Z3168⟩,⟨(R u78 Z486 78),(R u91 Z1373 91),(R u100 Z2260 100),Z3493⟩,⟨(R u78 Z705 78),Z1541,(R u79 Z2415 79),Z3749⟩,⟨Z928,(R u100 Z1800 100),(R u100 Z2693 100),(R (R Z4075 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4139,Z35,Z35⟩,Z989,(R u101 Z1891 101),(R (R (R Z2856 u117 117) u120 120) u127 127)⟩,⟨(R u78 Z291 78),Z1187,(R u121 Z2106 121),(R (R (R u63 (R Z3233 u59 59) 63) u64 64) u191 191)⟩,⟨(R (R Z533 u15 15) u27 27),Z1431,(R u101 Z2316 101),Z3555⟩,⟨Z777,Z1614,Z2488,Z3900⟩⟩,⟨⟨(R u65 Z71 65),Z1040,(R u101 Z1938 101),(R u121 Z2944 121)⟩,⟨Z402,(R u57 Z1242 57),(R Z2167 u122 122),Z3323⟩,⟨(R u91 (R u79 Z557 79) 91),(R Z1470 u157 157),Z2358,Z3632⟩,⟨(R u78 Z814 78),Z1655,(R Z2588 u122 122),Z3931⟩⟩,⟨⟨(R u65 Z129 65),(R u21 Z1085 21),(R u101 Z1987 101),(R u63 (R u57 Z3106 57) 63)⟩,⟨(R u65 Z450 65),(R (R (R Z1312 u28 28) u58 58) u154 154),Z2221,Z3420⟩,⟨Z616,(R Z1524 u14 14),Z2382,Z3670⟩,⟨Z903,Z1757,Z2644,Z4040⟩⟩,⟨⟨(R u100 Z177 100),(R u21 Z1133 21),(R u100 Z2048 100),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R u78 Z492 78),(R u91 Z1388 91),(R u100 Z2264 100),Z3500⟩,⟨(R u78 Z719 78),(R u78 Z1545 78),(R Z2429 u127 127),Z3773⟩,⟨(R Z934 u81 81),(R u100 Z1845 100),Z2771,Z4115⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R (R Z4150 u56 56) u120 120),(R u1 Z42 1),(R u1 Z42 1)⟩,(R (R (R Z1011 u28 28) u52 52) u148 148),(R u37 Z1906 37),(R u57 Z2926 57)⟩,⟨Z332,Z1199,Z2124,Z3303⟩,⟨Z542,Z1437,Z2329,Z3598⟩,⟨Z797,(R (R (R Z1629 u28 28) u64 64) u160 160),(R (R (R Z2537 u81 81) u97 97) u117 117),Z3908⟩⟩,⟨⟨(R u1 Z91 1),(R u21 Z1050 21),Z1958,(R u121 (R u91 Z3029 91) 121)⟩,⟨Z406,(R u121 (R u91 Z1265 91) 121),Z2181,Z3328⟩,⟨Z567,(R u85 Z1490 85),(R u78 Z2365 78),Z3639⟩,⟨(R u78 Z818 78),Z1712,(R Z2593 u122 122),Z3937⟩⟩,⟨⟨Z146,(R u85 Z1105 85),(R u101 Z1997 101),(R u63 (R u57 Z3118 57) 63)⟩,⟨Z463,Z1328,Z2252,Z3428⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),Z1530,(R u63 Z2388 63),Z3694⟩,⟨Z920,Z1782,(R u100 Z2676 100),(R (R Z4046 u56 56) u120 120)⟩⟩,⟨⟨Z181,(R u85 Z1156 85),(R Z2061 u120 120),Z3198⟩,⟨(R u78 Z498 78),(R u91 Z1392 91),Z2268,Z3506⟩,⟨(R u78 Z723 78),(R u63 Z1562 63),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3816⟩,⟨Z946,(R u100 Z1858 100),Z2796,Z4121⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4129 u56 56) u120 120),(R u1 Z5 1),(R u1 Z5 1)⟩,(R u91 Z970 91),(R u100 Z1869 100),(R (R Z2803 u117 117) u120 120)⟩,⟨(R u100 Z187 100),(R u85 Z1167 85),(R u57 Z2076 57),(R Z3209 u122 122)⟩,⟨(R u78 Z503 78),(R u91 Z1424 91),(R u37 Z2284 37),Z3524⟩,⟨(R u79 Z768 79),(R u91 (R u79 Z1585 79) 91),Z2480,Z3823⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4165,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1022,(R u37 Z1913 37),(R u121 Z2937 121)⟩,⟨(R u79 Z344 79),Z1219,(R (R (R Z2143 u44 44) u58 58) u170 170),(R (R Z3314 u120 120) u127 127)⟩,⟨Z547,Z1447,Z2341,Z3606⟩,⟨(R u79 (R u78 Z807 78) 79),Z1642,Z2560,Z3915⟩⟩,⟨⟨(R u1 Z104 1),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u37 Z1970 37),Z3097⟩,⟨(R u1 Z421 1),Z1288,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3372⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),Z1504,(R u78 Z2370 78),Z3649⟩,⟨Z894,(R u100 Z1749 100),Z2613,Z4024⟩⟩,⟨⟨(R Z163 u36 36),(R u85 Z1110 85),Z2011,Z3158⟩,⟨Z479,(R Z1340 u122 122),(R u100 Z2257 100),Z3475⟩,⟨(R u78 Z700 78),(R u78 Z1538 78),Z2409,Z3745⟩,⟨Z925,(R u100 Z1797 100),(R u100 Z2687 100),Z4070⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4134,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u91 Z980 91),(R u37 Z1879 37),(R (R Z2829 u53 53) u56 56)⟩,⟨(R u78 Z287 78),(R u85 Z1171 85),(R u121 Z2096 121),(R u63 Z3227 63)⟩,⟨Z512,(R u91 Z1428 91),(R u101 Z2304 101),Z3548⟩,⟨(R u79 Z774 79),Z1606,Z2485,Z3866⟩⟩,⟨⟨(R u65 Z68 65),Z1037,(R u101 Z1934 101),(R u121 Z2941 121)⟩,⟨(R Z375 u136 136),(R Z1230 u120 120),Z2158,Z3319⟩,⟨(R u91 Z554 91),(R u21 Z1461 21),(R Z2353 u14 14),Z3611⟩,⟨(R u79 Z811 79),Z1651,(R (R (R Z2567 u52 52) u58 58) u178 178),Z3925⟩⟩,⟨⟨(R u65 Z118 65),(R u21 Z1080 21),(R Z1983 u167 167),(R Z3102 u122 122)⟩,⟨(R u65 Z441 65),Z1305,Z2218,Z3415⟩,⟨Z613,Z1515,(R u78 Z2374 78),Z3665⟩,⟨Z899,(R u100 Z1753 100),Z2639,Z4032⟩⟩,⟨⟨(R u100 Z174 100),Z1129,(R u100 Z2042 100),Z3178⟩,⟨Z488,(R u91 Z1375 91),Z2261,Z3495⟩,⟨(R u78 Z706 78),(R u78 Z1542 78),(R u79 Z2417 79),Z3753⟩,⟨Z929,(R u100 Z1801 100),(R Z2695 u120 120),Z4076⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4141,(R u1 Z37 1),(R u1 Z37 1)⟩,Z990,(R u101 Z1895 101),(R u57 Z2923 57)⟩,⟨(R u78 Z293 78),Z1188,(R u121 Z2109 121),(R (R (R u63 (R Z3234 u59 59) 63) u64 64) u191 191)⟩,⟨(R (R Z538 u15 15) u27 27),Z1432,(R u101 Z2317 101),Z3557⟩,⟨Z794,Z1620,(R u57 Z2490 57),Z3901⟩⟩,⟨⟨Z87,Z1041,(R u101 Z1939 101),(R (R u121 Z2945 121) u122 122)⟩,⟨Z403,(R u57 Z1245 57),(R Z2168 u122 122),Z3325⟩,⟨(R u91 Z558 91),(R u85 Z1475 85),(R u78 Z2359 78),Z3633⟩,⟨(R u78 Z815 78),Z1656,(R Z2589 u122 122),Z3932⟩⟩,⟨⟨(R u65 Z130 65),(R Z1102 u150 150),(R u101 Z1988 101),(R u57 Z3111 57)⟩,⟨Z455,(R (R (R Z1314 u28 28) u58 58) u154 154),Z2222,Z3424⟩,⟨Z617,(R Z1525 u14 14),Z2383,Z3690⟩,⟨(R Z904 u17 17),Z1758,Z2645,Z4041⟩⟩,⟨⟨Z178,(R u21 Z1140 21),(R u100 Z2050 100),(R (R Z3183 u58 58) u190 190)⟩,⟨Z495,(R u91 Z1389 91),Z2265,Z3501⟩,⟨(R u78 Z720 78),(R u78 Z1546 78),Z2435,Z3774⟩,⟨Z936,(R u100 Z1846 100),(R (R Z2774 u53 53) u56 56),Z4116⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4151,(R u1 Z43 1),(R u1 Z43 1)⟩,(R (R (R Z1013 u28 28) u52 52) u148 148),(R u37 Z1907 37),(R u57 Z2927 57)⟩,⟨Z333,(R Z1206 u56 56),Z2135,Z3306⟩,⟨(R u79 Z543 79),Z1438,Z2330,Z3601⟩,⟨(R (R Z801 u14 14) u15 15),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2541,Z3909⟩⟩,⟨⟨(R u1 Z92 1),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u37 Z1959 37),(R u121 Z3039 121)⟩,⟨(R u1 Z408 1),(R u121 Z1268 121),Z2185,Z3351⟩,⟨Z570,(R u85 Z1493 85),Z2366,Z3641⟩,⟨(R u78 Z819 78),Z1729,Z2594,Z3938⟩⟩,⟨⟨Z149,(R u85 Z1106 85),(R u101 Z1998 101),(R u121 Z3137 121)⟩,⟨Z469,(R Z1336 u122 122),Z2253,Z3430⟩,⟨(R u79 (R u78 Z645 78) 79),(R u78 Z1532 78),(R u63 Z2390 63),Z3696⟩,⟨Z921,Z1785,Z2677,Z4047⟩⟩,⟨⟨(R u100 Z182 100),(R u85 Z1157 85),Z2064,Z3204⟩,⟨Z499,(R u91 Z1393 91),(R u100 Z2269 100),Z3517⟩,⟨(R u79 Z761 79),(R (R Z1574 u15 15) u27 27),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3817⟩,⟨(R (R Z957 u17 17) u27 27),(R u100 Z1865 100),Z2797,Z4122⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4130,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u91 Z971 91),(R u100 Z1870 100),Z2806⟩,⟨Z188,(R u85 Z1168 85),(R u57 Z2080 57),(R Z3210 u122 122)⟩,⟨(R u78 Z504 78),(R u91 Z1425 91),(R u37 Z2287 37),Z3525⟩,⟨(R u79 Z771 79),(R u79 Z1587 79),Z2482,Z3824⟩⟩,⟨⟨(R u65 Z64 65),Z1023,(R u37 Z1914 37),(R u121 Z2938 121)⟩,⟨(R u79 Z346 79),Z1220,Z2150,(R (R Z3315 u120 120) u127 127)⟩,⟨(R u91 Z548 91),(R u21 Z1449 21),Z2343,Z3608⟩,⟨(R u79 Z808 79),Z1643,(R (R (R Z2562 u52 52) u58 58) u178 178),Z3916⟩⟩,⟨⟨(R Z113 u131 131),Z1076,(R u37 Z1971 37),(R Z3099 u122 122)⟩,⟨(R Z429 u137 137),Z1293,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3376⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),Z1507,(R u78 Z2371 78),Z3651⟩,⟨Z896,(R u100 Z1750 100),(R (R (R Z2615 u52 52) u59 59) u179 179),Z4025⟩⟩,⟨⟨(R Z164 u36 36),(R u85 Z1111 85),Z2020,Z3166⟩,⟨(R Z480 u14 14),(R u91 Z1369 91),(R u100 Z2258 100),Z3488⟩,⟨(R u78 Z701 78),Z1539,(R u79 Z2412 79),Z3746⟩,⟨Z926,(R u100 Z1798 100),Z2688,Z4071⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4137 u56 56) u120 120),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u91 Z982 91),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2851⟩,⟨(R u78 Z288 78),Z1180,(R u121 Z2100 121),(R u63 Z3231 63)⟩,⟨Z516,(R u91 Z1429 91),(R u101 Z2310 101),Z3551⟩,⟨(R u79 Z775 79),Z1608,Z2486,Z3868⟩⟩,⟨⟨(R u65 Z69 65),Z1038,(R u101 Z1936 101),(R u121 Z2942 121)⟩,⟨Z400,(R Z1231 u120 120),(R Z2164 u122 122),Z3321⟩,⟨(R u91 (R u79 Z555 79) 91),(R u21 Z1462 21),(R Z2354 u14 14),Z3612⟩,⟨(R u79 Z812 79),Z1653,Z2579,Z3929⟩⟩,⟨⟨(R u65 Z126 65),(R u21 Z1081 21),(R u101 Z1985 101),(R Z3104 u122 122)⟩,⟨(R u65 Z446 65),(R (R (R Z1310 u28 28) u58 58) u154 154),Z2219,Z3417⟩,⟨Z614,Z1518,(R u78 Z2375 78),Z3666⟩,⟨Z900,(R u100 Z1754 100),Z2641,Z4035⟩⟩,⟨⟨Z175,(R u21 Z1130 21),(R u100 Z2044 100),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z489,(R u91 Z1381 91),Z2262,Z3496⟩,⟨(R u78 Z715 78),(R u78 Z1543 78),(R u79 Z2421 79),Z3756⟩,⟨(R Z930 u81 81),Z1811,Z2753,Z4077⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z4144 u56 56) u120 120),(R u1 Z38 1),(R u1 Z38 1)⟩,Z992,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u57 Z2924 57)⟩,⟨(R Z296 u69 69),Z1193,(R Z2112 u97 97),(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191)⟩,⟨(R u79 Z539 79),Z1433,(R u101 Z2320 101),Z3560⟩,⟨Z795,(R (R Z1627 u28 28) u160 160),(R (R (R Z2511 u17 17) u33 33) u53 53),Z3903⟩⟩,⟨⟨Z88,(R u21 Z1044 21),(R u101 Z1941 101),(R u121 Z3027 121)⟩,⟨Z404,(R u57 Z1254 57),(R Z2169 u122 122),Z3326⟩,⟨Z565,(R u85 Z1482 85),Z2361,Z3635⟩,⟨(R u78 Z816 78),Z1657,(R Z2591 u122 122),Z3933⟩⟩,⟨⟨Z139,(R u85 Z1103 85),(R u101 Z1995 101),(R u57 Z3112 57)⟩,⟨Z459,Z1319,Z2250,Z3425⟩,⟨Z618,Z1527,(R u63 Z2385 63),Z3691⟩,⟨(R Z906 u17 17),(R Z1763 u97 97),Z2646,Z4042⟩⟩,⟨⟨Z179,(R u21 Z1142 21),Z2052,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R u78 Z496 78),(R u91 Z1390 91),(R u100 Z2266 100),Z3503⟩,⟨(R u78 Z721 78),Z1553,Z2437,Z3810⟩,⟨Z942,(R u100 Z1849 100),(R (R Z2776 u53 53) u56 56),Z4117⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4152,(R u1 Z44 1),(R u1 Z44 1)⟩,(R (R (R Z1014 u28 28) u52 52) u148 148),(R u37 Z1908 37),(R u57 Z2928 57)⟩,⟨(R u79 Z334 79),Z1213,(R (R (R Z2138 u44 44) u58 58) u170 170),Z3309⟩,⟨(R u91 (R u79 Z544 79) 91),Z1439,Z2332,Z3602⟩,⟨(R u79 (R u78 Z804 78) 79),(R (R (R Z1632 u28 28) u64 64) u160 160),Z2547,Z3910⟩⟩,⟨⟨(R u1 Z99 1),(R u85 Z1060 85),(R u37 Z1960 37),(R u121 (R u91 Z3040 91) 121)⟩,⟨(R u1 Z414 1),(R u121 Z1271 121),Z2188,Z3352⟩,⟨Z576,Z1496,Z2367,Z3642⟩,⟨Z822,Z1732,Z2606,Z4017⟩⟩,⟨⟨Z152,(R u85 Z1107 85),(R u101 Z1999 101),(R u121 Z3138 121)⟩,⟨Z473,(R Z1337 u122 122),(R u100 Z2254 100),Z3443⟩,⟨(R u79 (R u78 Z647 78) 79),Z1533,(R u63 Z2394 63),Z3697⟩,⟨Z922,(R (R Z1787 u33 33) u36 36),(R u100 Z2681 100),Z4048⟩⟩,⟨⟨(R u100 Z183 100),(R u85 Z1158 85),(R u57 Z2067 57),(R Z3205 u122 122)⟩,⟨Z500,(R u91 Z1421 91),Z2272,Z3519⟩,⟨(R u79 Z762 79),(R u91 Z1580 91),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3818⟩,⟨(R (R Z962 u17 17) u27 27),(R u100 Z1866 100),Z2798,Z4124⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z4131,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,Z972,(R u37 Z1873 37),(R u63 Z2823 63)⟩,⟨(R (R Z272 u5 5) u14 14),(R u85 Z1169 85),(R Z2086 u33 33),(R u63 Z3225 63)⟩,⟨Z505,(R u91 Z1426 91),(R u37 Z2290 37),Z3545⟩,⟨(R u79 Z772 79),(R u91 (R u79 Z1591 79) 91),Z2483,Z3825⟩⟩,⟨⟨(R u65 Z65 65),Z1031,(R u101 Z1932 101),(R u121 Z2939 121)⟩,⟨(R Z349 u69 69),Z1222,Z2152,Z3317⟩,⟨(R u91 (R u79 Z550 79) 91),(R u21 Z1452 21),Z2346,Z3609⟩,⟨(R u79 Z809 79),Z1647,(R (R (R Z2563 u52 52) u58 58) u178 178),Z3922⟩⟩,⟨⟨(R u65 Z116 65),(R u21 Z1077 21),(R u37 Z1972 37),(R Z3100 u122 122)⟩,⟨(R u65 Z434 65),Z1294,Z2205,Z3412⟩,⟨Z605,Z1511,Z2372,Z3661⟩,⟨Z897,(R u100 Z1751 100),(R (R (R Z2616 u52 52) u59 59) u179 179),(R (R Z4030 u56 56) u120 120)⟩⟩,⟨⟨Z172,(R u85 Z1112 85),Z2026,Z3167⟩,⟨(R Z484 u14 14),(R u91 Z1372 91),Z2259,Z3491⟩,⟨(R u78 Z702 78),(R u78 Z1540 78),Z2413,Z3747⟩,⟨Z927,(R u100 Z1799 100),(R u100 Z2689 100),Z4072⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z4138,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,(R Z985 u81 81),(R u101 Z1889 101),(R (R (R Z2853 u117 117) u120 120) u127 127)⟩,⟨(R u78 Z290 78),Z1182,(R u121 Z2102 121),(R (R (R u63 (R Z3232 u59 59) 63) u64 64) u191 191)⟩,⟨Z521,(R u91 Z1430 91),(R u101 Z2311 101),Z3553⟩,⟨(R u79 Z776 79),Z1609,Z2487,Z3895⟩⟩,⟨⟨(R u65 Z70 65),Z1039,(R u101 Z1937 101),(R u121 Z2943 121)⟩,⟨Z401,Z1235,(R Z2166 u122 122),Z3322⟩,⟨(R u79 Z556 79),(R u21 Z1464 21),Z2356,Z3613⟩,⟨(R u79 Z813 79),Z1654,Z2586,Z3930⟩⟩,⟨⟨(R u65 Z128 65),(R u21 Z1083 21),(R u101 Z1986 101),Z3105⟩,⟨(R u65 Z447 65),(R (R (R Z1311 u28 28) u58 58) u154 154),Z2220,Z3418⟩,⟨Z615,(R Z1521 u14 14),Z2376,Z3668⟩,⟨Z901,Z1755,Z2642,Z4039⟩⟩,⟨⟨(R u100 Z176 100),(R u21 Z1131 21),Z2046,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R u78 Z491 78),(R u91 Z1385 91),(R u100 Z2263 100),Z3498⟩,⟨(R u78 Z718 78),Z1544,(R u79 Z2426 79),Z3765⟩,⟨(R Z932 u81 81),(R Z1817 u97 97),Z2770,Z4114⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4146,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1001,Z1905,(R u57 Z2925 57)⟩,⟨(R u79 Z331 79),Z1194,Z2117,Z3302⟩,⟨(R u91 Z541 91),Z1434,Z2325,Z3561⟩,⟨Z796,(R (R (R Z1628 u28 28) u64 64) u160 160),(R u121 Z2516 121),Z3907⟩⟩,⟨⟨(R u1 Z90 1),(R u21 Z1046 21),Z1957,(R u121 Z3028 121)⟩,⟨Z405,(R (R Z1256 u17 17) u27 27),Z2170,Z3327⟩,⟨Z566,(R u85 Z1488 85),(R u78 Z2362 78),Z3637⟩,⟨(R u78 Z817 78),Z1658,(R Z2592 u122 122),(R (R Z3936 u56 56) u120 120)⟩⟩,⟨⟨Z141,(R u85 Z1104 85),(R u101 Z1996 101),(R u63 (R u57 Z3117 57) 63)⟩,⟨Z462,Z1325,(R u100 Z2251 100),Z3427⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R u78 Z1529 78),Z2387,Z3692⟩,⟨(R Z908 u17 17),Z1765,Z2675,Z4043⟩⟩,⟨⟨(R u100 Z180 100),(R u21 Z1144 21),(R u100 Z2055 100),Z3186⟩,⟨(R u78 Z497 78),(R u91 Z1391 91),(R u100 Z2267 100),Z3505⟩,⟨(R u78 Z722 78),(R u63 Z1557 63),Z2439,Z3811⟩,⟨Z943,(R u100 Z1853 100),(R (R Z2777 u53 53) u56 56),(R (R Z4120 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R (R Z4162 u56 56) u120 120),(R u1 Z45 1),(R u1 Z45 1)⟩,(R (R (R Z1015 u28 28) u52 52) u148 148),(R u37 Z1910 37),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨(R u79 Z335 79),Z1214,(R (R (R Z2140 u44 44) u58 58) u170 170),(R (R Z3311 u120 120) u127 127)⟩,⟨(R u79 Z545 79),Z1440,Z2335,Z3603⟩,⟨(R u79 (R u78 Z805 78) 79),Z1640,Z2548,Z3911⟩⟩,⟨⟨(R u1 Z102 1),(R u85 Z1062 85),(R u37 Z1961 37),(R u121 (R u91 Z3041 91) 121)⟩,⟨(R u1 Z415 1),(R u121 (R u91 Z1274 91) 121),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3357⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),Z1500,(R u78 Z2368 78),Z3644⟩,⟨Z823,(R (R Z1734 u33 33) u36 36),Z2607,Z4019⟩⟩,⟨⟨Z155,(R u85 Z1108 85),(R u101 Z2000 101),(R u121 Z3150 121)⟩,⟨Z474,(R Z1338 u122 122),Z2255,Z3447⟩,⟨(R u79 (R u78 Z648 78) 79),(R u78 Z1536 78),(R u63 Z2399 63),Z3742⟩,⟨Z923,(R (R Z1788 u33 33) u36 36),Z2682,Z4068⟩⟩,⟨⟨(R u100 Z185 100),(R u85 Z1159 85),(R u57 Z2070 57),(R Z3206 u122 122)⟩,⟨Z501,(R u91 Z1422 91),(R u37 Z2278 37),Z3521⟩,⟨(R u79 Z765 79),(R u79 Z1582 79),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3820⟩,⟨(R u91 Z967 91),(R u100 Z1867 100),Z2799,Z4125⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
