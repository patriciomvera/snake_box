import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1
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
private def s2728372 : Store4 := (node (node (node (node (node (lf 155653) (lf 103916265447589) (lf 130857387704486) (lf 155653)) (node (lf 5570224147) (lf 11732696719070832541742) (lf 136905573990584) (lf 5570224147)) (node (lf 15100813457) (lf 5302181903) (lf 3227955) (lf 15100813457)) (node (lf 483373) (lf 6510321693) (lf 483373) (lf 483373))) (node (node (lf 13221601413) (lf 101717107859607) (lf 69826438291535) (lf 13221601413)) (node (lf 1237015) (lf 15369609413) (lf 8188035132) (lf 1237015)) (node (lf 99517145063557) (lf 15101206735) (lf 3162451) (lf 99517145063557)) (node (lf 11611185293) (lf 123710025195735) (lf 11611185293) (lf 11611185293))) (node (node (lf 7305658333200028598407) (lf 4228358203) (lf 140753462198448) (lf 7305658333200028598407)) (node (lf 963870385950048390) (lf 127008023044231) (lf 17249018081) (lf 963870385950048390)) (node (lf 10847144907794660253702) (lf 5839151123) (lf 3219847) (lf 10847144907794660253702)) (node (lf 1450033) (lf 1843297) (lf 1450033) (lf 1450033))) (node (node (lf 112710479126669) (lf 4094074909) (lf 2056419) (lf 112710479126669)) (node (lf 12819062927) (lf 14631420108) (lf 3277079) (lf 12819062927)) (node (lf 26940786647049) (lf 15101272279) (lf 2031736) (lf 26940786647049)) (node (lf 3959857203) (lf 486445941139456036) (lf 3959857203) (lf 3959857203)))) (node (node (node (lf 1204359) (lf 9002857885867424759956) (lf 57731273498665) (lf 1204359)) (node (lf 14161240211) (lf 12819292335) (lf 1007707) (lf 14161240211)) (node (lf 55528357437477) (lf 14027448519) (lf 3260741) (lf 55528357437477)) (node (lf 12483674284) (lf 123709890863261) (lf 12483674284) (lf 12483674284))) (node (node (lf 1543577607) (lf 828762948696850582) (lf 17114718439) (lf 1543577607)) (node (lf 5838659591) (lf 125358017388676) (lf 69827176546398) (lf 5838659591)) (node (lf 125906229502117) (lf 14027448465) (lf 3342685) (lf 125906229502117)) (node (lf 4228259887) (lf 140202833862871) (lf 4228259887) (lf 4228259887))) (node (node (lf 2751537157) (lf 12819341499) (lf 140753327751344) (lf 2751537157)) (node (lf 2147663880) (lf 13356277897) (lf 3195139) (lf 2147663880)) (node (lf 100616656707719) (lf 14698569875) (lf 117658213859356) (lf 100616656707719)) (node (lf 3288702993) (lf 53332488618016) (lf 3288702993) (lf 3288702993))) (node (node (lf 11745239183) (lf 499741) (lf 1859763) (lf 11745239183)) (node (lf 999903581619568782) (lf 6241755205) (lf 3227941) (lf 999903581619568782)) (node (lf 468400752277356552) (lf 136354476007638) (lf 139653010145376) (lf 468400752277356552)) (node (lf 11289668611578937106450) (lf 1099008066820260004) (lf 11289668611578937106450) (lf 11289668611578937106450)))) (node (node (node (lf 2483101701) (lf 1499191) (lf 7315693645) (lf 2483101701)) (node (lf 3556941843) (lf 4228358193) (lf 16846119099) (lf 3556941843)) (node (lf 55528894341157) (lf 16040714439) (lf 3162443) (lf 55528894341157)) (node (lf 7315267629) (lf 53332690001999) (lf 7315267629) (lf 7315267629))) (node (node (lf 4764917767) (lf 136901614297269) (lf 17114718383) (lf 4764917767)) (node (lf 10256777044238822162438) (lf 1468220762757849094) (lf 1153061709118554334) (lf 10256777044238822162438)) (node (lf 1026919682631049348) (lf 15101206733) (lf 3244397) (lf 1026919682631049348)) (node (lf 7449600047) (lf 17114603743) (lf 7449600047) (lf 7449600047))) (node (node (lf 9731907719) (lf 16845856923) (lf 811091) (lf 9731907719)) (node (lf 14698127515) (lf 118761216065732) (lf 3293443) (lf 14698127515)) (node (lf 127005875298439) (lf 51682885648406) (lf 1474612) (lf 127005875298439)) (node (lf 11879702673) (lf 9445746397715736690848) (lf 11879702673) (lf 11879702673))) (node (node (lf 7674638256168252850316) (lf 103915996946589) (lf 16712114357) (lf 7674638256168252850316)) (node (lf 2214830097) (lf 14832738501) (lf 3162411) (lf 2214830097)) (node (lf 101716168335497) (lf 16846151899) (lf 101716168335497) (lf 101716168335497)) (node (lf 12550856883) (lf 1892455) (lf 12550856883) (lf 12550856883)))) (node (node (node (lf 10000343173) (lf 30239925518358) (lf 15906676909) (lf 10000343173)) (node (lf 10182836931262867980292) (lf 34088887386144) (lf 8255152189) (lf 10182836931262867980292)) (node (lf 10773348927599370608644) (lf 1712209) (lf 3342667) (lf 10773348927599370608644)) (node (lf 11879686309) (lf 69825364418639) (lf 11879686309) (lf 11879686309))) (node (node (lf 13355786375) (lf 136351858475188) (lf 17248936113) (lf 13355786375)) (node (lf 12282159239) (lf 15503909063) (lf 1148555359906676926) (lf 12282159239)) (node (lf 56628540153895) (lf 15101206673) (lf 3285391) (lf 56628540153895)) (node (lf 12819226791) (lf 140202699579599) (lf 12819226791) (lf 12819226791))) (node (node (lf 11342520453) (lf 4094124061) (lf 2056437) (lf 11342520453)) (node (lf 8117414157133615939732) (lf 118761216049288) (lf 3178761) (lf 8117414157133615939732)) (node (lf 1384489) (lf 999917878962176150) (lf 1753174) (lf 1384489)) (node (lf 11879653521) (lf 15504023779) (lf 11879653521) (lf 11879653521))) (node (node (lf 1543675923) (lf 8523341883) (lf 136905641107641) (lf 1543675923)) (node (lf 794657) (lf 6376005711) (lf 3309867) (lf 794657)) (node (lf 792726454291169416) (lf 6510321755) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 32988906012708) (lf 468430992672604198) (lf 32988906012708) (lf 32988906012708))))) (node (node (node (node (lf 141838207991812) (lf 101716973625493) (lf 127008761233574) (lf 141838207991812)) (node (lf 10134659219) (lf 12819325111) (lf 140754200232120) (lf 10134659219)) (node (lf 123705863938193) (lf 7449862223) (lf 3211583) (lf 123705863938193)) (node (lf 163831125229612) (lf 6241755165) (lf 163831125229612) (lf 163831125229612))) (node (node (lf 11074183301) (lf 100617327796375) (lf 69826438291503) (lf 11074183301)) (node (lf 3691175955) (lf 13758931077) (lf 7248511036) (lf 3691175955)) (node (lf 125906229469349) (lf 1712335) (lf 3342675) (lf 125906229469349)) (node (lf 15906349229) (lf 140202833862875) (lf 15906349229) (lf 15906349229))) (node (node (lf 1122313) (lf 8254890043) (lf 130857723101360) (lf 1122313)) (node (lf 2214780949) (lf 1035945575865442438) (lf 141304291852512) (lf 2214780949)) (node (lf 10847144912193109417990) (lf 1522266157846519826) (lf 1179664) (lf 10847144912193109417990)) (node (lf 3288719401) (lf 53332622934096) (lf 3288719401) (lf 3288719401))) (node (node (lf 112710479093893) (lf 499765) (lf 2056403) (lf 112710479093893)) (node (lf 14966546575) (lf 1679437) (lf 3293463) (lf 14966546575)) (node (lf 468400752277372964) (lf 136904298930391) (lf 2080894) (lf 468400752277372964)) (node (lf 3557187603) (lf 468429893160960036) (lf 3557187603) (lf 3557187603)))) (node (node (node (lf 9798992004) (lf 9002839869819446395028) (lf 66527500754985) (lf 9798992004)) (node (lf 7748434236364146507923) (lf 140200551833775) (lf 1007675) (lf 7748434236364146507923)) (node (lf 29139809902597) (lf 14966989007) (lf 3342661) (lf 29139809902597)) (node (lf 1417261) (lf 1826911) (lf 1417261) (lf 1417261))) (node (node (lf 2617319431) (lf 855785096552431766) (lf 16040911055) (lf 2617319431)) (node (lf 5838921751) (lf 1630279) (lf 69827176546366) (lf 5838921751)) (node (lf 125906229436549) (lf 15101206733) (lf 3211615) (lf 125906229436549)) (node (lf 7449485359) (lf 15101321431) (lf 7449485359) (lf 7449485359))) (node (node (lf 2751602697) (lf 16845873339) (lf 1007715) (lf 2751602697)) (node (lf 2147647496) (lf 14564335815) (lf 3227907) (lf 2147647496)) (node (lf 127005875314855) (lf 119861130453138) (lf 123155772080156) (lf 127005875314855)) (node (lf 3288670225) (lf 9445746397716005191888) (lf 3288670225) (lf 3288670225))) (node (node (lf 13892722831) (lf 4094074925) (lf 1728691) (lf 13892722831)) (node (lf 999903581619536014) (lf 7315497029) (lf 3211559) (lf 999903581619536014)) (node (lf 97318121824421) (lf 1794139) (lf 139654620758136) (lf 97318121824421)) (node (lf 12282405043) (lf 1062975421309026468) (lf 12282405043) (lf 12282405043)))) (node (node (node (lf 2483200005) (lf 34638307581975) (lf 7315693613) (lf 2483200005)) (node (lf 1946329093) (lf 4228358177) (lf 139654822838458) (lf 1946329093)) (node (lf 55528894275589) (lf 13893165199) (lf 3195211) (lf 55528894275589)) (node (lf 4094009381) (lf 69825498701911) (lf 4094009381) (lf 4094009381))) (node (node (lf 4765048839) (lf 136901614297257) (lf 1144045712428351662) (lf 4765048839)) (node (lf 12282159251) (lf 1468229558850871302) (lf 1153061709118554302) (lf 12282159251)) (node (lf 1368103) (lf 123709085556881) (lf 3309933) (lf 1368103)) (node (lf 11879702695) (lf 140202699612375) (lf 11879702695) (lf 11879702695))) (node (node (lf 11342520455) (lf 9224227824150620029082) (lf 811059) (lf 11342520455)) (node (lf 1286173) (lf 114362498449544) (lf 3318163) (lf 1286173)) (node (lf 819750800968704134) (lf 47834259308566) (lf 1490998) (lf 819750800968704134)) (node (lf 97318390276241) (lf 9445746396616225063072) (lf 97318390276241) (lf 97318390276241))) (node (node (lf 7674638256168252850312) (lf 103916332482716) (lf 16443547829) (lf 7674638256168252850312)) (node (lf 6509830173) (lf 15906480325) (lf 3195179) (lf 6509830173)) (node (lf 101716705222821) (lf 14698569883) (lf 101716705222821) (lf 101716705222821)) (node (lf 12282388627) (lf 61029808136231) (lf 12282388627) (lf 12282388627)))) (node (node (node (lf 11074084997) (lf 34088551759894) (lf 15906480301) (lf 11074084997)) (node (lf 99516339626131) (lf 4161142816) (lf 7315628093) (lf 99516339626131)) (node (lf 99517413531813) (lf 53331750412305) (lf 3178833) (lf 99517413531813)) (node (lf 12685025453) (lf 12913153249393756520526) (lf 12685025453) (lf 12685025453))) (node (node (lf 11208417415) (lf 136351858475176) (lf 17248919761) (lf 11208417415)) (node (lf 14429642887) (lf 14430036103) (lf 17249067257) (lf 14429642887)) (node (lf 56627600613383) (lf 1712273) (lf 3342703) (lf 56627600613383)) (node (lf 16040452263) (lf 14967038159) (lf 16040452263) (lf 16040452263))) (node (node (lf 11342585993) (lf 499771) (lf 2007267) (lf 11342585993)) (node (lf 8117414157133615939724) (lf 745551) (lf 3178773) (lf 8117414157133615939724)) (node (lf 26940786663461) (lf 972895731106496662) (lf 1835104) (lf 26940786663461)) (node (lf 797232803100295312) (lf 1876069) (lf 797232803100295312) (lf 797232803100295312))) (node (node (lf 3422724115) (lf 4228309039) (lf 141303956054201) (lf 3422724115)) (node (lf 6509830161) (lf 7449747535) (lf 3326251) (lf 6509830161)) (node (lf 828755251310133384) (lf 6241869853) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 32988906012692) (lf 495453140528185382) (lf 32988906012692) (lf 32988906012692))))) (node (node (node (node (lf 1106053) (lf 6936804533563976614036) (lf 130857387475110) (lf 1106053)) (node (lf 14161191059) (lf 140200551866551) (lf 2056315) (lf 14161191059)) (node (lf 1351717) (lf 7449731087) (lf 3277119) (lf 1351717)) (node (lf 1433773) (lf 12839366271999406604316) (lf 1433773) (lf 1433773))) (node (node (lf 13221666949) (lf 855785096552530086) (lf 1648378493358686254) (lf 13221666949)) (node (lf 5838659603) (lf 15369543813) (lf 2089087) (lf 5838659603)) (node (lf 125905424130181) (lf 15101206735) (lf 3178845) (lf 125905424130181)) (node (lf 1433647) (lf 15101321435) (lf 1433647) (lf 1433647))) (node (node (lf 1140924423) (lf 4228341811) (lf 1153052362329948336) (lf 1140924423)) (node (lf 2147663892) (lf 14027382981) (lf 3162371) (lf 2147663892)) (node (lf 100617059377319) (lf 14698602707) (lf 123154966773776) (lf 100617059377319)) (node (lf 3288719377) (lf 53332622934048) (lf 3288719377) (lf 3288719377))) (node (node (lf 112711552966797) (lf 4094009373) (lf 2056371) (lf 112711552966797)) (node (lf 999887088542466190) (lf 5436448837) (lf 3178789) (lf 999887088542466190)) (node (lf 468396903785332744) (lf 16711885015) (lf 123159664394326) (lf 468396903785332744)) (node (lf 3959873587) (lf 486445941139210276) (lf 3959873587) (lf 3959873587)))) (node (node (node (lf 1089541) (lf 9002857884217955877012) (lf 66527500738601) (lf 1089541)) (node (lf 1220629) (lf 17114325175) (lf 17114816731) (lf 1220629)) (node (lf 55528894308389) (lf 16040730831) (lf 3293511) (lf 55528894308389)) (node (lf 3288703013) (lf 53332690034775) (lf 3288703013) (lf 3288703013))) (node (node (lf 4764803079) (lf 855784546461073558) (lf 16040911023) (lf 4764803079)) (node (lf 47832446984211) (lf 56630687948871) (lf 69827176415294) (lf 47832446984211)) (node (lf 810742502202318980) (lf 1712333) (lf 3318163) (lf 810742502202318980)) (node (lf 4228243495) (lf 140202833862863) (lf 4228243495) (lf 4228243495))) (node (node (lf 9740061023700435124228) (lf 16845889723) (lf 1007699) (lf 9740061023700435124228)) (node (lf 10537361555) (lf 14564253833) (lf 3252619) (lf 10537361555)) (node (lf 127004935774343) (lf 1761367) (lf 1376296) (lf 127004935774343)) (node (lf 11215841098488869093392) (lf 8302034753247350751392) (lf 11215841098488869093392) (lf 11215841098488869093392))) (node (node (lf 13892706439) (lf 4094074909) (lf 1126034062429536434) (lf 13892706439)) (node (lf 1318945) (lf 7315628109) (lf 3227943) (lf 1318945)) (node (lf 101716168335525) (lf 6376104027) (lf 101716168335525) (lf 101716168335525)) (node (lf 12550840499) (lf 1099004218327990436) (lf 12550840499) (lf 12550840499)))) (node (node (node (lf 4630683653) (lf 34088551858214) (lf 1639370194458083372) (lf 4630683653)) (node (lf 3557007381) (lf 4161241136) (lf 8255283293) (lf 3557007381)) (node (lf 10773132750418941878276) (lf 16040714383) (lf 3244363) (lf 10773132750418941878276)) (node (lf 7315234853) (lf 69825498701903) (lf 7315234853) (lf 7315234853))) (node (node (lf 10134560903) (lf 136901614280873) (lf 17248936173) (lf 10134560903)) (node (lf 14429642899) (lf 14430101703) (lf 1153061709118423230) (lf 14429642899)) (node (lf 30239724216359) (lf 14027432081) (lf 3342701) (lf 30239724216359)) (node (lf 12819243183) (lf 14967070935) (lf 12819243183) (lf 12819243183))) (node (node (lf 92918464454789) (lf 1548349) (lf 679987) (lf 92918464454789)) (node (lf 103914386186381) (lf 118760544960648) (lf 3326211) (lf 103914386186381)) (node (lf 1035923583082487942) (lf 51682885550102) (lf 117659958689846) (lf 1035923583082487942)) (node (lf 11879686313) (lf 1859683) (lf 11879686313) (lf 11879686313))) (node (node (lf 7674638256168252833928) (lf 1564735) (lf 2039929) (lf 7674638256168252833928)) (node (lf 270353) (lf 8707854109071898083468) (lf 3244331) (lf 270353)) (node (lf 101716168319113) (lf 9224371956933029675162) (lf 101716168319113) (lf 101716168319113)) (node (lf 12550824083) (lf 495453140528414790) (lf 12550824083) (lf 12550824083)))) (node (node (node (lf 13221568645) (lf 105015777091751) (lf 130307430383788) (lf 13221568645)) (node (lf 99516339626117) (lf 4026925088) (lf 8188166236) (lf 99516339626117)) (node (lf 95119098552453) (lf 53331750395921) (lf 3211601) (lf 95119098552453)) (node (lf 15906250925) (lf 12913288357932669026382) (lf 15906250925) (lf 15906250925))) (node (node (lf 13355901063) (lf 136351858458792) (lf 17248690353) (lf 13355901063)) (node (lf 14429905047) (lf 15503777927) (lf 141304358969569) (lf 14429905047)) (node (lf 56628540203047) (lf 15101206673) (lf 3252619) (lf 56628540203047)) (node (lf 16040583343) (lf 17114587351) (lf 16040583343) (lf 16040583343))) (node (node (lf 86321394720901) (lf 4094124085) (lf 2007251) (lf 86321394720901)) (node (lf 8117414157133615890572) (lf 181425459019852) (lf 3277077) (lf 8117414157133615890572)) (node (lf 22542605918217) (lf 999917878962077846) (lf 1867876) (lf 22542605918217)) (node (lf 1466419) (lf 59930162520101) (lf 1466419) (lf 1466419))) (node (node (lf 5570207763) (lf 8523341879) (lf 140754200461528) (lf 5570207763)) (node (lf 10805813393) (lf 6375989319) (lf 3178801) (lf 10805813393)) (node (lf 828759099802173576) (lf 6510321741) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 29140413874196) (lf 131407143297191) (lf 29140413874196) (lf 29140413874196))))) (node (node (node (node (lf 1204357) (lf 9002857885867424759972) (lf 66527500755045) (lf 1204357)) (node (lf 14161207443) (lf 17114325179) (lf 1040507) (lf 14161207443)) (node (lf 29140078370853) (lf 4058707078566841466894) (lf 3178821) (lf 29140078370853)) (node (lf 1532077) (lf 123709890977949) (lf 1532077) (lf 1532077))) (node (node (lf 13221798021) (lf 855785096552530070) (lf 1648386740299874350) (lf 13221798021)) (node (lf 3691175943) (lf 125907840311429) (lf 69826438225983) (lf 3691175943)) (node (lf 99517413499013) (lf 123709085573265) (lf 3293533) (lf 99517413499013)) (node (lf 3288719399) (lf 123710025162959) (lf 3288719399) (lf 3288719399))) (node (node (lf 2751537159) (lf 8254906427) (lf 140753461969072) (lf 2751537159)) (node (lf 1476558856) (lf 14564253893) (lf 3187075) (lf 1476558856)) (node (lf 127005338443943) (lf 14430134419) (lf 1277980) (lf 127005338443943)) (node (lf 3288703017) (lf 53332622835744) (lf 3288703017) (lf 3288703017))) (node (node (lf 9731956871) (lf 499757) (lf 1859795) (lf 9731956871)) (node (lf 999903581619568790) (lf 7315529805) (lf 3195173) (lf 999903581619568790)) (node (lf 468400752277372936) (lf 16711950553) (lf 136353804124246) (lf 468400752277372936)) (node (lf 3691405331) (lf 1099008066820260036) (lf 3691405331) (lf 3691405331)))) (node (node (node (lf 1409359877) (lf 9002857885867424645268) (lf 1941613) (lf 1409359877)) (node (lf 1946329107) (lf 17114325167) (lf 17114816699) (lf 1946329107)) (node (lf 55528088969221) (lf 14966972615) (lf 3342663) (lf 55528088969221)) (node (lf 4094042157) (lf 69825498701915) (lf 4094042157) (lf 4094042157))) (node (node (lf 2617434119) (lf 101717107974313) (lf 17114718415) (lf 2617434119)) (node (lf 47832446984199) (lf 56630687883271) (lf 69826371108926) (lf 47832446984199)) (node (lf 1026915284316102788) (lf 14027432081) (lf 3178861) (lf 1026915284316102788)) (node (lf 7449468967) (lf 15101321423) (lf 7449468967) (lf 7449468967))) (node (node (lf 92918464454791) (lf 12550824091) (lf 1007667) (lf 92918464454791)) (node (lf 12550643867) (lf 14564335813) (lf 3260675) (lf 12550643867)) (node (lf 127005875364007) (lf 51682885648454) (lf 117659019165736) (lf 127005875364007)) (node (lf 11879702697) (lf 9445746397716005126304) (lf 11879702697) (lf 11879702697))) (node (node (lf 7674566190327676371080) (lf 103916399665309) (lf 16712114405) (lf 7674566190327676371080)) (node (lf 270365) (lf 14027432133) (lf 3309863) (lf 270365)) (node (lf 101716705222823) (lf 8255168603) (lf 101716705222823) (lf 101716705222823)) (node (lf 12148170899) (lf 1099008066820014244) (lf 12148170899) (lf 12148170899)))) (node (node (node (lf 9463472261) (lf 34088551858198) (lf 15906676941) (lf 9463472261)) (node (lf 3556941829) (lf 4161241120) (lf 8255283261) (lf 3556941829)) (node (lf 10773348923201055662084) (lf 8781650092566125265038) (lf 3293515) (lf 10773348923201055662084)) (node (lf 7315365933) (lf 69825364451415) (lf 7315365933) (lf 7315365933))) (node (node (lf 11208302727) (lf 101717040857256) (lf 17248936145) (lf 11208302727)) (node (lf 118209782145171) (lf 15503843527) (lf 1153061708313116862) (lf 118209782145171)) (node (lf 30239321546759) (lf 1843409) (lf 3211631) (lf 30239321546759)) (node (lf 16040468655) (lf 17114587355) (lf 16040468655) (lf 16040468655))) (node (node (lf 9731907717) (lf 4094124085) (lf 67076786634802) (lf 9731907717)) (node (lf 6936696433977169445004) (lf 118761216065672) (lf 3350935) (lf 6936696433977169445004)) (node (lf 1035927981531652230) (lf 999917878962176198) (lf 123157516910646) (lf 1035927981531652230)) (node (lf 11879686289) (lf 6913040483) (lf 11879686289) (lf 11879686289))) (node (node (lf 1204243) (lf 4228341815) (lf 141303956283609) (lf 1204243)) (node (lf 6509830161) (lf 5436465223) (lf 3260715) (lf 6509830161)) (node (lf 828759099802173604) (lf 1810525) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 1482805) (lf 495453140528414758) (lf 1482805) (lf 1482805)))) (node (node (node (lf 11074117765) (lf 105015777091735) (lf 1957999) (lf 11074117765)) (node (lf 85771907383428) (lf 178125984538628) (lf 8188166204) (lf 85771907383428)) (node (lf 125905692598437) (lf 1513254010252525584) (lf 3293521) (lf 125905692598437)) (node (lf 12684992677) (lf 12913288357382577635406) (lf 12684992677) (lf 12684992677))) (node (node (lf 13356032135) (lf 1531963) (lf 140753462198480) (lf 13356032135)) (node (lf 118209782145159) (lf 127008023109831) (lf 17249067233) (lf 118209782145159)) (node (lf 56628540137479) (lf 6107619411) (lf 3187075) (lf 56628540137479)) (node (lf 8781505959783715618958) (lf 17114587343) (lf 8781505959783715618958) (lf 8781505959783715618958))) (node (node (lf 95118293082253) (lf 4094074925) (lf 2007219) (lf 95118293082253)) (node (lf 10403111055) (lf 1695949) (lf 3227927) (lf 10403111055)) (node (lf 26940786663433) (lf 999917328870719638) (lf 1884262) (lf 26940786663433)) (node (lf 3691421747) (lf 486445941139456068) (lf 3691421747) (lf 3691421747))) (node (node (lf 3422740499) (lf 8523341871) (lf 140754200461496) (lf 3422740499)) (node (lf 15100813469) (lf 7449731143) (lf 3211569) (lf 15100813469)) (node (lf 828759099802157192) (lf 53332555702301) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 32988905898004) (lf 130857387704518) (lf 32988905898004) (lf 32988905898004))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x816102845f041d 0x83e04e812704e2 0x12b22b6c1eb044d 0xee41ab456f890e) (w 0xfe422982188ae3 0x15d61be83c48ae7 0xfae1f5845b07dd 0x3121f7c4690801)) (q (w 0x118c25845778156 0x15ee22782168af3 0x85a2bec45506a1 0x26c06b457f83be) (w 0xad41ae4581819a 0x2540fd4583874e 0x8d4240458584c2 0x16261eb83f48b0f))) (q (q (w 0x6222c5c5410a25 0xa34115458d851e 0x164614682268b1f 0xd6a2c9c2b90805) (w 0x113425445958572 0xaec1ae4597869e 0x12b22cdc3bd0b33 0x534020459d84fa)) (q (w 0x16860ef81fc8b3f 0x145a269c4d309c5 0x60c16e84f90a5a 0xc04182859689c7) (w 0xc1615d800a8603 0x13ee0c184d709f5 0x137a2cbc45307c5 0xbbc16b44df8a7a)))) (q (q (q (w 0x6640c445a385aa 0x169e15d835a8b4b 0x60a2d4c2850311 0x5340be44f989f2) (w 0x16b618884328b57 0x7ea2d7c2f3087d 0x121c25045b183be 0x16d613e82148b67)) (q (w 0x11b22dbc4bb0ac5 0x113c25045b98922 0x16f613a82148b77 0x109416e858b0a6d) (w 0x16d4227859c8b7f 0x14f426545c18726 0x7e22e1c00309ea 0x9f414d45c583be))) (q (q (w 0x172622982148b8f 0x13522e5c1df0429 0x7bc04544d589ae 0xa0c0cf818889af) (w 0x7ac2b6820b0412 0x173e04d800a8b9b 0x6222e8c1f108d9 0x121c24e45d383e2)) (q (w 0x175e13e85ca8bab 0xf122ecc2cb088d 0x98c0fd45db81f2 0xc2420d82e08bbb) (w 0x5bc184c4470882 0x178620d843e8bbf 0xb8423e81890596 0xc3c22c848d091e))))) (q (q (q (q (w 0x10fa2f1c4b70966 0x10740cec447033a 0x177c23f45e5887e 0x54c22c848d0312) (w 0xc240c445df807e 0x6242f082e08bcf 0x179c0b784830596 0x177c258830f076e)) (q (w 0xfc0dc8153050e 0x6cc0b78152861f 0x116423e847f0bb2 0x5be01f830f0966) (w 0x120c0c482cb0339 0x53c2f1821d050a 0x6220b7c3fd02de 0x98c14e419d891e))) (q (q (w 0xc3e05583548597 0x17042a945df8726 0x70414e45e18266 0xff42a882630bb2) (w 0x178411885d981f2 0x17862b1847d0ab2 0x8d42a985d70aa1 0x17822ebc1330296)) (q (w 0xed41ac45e18572 0x72c19d85428bc7 0xb2a2f3c4470596 0x153407c85e70382) (w 0x11c42a885630bae 0x175e0b783fd0bc2 0x11fc24184710bb1 0x98c25045d78bae)))) (q (q (q (w 0x132c00145d9890e 0x11bc1f344cb899a 0x178606780e6899b 0x14ea2f3c04b0191) (w 0xbac24e45e989f6 0x174e2e982268bd7 0x6222f6c1eb040d 0x170c0c145ef828e)) (q (w 0x17c609485ec8b87 0xf7a27ac4f50305 0x145416e45f38896 0x9c413781888a2b) (w 0x17de06883748beb 0x17b20cfc19f0411 0x33c12945f98462 0x17f6118856c8bf7))) (q (q (w 0xa2ffc44f0959 0xd4a262c4c7098a 0x8c2e744c78156 0x8c42fa85f90412) (w 0xa3425c402383d6 0x12341db84b88bf3 0x180e13484a08c03 0x322011c14f0045)) (q (w 0x9e42f44605814e 0x12a425681b1084a 0x18260ef82188c0f 0x1704305c2b90ab1) (w 0xd4c22a82188b83 0x183e1c983c48c1b 0xe0407c84bb0ac6 0x158a308c5d70c16)))))) (q (q (q (q (q (w 0x175c09984bb0b82 0x18442a380230aa6 0x16da011c03f08e2 0x98c24f45b78bbe) (w 0x177e04b80ca8b83 0x71c30382fb078d 0x3e41f884a90596 0xe4c25d8563090e)) (q (w 0x52c2a684bb0ac6 0x154415585b70aa6 0x8e30585d70046 0x18322dbc5bb03f5) (w 0x75c03845d78156 0x182e066808a8c0f 0x11b2308c2870971 0x14aa127c251049e))) (q (q (w 0xe7c128c2dd0b16 0x162e2478610873f 0x1672308c1cb0539 0x158a2cec393090e) (w 0x8c423f416f82de 0xd9c23e461388e2 0x185e1d583cc8c2b 0x5bc01184c10ad1)) (q (w 0xa720b7c16f0976 0x1ca2b4c26901de 0xf64201461980d2 0x187602f80dc8c37) (w 0x187e1a283a106ad 0x188605b834706b5 0x8a2311c3b10969 0x138a312c03d007e)))) (q (q (q (w 0xfe2313c4210846 0xf64200462988a2 0x18b619283d08c57 0x1202317c38907a5) (w 0x1a40df463188de 0x18ce0a78224837f 0x812314c62906a5 0x169200cc0190036)) (q (w 0xe4201401b836a 0x18d623084b28b4b 0xd7226ac4d50005 0xdc11446378752) (w 0x18ee03480ea8c73 0x1122145c28b0b51 0x4ac10545a9866e 0x6e4114463d88e6))) (q (q (w 0xfda31fc1eb0ada 0xaf416b464187ae 0x67e0cf820a8c87 0x1d2322c3a906b1) (w 0xf5c1fc4647867a 0x173631f85cc8c93 0x260048005013d 0xf9a04fc03b0449)) (q (w 0xffa325c4170542 0x121c255464d87b2 0x19461b384828c9f 0x12dc25a84310339) (w 0x10a42c5858d0ca7 0x62414384b48cab 0x6840974657833a 0xd842c1401f803e))))) (q (q (q (q (w 0x6862608650825f 0x16aa2c1c0bb0b35 0xe64180459b80a6 0x134626880028603) (w 0xa264c4c90005 0x13c40c14003899e 0x13c62798182899f 0x7a20c1c4f70305)) (q (w 0x144416e41e98a02 0x13de28982dc89e7 0xb72280c51705b9 0x148c1a142dd8a32) (w 0xd0e29083428a23 0x13ca267c53f099d 0x14fc1a144f38a7e 0x139e2a084e68687))) (q (q (w 0x13c2264c5410991 0x150427b44f18a82 0x13a629e84e889ef 0x7a2276c53d09d9) (w 0x14e428441e98a7a 0xe29c80028a13 0x14320c1c5390305 0x14b428f450d8a5a)) (q (w 0x145e29685268a27 0x1402268c52d09a1 0x165c0fc45018a5a 0x7842e14519821a) (w 0x7ec085851f83c6 0x52c201452183fe 0x105c198843e8a47 0x5ec0cc8130887f)))) (q (q (q (w 0x822293c14d0b36 0x1194247819f04e6 0x123e145822684e7 0xf8c0c882eb09c5) (w 0x116413942eb87c2 0x14b6283829e84e7 0xd7a29cc0a30995 0x24c065453d8572)) (q (w 0x150609c86408a7f 0x138600184e10161 0x59a2cbc1ed0bf5 0x22a2cdc0c90426) (w 0x3340f78347016a 0x79c10b408b8136 0x115410b45ab8146 0x194605a800a8bf7))) (q (q (w 0xfe2001c00309b9 0xed417046598272 0x134232ec3bb0cb7 0x17403a465f811e) (w 0x198e22782148cc3 0x1d2332c1370431 0x14e2333c05d00ae 0x2ec2cc4539814e)) (q (w 0x169e05d85a68b33 0x5a41f28049053d 0x19ae24584a08cd3 0x19b605a80bb0015) (w 0x19be0d481ab0955 0x81410681eb0475 0x32401781648ce3 0x198c3374673808e))))))) (q (q (q (q (q (q (w 0x146a331c1a9034e 0x142a28dc31f09e6 0x54285c29f09aa 0x53c14481be8ceb) (w 0x157c0c4842d037f 0x57c10c46778a86 0x5406546798192 0x19f621284aa8cf7)) (q (w 0x86a33fc45307f1 0x115a340c1a9034e 0x63c251468387ae 0xc7a343c4130d0b) (w 0x19aa289c4f90a26 0x17cc24e466b84b6 0x144a344c41105ca 0x19ac1e4868905f2))) (q (q (w 0x144e07c86870386 0x144a001c0030131 0xfe2289c5db0396 0x69c32040318062) (w 0xf5c1f041a78356 0xbf418183f48d0f 0x19ee024867a8d17 0xf7a018c02f0061)) (q (w 0xbb41f2468d87ae 0x14dc33e468f85d2 0x112c27184f704f2 0x13de34783e10d0e) (w 0x114c0f3867507c5 0x1a3c3398679018a 0x19f615c83fe8cf3 0xf5c01846878852)))) (q (q (q (w 0xf1c17d84a88063 0x63c24f468f872a 0x13cc26d46918826 0x32406580790132) (w 0xa5a349c161021e 0x138c24d869584f2 0x3e4347869309ee 0xe041bc837d03ee)) (q (w 0x13de24386910cde 0xf7624a83dd08ad 0x19da24ac5f3093d 0xff42af45f384e2) (w 0x116422e84b906be 0x8b42a385f30ce2 0x19c62b1855303d6 0xa5c24a824507b9))) (q (q (w 0xdf414f84cf04b6 0x136c26e83430a12 0x32406580790132 0x58408780f90386) (w 0xe041bc81f7031a 0x91603c80028133 0x7c06e80fd0a85 0x151c2a985f30ce2)) (q (w 0xd0e0a8855e803f 0x2a24ac0270015 0x8b41a1801f013a 0x8fc12d829704ea) (w 0x7e2a981eb0a8e 0xa7c14b849b07c9 0x133c28185070502 0xc64224423f89e2))))) (q (q (q (q (w 0xe2c1de83c70986 0x1a0c00fc3c1003e 0x96c245849f081e 0x1dc040807f047e) (w 0xe041be815909c2 0x28407c867306ee 0x13bc26980b080ff 0x5941f183d70286)) (q (w 0x1fc00080490cf6 0x7a03fc0f90ce6 0x122c05e849f081e 0xe041be823f04b6) (w 0x122c341401f86ee 0x1ec2a9823f003e 0x124001807700fa 0x7dc03f80c9018a))) (q (q (w 0x19cc1c0837d02b2 0x9dc10a401f81f2 0xf8c27c815f08a6 0x91428584d10196) (w 0x1de05181c70386 0xf94109849b052d 0x1dc024867b02ca 0x71c339801f0cf2)) (q (w 0x7dc07c81cb0386 0xe0427b837d0382 0x7e2ae85130132 0x59203bc0470c09) (w 0x96c14b407f8026 0x644342408184ee 0x140c34782808133 0x9040afc4e309e2)))) (q (q (q (w 0x14f20b2c29d0536 0x10a425c423f88c6 0xd0c0aa823f048b 0x8fe2a981eb045a) (w 0xe7c17e86490ac6 0xef411f429f8716 0xbdc3248563047f 0xa7e14f83c70a36)) (q (w 0x9fc0d681670096 0x5640508165034a 0xa7a0b2c29b04ea 0x69413f81ad017a) (w 0x324025855302be 0x90413a815902ca 0x126414e82670536 0x57e14e837d06f2))) (q (q (w 0x596087804902d1 0x79c051815d0431 0x13e428384d10cd2 0x126c1338165099e) (w 0x1dc2cd827b06fa 0xa7414d824102be 0x10a42024077803e 0x1de07c80768147)) (q (w 0x8ea0afc3950959 0x3140468205017a 0x4142b1823f0142 0x9ec0d6864102c6) (w 0x13c40d281b104fe 0x19ac12a826704ea 0x7c0ac829d0536 0xbe4344831f0a3a)))))) (q (q (q (q (q (w 0x12c03b83c9078a 0x13d426f80b0847f 0xa6c335859b035a 0x32c03c8167005e) (w 0x8fc0b481090192 0x1c200fc077003e 0x7a017c06b0652 0x105200fc55d01f2)) (q (w 0x109203bc5010a66 0x10342ae40b18a76 0x10a4200401f803e 0x8fe12d86948213) (w 0xa7e0e181c709f1 0x100218cc27f0535 0x156218fc42d029e 0xa0200fc561003e))) (q (q (w 0x12c0b342818a0a 0xe7e23084b88687 0xfe21f2c3d707c5 0xf5c204854105fe) (w 0x143c15844998272 0xc8c19682e08937 0x134e23083fe8647 0xa3c32944db8962)) (q (w 0x137e1c0860289bb 0x164227bc3bd0ac5 0x14160f58503817a 0xf1218ec31d0791) (w 0xad417045078702 0x137e24384de8a13 0xb62285c1d100e1 0x7a289c32f0546)))) (q (q (q (w 0xeec1ab451d8976 0x14416b453d856a 0xaa416a459b8576 0x8c42a945f38b46) (w 0x15c16b4603803e 0x6ec0a946058676 0x150a0ddc40307fe 0x35a302c00b0c0a)) (q (w 0x199c06881d10bea 0xcec2a382e101fa 0xb6415180250042 0x2c2a1833b00ae) (w 0x151a010c605056a 0xd5a010c0210116 0x15c2894025876a 0x861b28020856b))) (q (q (w 0x150c17080510b45 0x169c1ae83450776 0xaee1b282bb0176 0xaec01084df0ac5) (w 0xb42010c01f0a3a 0xb4200ec2d7003a 0x171c2b142a98552 0x144e1a282e08577)) (q (w 0x180c25d81cb0575 0x11c4240801f0042 0xd9423e801f06ca 0x12a200fc01f08e2) (w 0x3e400f4021890e 0x62414384b2803f 0xaee0eb81d1033a 0x1c228ec42f0bc9))))) (q (q (q (q (w 0x12ca301c1d100d2 0x1562302c431051e 0xaec223401f803e 0x19a625d847c8577) (w 0xa6a338c2670539 0x1a2c1e34673834e 0x9ec09e82148cef 0x14e409f8218827b)) (q (w 0x19e627c84f509a2 0x19ee17d82f707e9 0x109c32046778cee 0x1cc00b80708d07) (w 0x7260e4829c802f 0x452342c3810a8d 0x107c1fb4689832a 0x1284242844b0972))) (q (q (w 0xffc0b784008d17 0xebc316416f894a 0x169601b85a48d23 0x1122349c41707d5) (w 0x17c03a4695882e 0x106409483e88d2f 0xffc01184008d33 0x1a761ec83e88d37)) (q (w 0x133234fc4bb08fd 0x54430d46a187b2 0x7ac04f85fc8d47 0x1a961ec869a813f) (w 0xb42180c301060d 0x1202183c3650572 0x9c42f846a786ca 0x18f604e863c8be3)))) (q (q (q (w 0x1aa61bc838d0789 0x26613380990539 0xd84355c33707a1 0x11bc1ec846c8d5b) (w 0x1ac607780c48d5f 0xf2a359c0f90189 0x10c425b46b58982 0xcdc1b083ca8d6f)) (q (w 0x1aee19e83ce8d73 0x12c235ec2b707fd 0xeb425b46bf8852 0xec425b46c1885e) (w 0x10bc1df84b68d87 0xaa600e82a8896f 0xa5a362c08d0d65 0x98c14b46c784fa))) (q (q (w 0x1b2e0e5829a8d93 0x1a7a366c2b90b45 0x107c1fa46cf88de 0x1b46260848287eb) (w 0x12aa369c46f08f9 0x4041e846d584fa 0xd74185851287a3 0xd9416b85a306b6)) (q (w 0x11f2289c0370076 0x1b5e1b185a38982 0xd6a289c5130805 0x9f410b46d98076) (w 0x2ac10b46db83be 0x12be13e84ae8dbb 0xa5a36fc3bb0b31 0xd842cc46e181de)))))))) (q (q (q (q (q (q (q (w 0xcc41e646e38756 0x1b9e1d483ca8dcb 0x1112078c0f10539 0xf641f641b5836a) (w 0x1bae15c84048dd3 0xf4236dc0ab0db5 0x98c0fc43d18762 0xae428981ba8ddb)) (q (w 0x1d2377c3d90a27 0x178a378c33500c2 0xd141ac45e3868a 0x1bd619b82d88de7) (w 0x8b237bc14b02f5 0x6bc21346f9851a 0x1bf60a582288df7 0x82e0f584730415))) (q (q (w 0x1bb20a1c4ed0285 0xc9428e44ed83ba 0x86228ec4bf05be 0xa1c2cb46ed8afa) (w 0x165e0c4819d0bea 0x167a37fc1d703a2 0x4b22cfc2c100ce 0x15f410b4701804e)) (q (w 0x147c0fd457d8156 0x1c0e13a856e8a3f 0xd7a315c14f0c55 0xf643434705817a) (w 0x8ee0ac823a8e0f 0x19f2027c04f0b3d 0x118c1af459f87b2 0xe4c254467d8972)))) (q (q (q (w 0x10a40b74709890e 0x1c360f882248e17 0x11fa387c2330901 0xe4c2ed47118466) (w 0x11fc22d816e8e27 0xa720b7c4bb0852 0x704220471581f2 0x40c19c86668883)) (q (w 0x27e118809e8e2f 0xc2324c4070c91 0x11cc2f84031880e 0x1b361b286cc8be3) (w 0x149a027c0bb009d 0x10242a04527800a 0x149e02985268a83 0x1aea32fc0930cbd))) (q (q (w 0x75c22446bb897e 0xd0405283528e33 0x17262e483f68e37 0xd4238ec0ab018d) (w 0xd141af471f814a 0x2b40f382188e43 0x1c8e272811883cf 0xf3a376c0ab0dd9)) (q (w 0x722392c3310712 0xae430f41c981ea 0x15ee2bd84aa8c3f 0x1c9e1cb839909c5) (w 0xc9e199832705c1 0xcce26884ef0281 0x13602684c509b1 0x141a26cc4d505b9))))) (q (q (q (q (w 0x114c1fb44ef81e6 0x2dc1ac45078432 0x2542a34729868e 0x13cc29283848e57) (w 0x60e0c182808a4b 0x1452140c22f0bd9 0x109228ac391071a 0x77c36e44258356)) (q (w 0x1b7623786a68bdb 0x86a396c13902cd 0xaac20244a7894e 0xfa438083e68e5f) (w 0x2b605683508e03 0x131a398c0f90535 0x17ee05584c78bf6 0x1cce0c9819707c1))) (q (q (w 0x16d609c867f0b69 0x18a615780af0c51 0x19fe08a84e909e9 0x1b0a311c28d0c45) (w 0xfc36c473584ea 0x1cde243849e8db3 0x189a257c393095d 0x4340fc473986f2)) (q (w 0x144626a85108e77 0xf7e1f1868907bd 0x8521f1c1e103f1 0x1084254468983ca) (w 0xc42684395872a 0x1cfe267852e8e7b 0x13ea3a0c2750d91 0xd8430b4743835e)))) (q (q (q (w 0x13d409b84ca8c2f 0x29405484d4826f 0x122c12e849e8e8b 0x1d2607c86c88e8f) (w 0x2ac016802b0c19 0x50427884ea8e97 0x9fc13c84f88283 0x2bc00884ca89d7)) (q (w 0x1d360f3816302ce 0x86a3a7c45d06b1 0xdf418e47518266 0xa540ad85ca863b) (w 0x18a609f86288ea7 0x6c60d681b107ed 0xa542e5815b03f1 0x7cc305415b83be))) (q (q (w 0x172e07d86ca87ef 0x182e02380a9018d 0xe641a782ff0041 0x1aee1d886ba85ff) (w 0x127a209c413093d 0xfcc10d47558916 0xb9617283c88eaf 0xb4a3acc26103fd)) (q (w 0xa94005475b80ae 0x97c08881fe8ebb 0x104e13384128223 0x13d23aac25b0ea9) (w 0x54420141438286 0x1fe007807e8ebf 0x5a6007801302d1 0x1932020c0670081)))))) (q (q (q (q (q (w 0x9741f147618852 0x1d8e123845687c7 0xfea084c3d90211 0xf641f343fb8272) (w 0x1d9613d84f887cf 0x47c3b3c41907d1 0x1da63028656823f 0x7e235bc28f0d6d)) (q (w 0x97c27c476b889e 0x1bec324476d84ae 0x3fc1e746fb8b12 0x11602280c8879f) (w 0xa023b7c4e5022d 0x622140c4730246 0xa62141c2890506 0x52c11241a7834e))) (q (q (w 0x2cc05c800a8533 0x1dce0ca81f88ee3 0x178614185e10311 0x2a3bac66f0529) (w 0x62c27147778166 0x1dee21684008ef3 0xb823bec3af05c1 0x195a3bfc3870712)) (q (w 0xa841f544dd89ba 0x17bc3bd4657882e 0x9fc3ba45ef8312 0x1e06066800a8eeb) (w 0x112239fc73f0829 0xd9c3554783865a 0x11bc38846ab8762 0x1e1e237847e8f0b)))) (q (q (q (w 0x52c29182cd02f9 0xabc15684d88a47 0x1aae07f86aa89b3 0x170a3c4c13f0b85) (w 0x1d923c5c27704f6 0x1dec0c4476584ee 0xa0c116846903e2 0x1e3600881fe8ef7)) (q (w 0x182207bc0f70bcd 0x4ac1f645e78156 0xec201478f854a 0xa9409286e88f23) (w 0x179e09c85e6824b 0x18623c9c2870311 0x10ac35e461983a2 0xb3c0cc84488d7b))) (q (q (w 0x1e56266870107d2 0x189a3cbc0ef0a95 0x12a625684a904f2 0xf1a143c2870b19) (w 0x3d4065431b8636 0x11c064458d8096 0x41e08381f8808f 0x94c04483730695)) (q (w 0x187a044c1f10ba2 0xecc39041f986c2 0xd2e08086ba84a7 0x1e3a1b9c46f0c29) (w 0x102c396461f88e6 0x1aae26086aa8d77 0x1a8a390c46f0f29 0xe943be46258c4a))))) (q (q (q (q (w 0xa0c31d85e08d47 0xcac19082e08bc3 0xcae06880e68643 0x3121d6c3ad0c59) (w 0x44c28f462d814a 0xd42088c11103fe 0x13ac14b463b8152 0x2e402880408e5b)) (q (w 0x111a020c151057a 0x70c18c44478676 0x37c193806e8efb 0x1ac07540df81a2) (w 0x47437b4327875e 0x2cc005821f0506 0x3fc06f43af8172 0x99427c40df80ba))) (q (q (w 0x7840fd425984b2 0x107c39785fa84cb 0x2ac3a880ab0af6 0x9040a0472f84fa) (w 0x16c40d6874b0326 0x16842f682190e3a 0xa720c9c0ab03be 0x90612f81ff031a)) (q (w 0x2bc10c803306a9 0x1c7607c82968067 0xa7a023c0a9008d 0x1d4614e829704f2) (w 0xd42199c1ad0665 0x1e561cb878f867e 0x1ba056c3410159 0xc34170406f80ce)))) (q (q (q (w 0x2bc33242ef85de 0x2c627d80b0815f 0x19d2332c1cb02d1 0x1afa0f1c1ff03c6) (w 0xefc35b46758746 0x1e661c583548d6f 0x1e4a036c06d062d 0x109a18bc4b70d6e)) (q (w 0x109e29b85410932 0x141a0e8c1d10311 0x78c28c44998272 0x1d120f1c10d0e76) (w 0x12429f45198092 0x14fe02485de8a6f 0x150604b809109a9 0x134235bc78d0195))) (q (q (w 0x9e414f865f0c5a 0x1d160778297053a 0xb4239ac41f0e69 0x8b201cc2d90072) (w 0x244316478d8172 0x2a415783548c5b 0x1c7e1a0871e8f27 0x13f20a8c1510f19)) (q (w 0xd841ab44fd899e 0x87c25a478d8752 0x1e7607d86108f37 0x4da3cfc42b0c99) (w 0x11441a74135826a 0x86209bc67b05f2 0x24404b81350a72 0xfc0a9413583be))))))) (q (q (q (q (q (q (w 0x2a228c40107fe 0x31205bc0bf016e 0x175a33dc0c9001e 0xb7209fc13f055e) (w 0x13ec2be8391063a 0xa6c133825b038a 0x13d20e2c6a9052e 0x1d2157c0990cd6)) (q (w 0x4222bec33b03ae 0x1e7a01fc761007e 0x9ac08345d7856e 0x1e7e1bc82dc820f) (w 0x324015802d07f1 0x1a0414d402d8062 0x79401585c28063 0x85c10d867b0192))) (q (q (w 0x158a015c5ab0062 0x12f431145c38d9e 0x184607a86108d03 0x1b42367c2330ded) (w 0x11bc33446d186c6 0x171613185c48def 0xe6a292c2ed0a49 0x9f42bd425184a2)) (q (w 0x94621082508737 0x138a2bdc3890dc9 0xc5433e46e585fa 0x1be2189c0eb0626) (w 0xe5c31d4315817a 0x2441c284d1067e 0x145e28b8097012a 0x178231dc3390c2d)))) (q (q (q (w 0x17c06b46f9817a 0x9b404a85b68f43 0x1e8e3b2829a8b6f 0x69a264c0910991) (w 0x19fa0d3c3d70362 0x91c1758161031a 0x40d3829d052e 0x574341416187ae)) (q (w 0x121c29d84e5022a 0x90c00084fb099e 0xf5c0d886728003 0x424b83e0822b) (w 0xdbc0b08733022a 0x314048807b08ae 0xeb2000c3d70192 0xe1c2b182e1097a))) (q (q (w 0x1ba03dc3670712 0xadc154415d80a2 0x69e3c881ba82c3 0x65e0cb81910539) (w 0x13f2121c0950eb1 0x732123c1cd04ee 0x134427f80a9008a 0xa5c0d484f909e2)) (q (w 0x9a40784045853a 0xdbe1d086f281e3 0x1ba2192c3250d69 0x10ec16c43ad88de) (w 0x125e13486c68877 0x1c2a25ec41b0f05 0x1a6a27ec47d08b6 0xd9433446358c6a))))) (q (q (q (q (w 0x19fe19686948ce7 0x15c2341c41707cd 0x3e40e245718af2 0x11ac111835e838b) (w 0xa8c03182f48447 0x15e607e86f880c7 0x1c7202ac0550cc1 0x63c14d466184fa)) (q (w 0x3e413e802b0cc2 0x1ad603380708d2b 0xeb2363c18f0055 0x5c40ba84030592) (w 0x25c264417587b2 0x4de17b81368593 0x177c04b80110b41 0x576197815c85ef))) (q (q (w 0x1a62197c2bd0ebd 0x16e21d6c47307b2 0x88426b44c98692 0x8b226bc1eb0412) (w 0x6f60a7862b037a 0x1686188864b05c1 0xd2423983d90806 0x92410e82088b73)) (q (w 0x1af4170421d83d6 0x9261f683e905e6 0xf64044856d0402 0x21c1a3846308e6) (w 0x16e420040878692 0xf640428087043a 0x1684200408588e6 0x21423684910806)))) (q (q (q (w 0x21e23983d903d6 0x20c2b682030491 0x1244126808709ae 0x214236824f0496) (w 0x21623981eb07b2 0x622043c2690a8d 0x11cc1ec814f0d32 0x80c3b34089810a)) (q (w 0x20c0de82290312 0x224042847303d6 0x68c106408387b2 0x226239812907d2) (w 0x2240c480b30379 0x7ac1ec80850106 0xcbc30f800a8107 0x1a62041c08307b2))) (q (q (w 0xb043af408588e6 0xc0c1b685be8113 0xa5425684ab0356 0x16cc24385c105da) (w 0x7c400d414f84c6 0x3c60e580f08037 0x128c0d482e709c5 0x264335829d052e)) (q (w 0x112c1fa84b88133 0x198c2f441a3890a 0x64424f41ab884a 0x13f20dec267052a) (w 0x40419342018976 0x406080863a8407 0x15c210ec3bf0625 0x3f42f042498772)))))) (q (q (q (q (q (w 0x58616f8160849b 0xb2018c27b0061 0xa84341402d880e 0x10040d98450849f) (w 0x123433a42958886 0xe941e742c1897e 0xa2c3294313870e 0xd26145870c864f)) (q (w 0x17921dcc2670391 0xdb425043cf8b5e 0x106c17a436d8912 0x6341f0406580ca) (w 0x576030815c85eb 0xffc09182c50529 0x11cc1f3869d07b2 0xf8619e850a852b))) (q (q (w 0xbee17d82f90041 0x3041d782330531 0xbc41544007800e 0x4e42b940c185a2) (w 0x1d8c2d542998816 0x133c26281e500fa 0x4c0ca83df09ca 0x1f61eb83e50d1a)) (q (w 0xdd2178c57b0a11 0xaa068c0d1070e 0x15f2015c18104ee 0x4cc0f3437580be) (w 0xf7e20c8720875f 0xf9625d84290c69 0xf9e24683b70969 0xed41af8705034d)))) (q (q (q (w 0x7ac11441a7868a 0x96c0af81aa868b 0x63c13e84870c9e 0x57e07c86610b8e) (w 0x32a0c7c4070d19 0x19c20d5c0c50a32 0x1d0c29d43f5838e 0x1146279852c884b)) (q (w 0x1a020e8c1d703a1 0x18ba236c47d08b2 0x1164258449181fe 0x12b623786d68947) (w 0x1c62258c46f0e1d 0x65c39b44c58832 0x139602f860689af 0x6760c4819d0ba1))) (q (q (w 0xff61af83fd0971 0x9a404cc0990791 0xb9c24e44f38702 0x133a1e1c37d0786) (w 0x105c221449d84f6 0x13ce07984f2899f 0x129e05584a70dd9 0xa174c2e90bd5)) (q (w 0x5422844fd80fe 0x3a406a8602802b 0x62206ac06901fa 0x3f40ae424b8496) (w 0x9ce139855082bb 0x144a158c50d0561 0xe94068445188b6 0x8640d6878881a3))))) (q (q (q (q (w 0x16ea0d6c1df0afe 0x8662c2826d0702 0x9b616e85150635 0x15421d2c2b90039) (w 0xe8435c450b8e56 0x6560ca81fe8743 0x1d42286c37d0e71 0x148a28ac77d0eda)) (q (w 0xf6411987850872 0x20c27685508873 0x9d43a444ed820a 0x2c0598519844e) (w 0xfa401384ed0c4a 0x11bc21a847b099a 0x20c2a883d90d36 0x20c21c872088f7))) (q (q (w 0xb82276c3d90d36 0x6243ae84c98992 0x11bc2768419082e 0xf6434d842b063e) (w 0xcbe23d83d9065e 0x103c2b184870b81 0xf64385832f0d42 0x622197c0830aa2)) (q (w 0x11ec19781f107be 0xf6434d8439063e 0xdc4249432f8106 0x7cc1a386af06b2) (w 0x156404480b7092a 0x9c0c385630e12 0x10d426683e90e02 0x1c2c19784b10da6)))) (q (q (q (w 0x1a6c20f808308de 0xd6a013c55307b2 0xedc19541878442 0xa9e15382e08443) (w 0x156a195c44f0b81 0x168c2ad432f86ce 0x9c237832f06b7 0xdc60fb8236804f)) (q (w 0x13ea1efc4510d4d 0xcac0fd43e984ce 0x10ae2fa82088657 0x165221cc01f0aa1) (w 0x6842ad445188ce 0x124406882e088f7 0x4342a640d18a16 0x154413180d103fe))) (q (q (w 0x9c19b8161066e 0x185422e845906ce 0x184c013855d0982 0x11ec119855b0982) (w 0x1c09840d18aa6 0xae416681d50d9e 0x100c29186fd007a 0x1c44241845b08be)) (q (w 0x184c01382330296 0x1c242ac40078aa6 0x1a6c20f870b0ac6 0x4c6068845b007b) (w 0x58609883650905 0x154c0688023030d 0x11740b084790b26 0xf92011c13108b6))))))))) (q (q (q (q (q (q (q (q (w 0xd942ac4131851a 0x8e011847d02c3 0x4c62a9813101a1 0x104c1f1868f0161) (w 0x3e43be810d0e12 0xfc42ae8551090e 0x154c3098023004e 0x1c2a6402381a2)) (q (w 0x1e09885630046 0x1562011c2a3060d 0x4c606884ef0726 0x61e2a3809d0b9d) (w 0x8c404f86330856 0xe4c381854703d6 0x8c435381310ab2 0x11204fc55301a2))) (q (q (w 0x25c04884d1008e 0x3140148110808b 0x9e427580450196 0x3e4209874904fe) (w 0x98c24385590aba 0x10dc011800a808b 0xeec34d808905c2 0x16542f1835d08ce)) (q (w 0xd9415c8621017a 0x154c0688027008a 0x8e04f8551000e 0x1142ca83a5016d) (w 0x11dc34d8551086e 0x8c22d845d08e2 0x1c2a980d1004e 0x1e00384bb0ac6)))) (q (q (q (w 0xb5a011c4710b0d 0x6ec01b8027886e 0xf6400382110c36 0x2260ef85dc808b) (w 0x1e3a013c175004d 0x9d41f2409f871a 0x2de00385630bda 0x2dc2a8823502dd)) (q (w 0xbbc16b40d18ac6 0x158a098c2d5080a 0x98c0ad416f8b3a 0xb36100856284f3) (w 0x9e20b7c20102dd 0x169432142d584fa 0x56c057878a85df 0x114428940af83be))) (q (q (w 0x56e003821106ca 0xa3e034828f01d1 0xa3c2cb85f50f41 0x1a147c09b019a) (w 0x13240c4416f82de 0xc441d6824f085a 0x84400581bb03de 0xf6430f8471000e)) (q (w 0x6ec15e80448377 0x5bc2a7801f0d4a 0x1544238847d0046 0x116190801c803f) (w 0x154400f847106b5 0x2c19183a4803f 0x56c05d80b5076a 0x844289846706ae))))) (q (q (q (q (w 0x8c00f82b9000e 0xec098401f8aa2 0xcbc00f4023806a 0xee2ce8558806b) (w 0x1cc42a181c1088d 0xf9425d8275038a 0xd42ce85630852 0x7c1b28559000e)) (q (w 0x1bbc013859e803f 0x18c400382110572 0x10ec35040278da6 0x84411b81750da6) (w 0x18c400f81f7000e 0xb1421b864c806b 0x17bc0fa84c88263 0xd409882ef0016))) (q (q (w 0x1af411b8125023e 0xf6431886d3049e 0x7c0fb821108de 0x3bc24b4035800e) (w 0x1562092c54b023f 0x4c60038563095e 0x4c425280b70ab1 0xf42ad40b7803e)) (q (w 0x56e05b855a807b 0x5be1ff84370551 0xd40b782b90079 0x940ad416f88fa) (w 0xaa420f830d05c2 0xd40b7845d07fe 0x56e34d855a804b 0x56c20f82010261)))) (q (q (q (w 0x9415c81318ab6 0x3462ce80d0804b 0x7dc108855b046e 0x15642408007003e) (w 0xc2c32d415b88b6 0x56c15c83570552 0x960128467006a 0x165436680590ca1)) (q (w 0x149c22d845d007a 0xd400f81f70902 0x5c43664035804a 0xd4012803d0b26) (w 0x1640298650806b 0x119c0ad86cd0b2a 0x4c2012c035004a 0x8dc240845b07be))) (q (q (w 0x7c0fb80070422 0x1b6c00f4025804a 0xd61668559000e 0x1b4201ec5a30049) (w 0x116c289840302e2 0x7e402285f3007a 0x84401a82b9004e 0x1712012c025000e)) (q (w 0x7e003801f021a 0x1532013c1610049 0x7c013855b01a2 0x1e0128367000e) (w 0x1574352841f016d 0x941b283670ab6 0x1dcc24f4007800e 0x4d427a401f84d6)))))) (q (q (q (q (q (w 0x960ef81070b62 0x16a2013c2350aa1 0x16b40db8185083a 0xd619b82a90bca) (w 0xf61a380b506b1 0x127205bc27d0d91 0x74400b40d184ee 0x4c63a7847c802f)) (q (w 0xc9209ac4d709d5 0x6d4259415b874e 0xef426e416f8862 0x5d62fe855082e3) (w 0xf120c2c38b0bb5 0x12ec25b41b586f2 0x71614683e68377 0x9020e8c3f3094d))) (q (q (w 0x1daa0f7c0ef012a 0x65c14e85c1031a 0xddc1a5418d84be 0x7d61388550832f) (w 0x1542093c1270aa1 0x81c2a8411b8236 0x81e10785508403 0x1542107c56d0aa1)) (q (w 0x8c42a842098412 0x83610685508463 0x1542102c2050aa1 0x2742a842358b02) (w 0x26e04d8550813b 0x154211bc4710aa1 0x4842a8424188e6 0x8be11785508243)))) (q (q (q (w 0x15420f5c1eb0aa1 0x9bc2a841ed83da 0x48e091855084bf 0x1542094c1290aa1) (w 0x7dc11e412b8256 0x8e60fb8238847b 0x1542096c1f70259 0x17d42a841f78b9a)) (q (w 0x9c6309855084df 0x154200cc0190aa1 0x18fc2a8419f833e 0x22e04585508553) (w 0x1542162c5050aa1 0x18f42a842cd8be2 0x82e105855085df 0x1542183c6ff0aa1))) (q (q (w 0xa042a8430b8b2e 0xc3630f85508503 0x1542042c0850aa1 0xa542a840838106) (w 0xc461a28550852b 0x15420c3c1870aa1 0x1c2af428f851e 0xa5a192c5610643)) (q (w 0x1dfc25a8275010e 0x4bc32280ed08c6 0xea41b086b90d5a 0x1874185432f897e) (w 0x97c106434584de 0xea435641ed83da 0xd2e12d83e884bf 0x1b821abc36f05c1))))) (q (q (q (q (w 0x721adc547010e 0x185c005838705e2 0x3fc1b086e30116 0x15640e885fa86df) (w 0x15bc1c5835b06de 0x74613e864f066e 0xd7405a801d0015 0x3fc1e6838705e2)) (q (w 0x1b8c1b083370756 0xf440788542803b 0x151c1b08337097e 0xd6a05ac01d0a9a) (w 0x7405a856304fa 0xddc0808542816b 0x158c080c5b301e2 0x154c05e8087065e))) (q (q (w 0x742a3854d016a 0x15bc1bd8250816b 0x16ca128c5b30c9e 0x94613482510706) (w 0x16cc39b836d0a49 0x94400e854685e3 0x7613e834d0782 0x1562128c0ff0e49)) (q (w 0x1b6c0e8432f8e5e 0xec2ad832f0abe 0x114c32c432f8ab2 0x8dc36b436f842a) (w 0xbd60c882f486f7 0x130c20f84410e61 0x9f40e886d50ab6 0xe0e24384a508ea)))) (q (q (q (w 0x1d54133850d0ab5 0x121c24f81d10daa 0x7461c1840f0baa 0x1a541a580a70935) (w 0xbf42ad84230cc2 0x16d400e856f0c9e 0x9f4197834d0816 0x93c0d382e0814f)) (q (w 0xf642eb82410572 0x2d42ad41a78abe 0x29c16a81a70872 0x29e197834d0a9a) (w 0x76402780550015 0xa6c07a8543067a 0x6f42af80b10cc6 0x22c2ad80ff090e))) (q (q (w 0xbc412d814f065e 0x193c181835b01a6 0x29c13e856f02be 0x156c3a481d0809f) (w 0x13c13e832f003a 0x13e0418438803b 0x105202ac13906dd 0x12842e080a785da)) (q (w 0x1a3c27140b584c6 0x69e068876e82bf 0xf8c3a3810d014d 0x4a41f540a78302) (w 0x10d425c41818832 0x746131832a837b 0x93e0d580470a81 0x1b0209ac135052d))))))) (q (q (q (q (q (q (w 0x49c10642d5897e 0x4a4106412783ea 0x24433c814085e3 0xac0ef8609031a) (w 0x8fc0af402b8062 0xa741be83790322 0x16cc2e080f90eea 0x6d20a0c48704c6)) (q (w 0xbe4277415f871e 0x128424483c909e6 0x95c13241918702 0x17404e80dc84af) (w 0x996095820c81bb 0xdca1adc4230c9d 0x10bc124436f8982 0x134428a42498a12))) (q (q (w 0xe6418043818a7e 0x153217dc2fb0842 0x2cc11642818502 0xb8415386928603) (w 0xe0e15c878c854f 0xc621c6c0490195 0xb7409a834b0cde 0x3ec18e815f0a02)) (q (w 0x5fc2a64135890e 0x116c234820882bf 0x48e091854c82ff 0x186418386970615) (w 0x116423282088633 0x5ee0bd854c8413 0xe6609982ab0145 0x100415581330c19)))) (q (q (q (w 0x86a1d2c0ab07fe 0xe7c13a85fb0732 0xe6621480ab074a 0x3ac07380670f01) (w 0x1b5418180b080cf 0x147a058c44f0bfe 0xa414b81ef0352 0x98406580c5053a)) (q (w 0xf9c1704029812a 0x12fc16a825101cf 0x3e42ad828d0762 0x156a075c0ef0a8e) (w 0x3e43cb41ef81f2 0x2e431c806e8607 0x7d402f82350016 0x35a103c1eb040e))) (q (q (w 0x6602e801901be 0x17400c860304dd 0x2e405981870016 0x34c1038283041e) (w 0xde01b806e8033 0x3b42a183390031 0x3e42a2401981ea 0x6600c81ee80df)) (q (w 0x6406fc0ef0a8d 0x1044174818e8033 0x9340fa80dc831f 0xdc005406780ce) (w 0x184301826f01ba 0x80c3bf80670d46 0xde19e81eb045a 0xbc070877f01b5))))) (q (q (q (q (w 0x9bc02f81d709ca 0xbe19e82890506 0xbc06e8771006d 0xf8403086a2805f) (w 0x36201bc0d500d2 0xbe01780cd0136 0x19e05c820305c1 0x7d41378283006d)) (q (w 0x87c0724037867a 0x5c005406981d2 0xa0c06680cf00ce 0xb8403584e500d2) (w 0x1284149856f0716 0xe1c1c48563090e 0xcf401b802f06ee 0x3ac076801901be))) (q (q (w 0x3e42ad80f50a86 0x6625f86e6802f 0x1ba017c36d0369 0x2cc1fb403781ea) (w 0x1a620386fa80cf 0xd12037c4870ee9 0xab417d40cd81fa 0xb61eb802c819f)) (q (w 0x82206ac1eb091d 0x119422c819f0496 0x36e0e9854c81b3 0x153206ec1d50a99) (w 0x46c2a640df823a 0x396119854c81c3 0x1532074c1d90a99 0x73c2a6411b82d6)))) (q (q (q (w 0x16e02d854c823b 0x1532029c0530a99 0x8bc2a641218242 0x5160a2854c82d7) (w 0x15320a3c1470a99 0x52c2a6414d829a 0x16602c854c8297 0x15320b9c1730a99)) (q (w 0x5242a6416d82da 0x9e013854c8293 0x15320bbc1770a99 0x5e42a6417d82fa) (w 0x54e0ac815282f3 0x4b20aac15902a9 0x5640ed412d82b2 0x73e0ac823c833f))) (q (q (w 0xa5a0acc15906e1 0xfb20e9c29b0d8e 0x54a0eac2410246 0xee439641b98372) (w 0x29c15740f581ea 0x24426884cb053e 0x11c29f85350a42 0x9b20ecc263049e)) (q (w 0x13fc15781cd06fa 0x24416484cb09aa 0x98c0178111012e 0x4463a481a901f2) (w 0x86c0f281af0161 0xdb404c40b1842e 0x2661e283c905f2 0x9f436a84130161)))))) (q (q (q (q (q (w 0x40c32340b1890e 0x7f202ec05d01d2 0x31e04b80c70022 0x25413086b70051) (w 0x10a4269402981de 0x27409341038d7e 0xd62093c46508b2 0xa8432e835f058e)) (q (w 0xfac152866d07d6 0x37408e8188835f 0x56e1b1815a823b 0x45a0edc3ab0ab1) (w 0x7841f181fb0026 0x79627384f104ba 0x107c22985bd0971 0x7be09c83fb0cb2))) (q (q (w 0x53615e814d0809 0x12020abc6d902ad 0x6c0be41fd81ca 0x62200dc22b0452) (w 0x3740af4203828a 0x7cc0a4800a840f 0x1282104c5910b1e 0x48c10541a38346)) (q (w 0x5f60a5817c8417 0x83e1a982fd06a1 0x71c14f87650d11 0x85e176873e838f) (w 0x5ea10fc44b093d 0x6e0a480530036 0x1b92029c27f06b5 0x12ac2c480210362)))) (q (q (q (w 0x8624383d70c4e 0x53206fc0df02f1 0x3840bb414d8852 0x8be09c85c882f7) (w 0x8ce20c80dd0891 0x1a211ac12307d5 0x1a63248589084a 0xb5425a848d05c1)) (q (w 0xea4081423d8752 0xcc420d84448207 0x40e08182bf05c2 0xc42125c1330c11) (w 0x2fe0b58149017e 0x14c20a4c16b0589 0xb8208bc11709d2 0x6f210ec21d0442))) (q (q (w 0x6042308171050e 0x6061de81d5046a 0x26634280870131 0x1d940d3873d0359) (w 0x98c0c6829704ee 0x45c05a41a78b8a 0x12fc16a80e6822f 0x1ae03582e0835b)) (q (w 0x12f20dec41f0971 0x95c0c141d581ba 0xf7401685108443 0x1d5433583e3022e) (w 0x25c0c1848b03c2 0xbc0d482210122 0x98c3a482cb031a 0x78607c834d094a))))) (q (q (q (q (w 0x7ec0d3c091034d 0x7840ef82f704c6 0x1cfc0e841e181f2 0x45c1f141d184ae) (w 0x74404b81830916 0x79427f81cd063a 0x63438a82970352 0x156a08bc26301f2)) (q (w 0x8f20d4c55f03c2 0xa5c2a382750712 0x98c1bb84bf0b6e 0x7461198170839b) (w 0x6412f80ed0399 0x6a41b08337097e 0x151c07980988353 0x45c01681108133))) (q (q (w 0x73607c82cb031a 0x22431482f70055 0x156c07c81cd0156 0x6a42ac855f094a) (w 0x6b40ea83268057 0x154c1d8828d097e 0xd44107839c839b 0x14ac00f844d0912)) (q (w 0x9dc04882c90cf2 0x22409e8629018e 0x73405581df0bda 0x6a42ac855f094a) (w 0x45a00fc02b0782 0x3e40d3402b894a 0xac2e280890026 0x46c1a4402b8ab6)))) (q (q (q (w 0x19fc32b811d02e6 0xc9c16a83a305c2 0xcdc25f82330516 0xb84189872a818f) (w 0x41432b8089062e 0x154c25f83370b8a 0xcdc25f8233018e 0x7c203855d0056)) (q (w 0x384103401f8abe 0x31402180a101aa 0x1a2015c16b0196 0x72413b87650562) (w 0xbd412340c78e3a 0x31e14e871d018e 0xe241c3824905c1 0xea425f86b906c2))) (q (q (w 0x704021815e81ab 0x234065c29d0196 0x48c140820b04aa 0xcdc0e8411782d6) (w 0x5c08b411b897e 0xb84217806c822f 0x160c05d8253059e 0x195c152800b060a)) (q (w 0x31a036c1230302 0xf5c33b802d022a 0x126c03440bb81f2 0x2ec133825b0696) (w 0xf5c08a802d0cee 0x13dc045806d0aba 0x1a607c834d094a 0x157c03481490aa5)))))))) (q (q (q (q (q (q (q (w 0x1b2034c099003e 0x7c25284f70116 0x157c03484070aba 0x68a034c55b0132) (w 0x101c155829704ea 0x3b408d855d0182 0x6412f808706ee 0xd8419b84bf01aa)) (q (w 0x662af80690752 0xc1a080010159 0xb405585770cf6 0x79c09981788003) (w 0x34c0f68003023a 0x234021874b001e 0x90406280c90132 0x3e07c80ab0246))) (q (q (w 0x54000837f05c9 0x1d2c03e809f0cee 0x314064840707ae 0x3e4007855d0062) (w 0xec426e40018156 0x156c25f83370466 0x94428e82e0801f 0x561d884bf0626)) (q (w 0x1343b282590391 0x197c01880c903a6 0x3bc358808f0126 0x3c09f80150a8e) (w 0x2ac000855b066e 0x12ca000c5590aa6 0x107c0af82d7087a 0x36402181210556)))) (q (q (q (w 0x32400583f90c82 0x2e40598133028a 0xa342c882250142 0x5ac0f5847506d2) (w 0x101c015808d07ae 0x3e08b80170aba 0x12fc00a82730c45 0xac046800f066e)) (q (w 0x40b58017022e 0x600f855f0032 0x1141a380230015 0x7e415c83830c6e) (w 0xfbc18a400f86c2 0x36c03a40158296 0x5fa00cc0fd00be 0x28c1ff814704de))) (q (q (w 0x10a400a401f8852 0x14e412540158002 0x9dc0e084f502ee 0x1d2438a818d04f6) (w 0x414009823901f2 0x154c13185c50112 0x4e2ad8475002a 0x4441cf80a90f31)) (q (w 0x98c14b818d04ea 0x157415580f90596 0x52c08480a30802 0x156400084290ab6) (w 0xcc19940158026 0xe2c04b80910c12 0xe640c980ab0bda 0x156400a855303be))))) (q (q (q (q (w 0x4e00083f10026 0x195426d811d0611 0xb0421483b10b16 0x40098015897e) (w 0x9bc0b6820c8027 0x51c22d8469003e 0x1bac15c8687030e 0x156c04c80d3029a)) (q (w 0x40098429001e 0xa2c08e817a801f 0x5ac0a58225050a 0x1c7c001401f83d6) (w 0x19ec1cc874b0716 0x3e405585770192 0x15642ad809901a6 0x4c00f8553001e))) (q (q (w 0x600080150002 0xd7423182ab03dd 0x11ac1fe400f86b2 0x140c05e84650b1e) (w 0x126413a81bc8027 0x1e3200ac1390436 0xa6400a82ab08c6 0xea400780a10752)) (q (w 0x9040fa82f0801f 0x102c1b0800e802b 0x7e109874c801f 0x13c421380d10e45) (w 0x802011c27b04ee 0x28433e402b8252 0x15410d841f0556 0x6e2016c139045e)))) (q (q (q (w 0x41a018c109007e 0xecc122403383be 0xa5420b82e1091a 0x11621485d70062) (w 0x12fc21482c10205 0x88c3338304809b 0x140c2c780fd03e6 0x7042a1833b017a)) (q (w 0x98c0e782cb0f3a 0x15607c800108ea 0x5a403c813b09c1 0x163402580f702ce) (w 0x87c33b404b8396 0x195a02fc4e30e7e 0x15e407e821d0252 0x2640258543017a))) (q (q (w 0x41a684390aa6 0xa342a9809900aa 0x13dc2a9855f0ab6 0x98c012404b894a) (w 0x8a012c27b04ee 0x4e435d81630092 0x17c1be868a8047 0xf6c0118291005e)) (q (w 0x9dc13d80250872 0xfd409c84a504ea 0xaa011c00101f2 0xa1c12a81dd0482) (w 0xb438e82150872 0x11d411d80230e92 0x409c8211069a 0x156c02584a509ee)))))) (q (q (q (q (q (w 0x70c0ec40238abe 0x3e438a83f5004b 0x156c2ac802b84c6 0x1572016c0010046) (w 0x45418583d5010a 0x2a017c1a50362 0xa3c18c866700a2 0x1260e080fd0676)) (q (w 0x96c3ce829d0a86 0x3ac1fa802f0306 0x2642af84a5005a 0xbe000855b0aa6) (w 0xb407580490535 0x26401785cb0a86 0xb62a980010ab6 0x6ac26a86650a35))) (q (q (w 0x4dc16e80470e3e 0xf141e3857506f2 0x154c016838b01d6 0x8c2ac855f0ab6) (w 0x1fc2bb402d8002 0x71c3d1402f8272 0x12401784d08093 0x18a409c81e707ea)) (q (w 0xb42af80f90002 0x8e01185590ab6 0xa5c13a81cf0025 0x4011826308ea) (w 0x1564027855b01f2 0x4e000855b0046 0x960c680250595 0x156c07c80010026)))) (q (q (q (w 0x49c18f819c8027 0x118c0c380670016 0x17e40a8839f08b2 0x10a400981eb051a) (w 0x156c011809901a6 0xb625284f68027 0x156407c80250001 0x154c009855b005a)) (q (w 0xbe0278000804b 0x72c2c681650005 0x33418381be8007 0x11c38f80030a86) (w 0xbc1468151030e 0x5c2ae83c506ee 0xe2c012808303d6 0x404c80d30026))) (q (q (w 0x154c01184290ab6 0x14bc24280b48007 0x1d4c13a80d1048a 0x17141318033021a) (w 0x40018023005a 0x2bc1d781088027 0xcc086810b0aba 0x4c2ac85c504c6)) (q (w 0x4e00080030046 0xc10880450871 0x156c00980230ab2 0xe4418d40258002) (w 0x13d400f809f0a02 0xc7412d827b0eca 0xfd40e5879d0b96 0x38c06b401f81f6))))) (q (q (q (q (w 0x1ad4038826f030e 0xb8419a80610c06 0xc1c1cc83b7077e 0x34c00f854301fa) (w 0x400980250132 0xe00180230ab6 0x3c425081970a85 0x6b41288547010e)) (q (w 0x12fc311828d090a 0xc1d880030002 0x3c00140138aa6 0x86a007c0010026) (w 0x156405584990e6a 0xc25f8139001e 0x802007c0130002 0x13411d819b0332))) (q (q (w 0x1afc23284290946 0x156200fc4bf0762 0x9d413c801f0732 0x10a41d886c30caa) (w 0x4c108800f0abe 0xc25f800108ea 0x156401580828007 0x157c206855d0e0e)) (q (w 0x3e00080030816 0x1804170832d099d 0x3c01881530366 0xadc01f81090852) (w 0x157c206855d0ec2 0x3e00080030816 0x12fc160843f05c1 0x3c2ad40138852)))) (q (q (q (w 0x15743b082b70026 0xc205840d0abe 0x18c09640018002 0x3cc13481908007) (w 0x1bc40358072801f 0xca4170401381fa 0x4e07486f10026 0x7e083873b0e7d)) (q (w 0x8ac0c581f10405 0x3f40094023844e 0x9607c80b68027 0x8e13a802309d5) (w 0x116427b87410969 0x158c07c86730976 0x117c28c402b8ac2 0x154c07281fd017a))) (q (q (w 0x15840158365004a 0xb614185d28057 0xbe241879b0261 0x12ec22c848302b2) (w 0xc61b283bd0ce6 0xce24384130951 0x195c20b80650005 0xcb4019855d0542)) (q (w 0xe1c583bb05c2 0xad42a181cb0595 0xf41ae800b0a12 0x2f42f180030b32) (w 0xc42b180250aa6 0x3e41b28685064a 0xac1be83790ac2 0x13041d0400386ee))))))) (q (q (q (q (q (q (w 0xcc40ed83ca804b 0x56c260802505c2 0xddc2ad8363069a 0x37a001c5610006) (w 0x4bc1ab402580b2 0x125437a402b86c2 0xc6005805902be 0xe00185d90ac5)) (q (w 0x56400580dd0049 0x1814017803d02ae 0x1c0b883bd0b06 0x117422c84bb0906) (w 0x158400183650cd2 0x16cc292849e8007 0x52c3bd4025890e 0xce26c8354805f))) (q (q (w 0x82405c87770411 0xfe0018558807b 0x1de432940458db6 0x1364187838b0722) (w 0x6ec1f382e105c6 0x25c048827504f6 0x1acc36480810d52 0x157c2ad856301f2)) (q (w 0x1c01f80450156 0x1caa022c5530ac2 0x2dc06285630d56 0x1142b0803f0156) (w 0x1b6c03d85468093 0x12407680ef07a6 0x158401f8367066e 0xca022c553008a)))) (q (q (q (w 0x314019c0970122 0x15d413a82270142 0x3e41c98749036a 0xb0c15182d28093) (w 0x6ec002805905c2 0x714146803d0646 0x1242b180e5000e 0x117c2af83670ab6)) (q (w 0x114072848308fe 0x158401f80070006 0xf605b8552800b 0xf407c86db0aad) (w 0x158401f80050982 0x158400284bb0ac6 0x6d401986b2807b 0xce1c9860f06fa))) (q (q (w 0x13440f9800d0015 0x2a400d8023044e 0x9d401980a1014a 0xc8401f80e50e92) (w 0x13042ad8561007a 0xb2006c561000a 0x199c00c86190ee2 0xdc074833b00b6)) (q (w 0x130400680ed0606 0x158401e80e5000a 0x158400284bb0ac6 0x142f3803e800b) (w 0x1482006c553064a 0x18b41c0401980de 0xfc00280f9008e 0x90c24885468037))))) (q (q (q (q (w 0xdcc01a855d021a 0x156c19b84c106ce 0x12942b08005000e 0x1d6c096401b8036) (w 0x195c15081d70586 0x714170867f02ba 0x1c001828d0376 0x158425d800d000a)) (q (w 0x6c2b140038676 0x11840b7819e8047 0x195c32584170332 0x1423780030cfe) (w 0xa340dd82e1065a 0x342b084bb038a 0x102402381e28007 0xb8417180030aba))) (q (q (w 0xc8414681c50376 0x158401184bb001a 0x8642a380f904c6 0x11b2001c03f000a) (w 0x158c2ad84bb06ce 0x6c2b0800d0006 0x1634882e08007 0x3616880390585)) (q (w 0x29c17685170a65 0x5042ad401b8e8e 0x9ac0ca832a8047 0x4e02d80128067) (w 0xc01cc0010ac5 0x1e7a01fc141007b 0x2a4159404586fa 0xe5c19f8795069e)))) (q (q (q (w 0x1ddc017404985b6 0x62c02d804100ba 0x145c07a84eb0a86 0x151c2af8553029e) (w 0x16cc39b82ed0db6 0x1241c2402f84c6 0xcc27d850f0a52 0xbb4037802f04ae)) (q (w 0xa413185b30e6e 0xbe01f803d0046 0xdac07a80130a85 0x33c2a380250a2e) (w 0x98c2d9873705da 0x1e4c28f4013812a 0x1cfc08984e3072e 0x14c12b803303fe))) (q (q (w 0x16cc39b82ed019e 0xbc01e801304c6 0x15ec0154013807e 0x154c1b080ff017a) (w 0x742a3855903b6 0xa601480030057 0xf401f855b0026 0x8e01480228027)) (q (w 0x182c01982630031 0x1e5417f80248033 0x145400f80c308aa 0x1bc00d82ed0a2e) (w 0x121c13185b30b82 0x8c00c8141012a 0xe00180390026 0x10ca009c1f30601)))))) (q (q (q (q (q (w 0xb9c03b4019836e 0x7e00184fc8037 0x8e2d982170e6d 0xc04284690029) (w 0x400e8562802b 0xe3c00d40258aa6 0x6e34783c50792 0x6ba014c2650015)) (q (w 0x942b0402f88ce 0x166436f865a804b 0x904325830d0016 0xc5c07340338006) (w 0x9043258085050e 0xed42fb403d8006 0x14f4005812b054e 0xcc23084670b4e))) (q (q (w 0xc1bb86850116 0x1b7401d8562807f 0xc12080270d3e 0x169c0c380288077) (w 0xcc12a846908ce 0x151c01f808b0b66 0x167426f855902c2 0x52014c0030482)) (q (w 0x1184302830b0d8a 0x5600180ab007a 0x118426281850ed1 0x18442a1803d0676) (w 0x58400a8685010e 0xa42b186f70976 0x5601285530076 0x9602880570015)))) (q (q (q (w 0x812014c0030419 0xc11b40338006 0xfe00182408077 0x462020c00303d5) (w 0xc09440498006 0x136001812a8097 0x7da027c00302e9 0xc13840518006)) (q (w 0x15e00182a880ab 0x7a202cc0030115 0xc21c405b8006 0x17e00182cc80bb) (w 0x20a030c00305dd 0xc0c340638006 0x19e001809a80cb 0x272034c0030461))) (q (q (w 0xc0f6406b8006 0x1be001837a80db 0x48a013c003004d 0xc00b40718006) (w 0x1ce001816a802f 0xa0203ac00301c1 0xc10540778006 0xe00180be80f3)) (q (w 0x158200ac0150ab5 0x1ee00a84ad003a 0xe2035c06b0015 0x1064017407d80f6) (w 0x12fc0b8803d0096 0x12b403d807d0ad6 0xcbc2b1402f802a 0x1582000c02f0002))))) (q (q (q (q (w 0x600a800106de 0x1200ac06d0311 0x154a002c0ff0626 0x13400540018002) (w 0xe42b040298052 0x162488004805f 0x1dc12a80710195 0x5c0398079011a)) (q (w 0x1a436e403d8002 0x11400d85d48097 0x156c1ca83f509f6 0x8fc3be848707b6) (w 0x400b80630abe 0x9a4015401b807a 0xf6c00d83f50046 0xbc11f877d069a))) (q (q (w 0x158401e8001002e 0x122022c0010096 0x460b181670022 0xa0c0aa805f0011) (w 0x1a42e1400980ae 0x2402840498002 0x10401f804f0452 0x4034803d00c6)) (q (w 0x11602285588013 0x110c20c87710499 0x193c38b838b083e 0x72c14885430ade) (w 0xcdc000803d0382 0xf6c008404b810e 0x1940144011807a 0xfc009822d0172)))) (q (q (q (w 0x4409980010082 0x13a4025829b04ea 0x8c27a825504d2 0x1df400d823f07ea) (w 0x157c2b0802f0816 0x4031801707b6 0x13bc2a34011807a 0x156c005839300c2)) (q (w 0x2426080b90166 0x11402080490f0e 0x6000801100d2 0x262b0801d0aa5) (w 0x954019800f00c9 0xb413a829700ea 0x1cc0018057044e 0x5c02080bd00ba))) (q (q (w 0x156c2ac80090002 0x2e033806a8013 0x9c007c03b0d4d 0x172008c5590012) (w 0x1b2a009c0110002 0x5200dc545006e 0xb641ba800b092a 0xcec012859b0c32)) (q (w 0x3f402c803b06ca 0x1a42ab827d0036 0x3c00880090026 0x2e00981250012) (w 0x2c2ab8069001d 0x1592004c0090026 0x4008800900ba 0x4d41bc851a8013)))))))))) (q (q (q (w 0xf0c3478713078e 0x121c004839301f2 0x131c3ab80b08013 0x2e055827d0736) (w 0x59422b833f05d5 0x3e268805b021e 0xd0438d820f0565 0xe32008c047014a)) (q (w 0x242ad4013803e 0x56000855c8013 0xc200dc0690341 0xc39485690382) (w 0x154c0ed802b00e6 0xe00e800906c2 0x2401582690201 0x5f2001c5590006))) (w 0x32414d80430382 0x9d411480a1002e 0x104039814b044a 0x3b)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,229),(1,8523817046),(2,1153045214162190493),(3,2040039),(4,1835135),(5,69825767071799),(6,8486475169087610273988),(7,303093244386799333505872476227303586512817342103306246),(8,12027736551052126978067),(9,257503921063106827312431153157),(10,100),(11,1499169),(12,1144045712428351665),(13,16711950519),(14,15503646760),(16,314468205850280762412575965228),(19,16711622696),(23,2031742),(26,77380624437278985355460812),(28,1032313),(29,2040053),(35,47831507533831),(41,8523669551),(42,17181909175),(45,1787960941527588882),(55,16711950551),(103,69825901289551),(143,8523276317),(161,30829748465705265861550086),(176,16711884886),(199,549505681905721421),(287,8523309088),(349,1153061708313002129),(402,983142),(417,468400752277372945),(487,1153052361793077445),(521,8188108845),(613,218254266122244),(634,217707194990636),(636,222105241501740),(637,224854020571180),(643,4058752127205888016406),(667,22542136090629),(724,140753327890608),(820,140204444647640),(847,140204444647608),(911,6308945939),(915,38386900045993434027507756),(930,38386604776471821335707652),(958,69822142816288)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2728372,get4 s2728372 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2728372 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (w 0x2403780030ac1 0xd9c19b8004803f 0x7c00185670982 0x47c2a440058012) (w 0x159c00d8555000a 0xe00f80090006 0x115a002c0150016 0x13d419f871f00b6)) (q (w 0x63c02980210e4e 0x8fc2af83d7080e 0x104c2a98017003a 0x540018487000a) (w 0x1c7c007400b8ac2 0xf5c0c780cf0e4e 0xc2438015081a 0x1d12007c4f909ea))) (q (q (w 0x6e02382690a6e 0x143c00880130995 0x11c27d84f50286 0x4e077801a8023) (w 0x1df411f800f0021 0x4c2a98017008e 0x10342438413000a 0x158400180150016)) (q (w 0xf3c00c85a8800b 0xd416f800d05e6 0xd342528367066e 0x1426080070006) (w 0xbc001c0010012 0x1a7c0018562800b 0x16002803b004e 0x1e00281cb0685)))) (q (q (w 0xcec15d841f0a0d 0x2ac09c80070a86 0x102402a81610aa6 0x157401d86690976) (w 0xbc01c8563064a 0x280010006 0x0 0x0)) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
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
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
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
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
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
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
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
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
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
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h12 h28 h32 h42 h44 h58 h59 h62 h64 h76 h79 h100 h106 h116 h120 h123 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u126 := (R u62 Z3158 62)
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
  have u17 := (R (R Z3995 u42 42) u106 106)
  have u81 := (R (R Z3996 u42 42) u106 106)
  have u33 := (R (R Z4081 u42 42) u106 106)
  have u97 := (R (R Z4082 u42 42) u106 106)
  have u53 := (R (R Z4118 u42 42) u106 106)
  have u117 := (R (R Z4119 u42 42) u106 106)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2728372 := ⟨⟨⟨⟨⟨(R u1 Z5 1),Z1325,(R (R Z2642 u116 116) u123 123),(R u1 Z5 1)⟩,⟨(R u1 Z421 1),(R Z1579 u15 15),(R (R Z3102 u116 116) u123 123),(R u1 Z421 1)⟩,⟨(R u79 Z812 79),(R u37 Z1971 37),Z3557,(R u79 Z812 79)⟩,⟨(R u21 Z1046 21),(R u62 Z2345 62),(R u21 Z1046 21),(R u21 Z1046 21)⟩⟩,⟨⟨(R u65 Z68 65),Z1375,Z2823,(R u65 Z68 65)⟩,⟨Z512,(R u100 Z1750 100),(R (R (R u62 (R Z3181 u58 58) 62) u64 64) u190 190),Z512⟩,⟨Z923,(R u100 Z2042 100),Z3697,Z923⟩,⟨(R u85 Z1108 85),Z2409,(R u85 Z1108 85),(R u85 Z1108 85)⟩⟩,⟨⟨Z139,(R u21 Z1449 21),(R u120 (R Z2907 u116 116) 120),Z139⟩,⟨(R Z562 u76 76),Z1811,(R u120 Z3307 120),(R Z562 u76 76)⟩,⟨(R Z959 u17 17),(R u57 Z2080 57),Z3868,(R Z959 u17 17)⟩,⟨Z1182,Z2435,Z1182,Z1182⟩⟩,⟨⟨Z288,(R u32 Z1512 32),(R u121 Z2939 121),Z288⟩,⟨(R u79 Z764 79),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3427,(R u79 Z764 79)⟩,⟨Z1001,(R u100 Z2254 100),(R (R Z4121 u42 42) u106 106),Z1001⟩,⟨(R u57 Z1242 57),(R (R Z2563 u58 58) u178 178),(R u57 Z1242 57),(R u57 Z1242 57)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1337,Z2651,(R u65 Z25 65)⟩,⟨(R u65 Z450 65),(R u79 Z1596 79),(R u62 (R u57 Z3111 57) 62),(R u65 Z450 65)⟩,⟨Z896,(R u101 Z1985 101),Z3637,Z896⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2370,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩,⟨⟨(R u1 Z90 1),(R Z1391 u123 123),(R u120 Z2837 120),(R u1 Z90 1)⟩,⟨(R u12 Z521 12),(R (R Z1763 u97 97) u106 106),(R (R (R Z3232 u59 59) u64 64) u191 191),(R u12 Z521 12)⟩,⟨Z927,(R u120 Z2047 120),Z3749,Z927⟩,⟨(R u21 Z1131 21),Z2414,(R u21 Z1131 21),(R u21 Z1131 21)⟩⟩,⟨⟨(R u12 Z155 12),(R u85 Z1475 85),(R u120 (R Z2911 u116 116) 120),(R u12 Z155 12)⟩,⟨(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),(R u100 Z1848 100),Z3319,(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140)⟩,⟨Z970,(R u121 Z2109 121),Z3951,Z970⟩,⟨(R u32 Z1196 32),(R (R (R Z2461 u44 44) u64 64) u176 176),(R u32 Z1196 32),(R u32 Z1196 32)⟩⟩,⟨⟨(R u79 Z334 79),(R u62 (R u32 Z1516 32) 62),(R u121 Z2943 121),(R u79 Z334 79)⟩,⟨(R u79 Z774 79),(R u37 Z1910 37),Z3491,(R u79 Z774 79)⟩,⟨(R (R Z1015 u28 28) u148 148),(R (R Z2272 u76 76) u106 106),Z4140,(R (R Z1015 u28 28) u148 148)⟩,⟨(R Z1256 u17 17),(R Z2589 u116 116),(R Z1256 u17 17),(R Z1256 u17 17)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1341,(R u62 Z2770 62),(R u1 Z38 1)⟩,⟨(R u12 Z462 12),(R u32 Z1608 32),(R u121 Z3150 121),(R u12 Z462 12)⟩,⟨Z901,(R u101 Z1996 101),Z3661,Z901⟩,⟨(R u21 Z1080 21),Z2387,(R u21 Z1080 21),(R u21 Z1080 21)⟩⟩,⟨⟨(R u1 Z103 1),Z1424,(R u120 Z2841 120),(R u1 Z103 1)⟩,⟨(R Z538 u15 15),(R (R Z1787 u33 33) u36 36),(R Z3258 u123 123),(R Z538 u15 15)⟩,⟨(R Z934 u81 81),(R u120 Z2051 120),Z3813,(R Z934 u81 81)⟩,⟨(R u21 Z1144 21),(R u79 Z2418 79),(R u21 Z1144 21),(R u21 Z1144 21)⟩⟩,⟨⟨(R u100 Z174 100),(R u85 Z1493 85),(R u57 Z2926 57),(R u100 Z174 100)⟩,⟨(R u79 Z648 79),(R (R u100 Z1865 100) u116 116),Z3325,(R u79 Z648 79)⟩,⟨Z982,(R (R (R Z2193 u44 44) u59 59) u171 171),(R (R Z4039 u42 42) u106 106),Z982⟩,⟨(R u120 Z1218 120),Z2486,(R u120 Z1218 120),(R u120 Z1218 120)⟩⟩,⟨⟨Z403,Z1543,(R u121 Z2976 121),Z403⟩,⟨(R u32 Z791 32),(R u101 Z1936 101),Z3517,(R u32 Z791 32)⟩,⟨Z1023,(R u101 Z2316 101),Z1023,Z1023⟩,⟨(R u121 Z1274 121),Z2594,(R u121 Z1274 121),(R u121 Z1274 121)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z1365 u28 28) u59 59) u155 155),(R u120 Z2792 120),(R u65 Z63 65)⟩,⟨(R Z484 u42 42),(R (R (R u32 Z1630 32) u64 64) u160 160),(R u62 Z3168 62),(R Z484 u42 42)⟩,⟨(R Z908 u17 17),Z2011,Z3670,(R Z908 u17 17)⟩,⟨(R u85 Z1103 85),Z2399,(R u85 Z1103 85),(R u85 Z1103 85)⟩⟩,⟨⟨(R u65 Z118 65),(R (R Z1443 u76 76) u96 96),(R u120 Z2894 120),(R u65 Z118 65)⟩,⟨(R u79 Z555 79),(R u100 Z1799 100),(R Z3263 u123 123),(R u79 Z555 79)⟩,⟨Z945,(R u100 Z2055 100),Z3823,Z945⟩,⟨(R u85 Z1166 85),Z2425,(R u85 Z1166 85),(R u85 Z1166 85)⟩⟩,⟨⟨(R u100 Z183 100),(R u32 Z1503 32),(R u121 Z2931 121),(R u100 Z183 100)⟩,⟨Z720,(R (R u100 Z1870 100) u116 116),Z3351,Z720⟩,⟨Z989,(R Z2219 u123 123),(R (R Z4114 u42 42) u106 106),Z989⟩,⟨(R u120 Z1227 120),(R u121 Z2516 121),(R u120 Z1227 120),(R u120 Z1227 120)⟩⟩,⟨⟨(R u1 Z408 1),(R u32 Z1557 32),Z3094,(R u1 Z408 1)⟩,⟨(R u32 (R u12 Z796 12) 32),(R u37 Z1960 37),Z3524,(R u32 (R u12 Z796 12) 32)⟩,⟨(R Z1038 u116 116),(R u62 Z2332 62),(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R Z2618 u59 59) u179 179),(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R (R Z1310 u28 28) u58 58) u154 154)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z1328,(R (R Z2644 u116 116) u123 123),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨(R u65 Z434 65),(R u79 Z1591 79),(R (R Z3103 u116 116) u123 123),(R u65 Z434 65)⟩,⟨Z818,(R u37 Z1972 37),Z3608,Z818⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u62 Z2349 62),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩,⟨⟨(R u65 Z69 65),Z1381,Z2824,(R u65 Z69 65)⟩,⟨(R u12 Z515 12),(R u100 Z1751 100),(R (R (R u62 (R Z3184 u58 58) 62) u64 64) u190 190),(R u12 Z515 12)⟩,⟨Z924,(R u120 (R u100 Z2043 100) 120),Z3706,Z924⟩,⟨(R u85 Z1111 85),Z2411,(R u85 Z1111 85),(R u85 Z1111 85)⟩⟩,⟨⟨Z141,(R u21 Z1456 21),(R u120 (R Z2908 u116 116) 120),Z141⟩,⟨(R u12 Z566 12),(R Z1817 u97 97),(R (R Z3313 u96 96) u126 126),(R u12 Z566 12)⟩,⟨(R Z962 u17 17),(R (R Z2086 u33 33) u42 42),(R (R Z3907 u42 42) u106 106),(R Z962 u17 17)⟩,⟨(R u32 Z1187 32),(R (R (R Z2456 u44 44) u64 64) u176 176),(R u32 Z1187 32),(R u32 Z1187 32)⟩⟩,⟨⟨Z291,(R u62 (R u32 Z1513 32) 62),(R u121 Z2940 121),Z291⟩,⟨(R u79 Z765 79),Z1905,Z3428,(R u79 Z765 79)⟩,⟨(R (R Z1011 u28 28) u148 148),Z2255,(R (R Z4123 u42 42) u106 106),(R (R Z1011 u28 28) u148 148)⟩,⟨(R u57 Z1245 57),(R (R Z2565 u58 58) u178 178),(R u57 Z1245 57),(R u57 Z1245 57)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z1338,Z2656,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨Z455,Z1597,(R u62 (R u57 Z3112 57) 62),Z455⟩,⟨Z897,(R u101 Z1986 101),Z3641,Z897⟩,⟨Z1076,Z2382,Z1076,Z1076⟩⟩,⟨⟨(R u1 Z91 1),(R Z1392 u123 123),(R u120 Z2838 120),(R u1 Z91 1)⟩,⟨(R u12 Z522 12),Z1765,(R (R (R Z3233 u59 59) u64 64) u191 191),(R u12 Z522 12)⟩,⟨Z929,(R u100 Z2048 100),Z3752,Z929⟩,⟨(R u21 Z1133 21),(R u79 Z2415 79),(R u21 Z1133 21),(R u21 Z1133 21)⟩⟩,⟨⟨(R u12 Z158 12),(R u85 Z1482 85),(R u57 Z2923 57),(R u12 Z158 12)⟩,⟨(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140),(R u100 Z1849 100),Z3321,(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140)⟩,⟨Z971,(R (R Z2112 u97 97) u106 106),Z3952,Z971⟩,⟨(R u32 Z1199 32),Z2482,(R u32 Z1199 32),(R u32 Z1199 32)⟩⟩,⟨⟨(R u79 Z335 79),(R u62 Z1518 62),(R u121 Z2944 121),(R u79 Z335 79)⟩,⟨(R u79 Z775 79),(R u37 Z1911 37),Z3500,(R u79 Z775 79)⟩,⟨Z1016,Z2276,Z4166,Z1016⟩,⟨(R u121 Z1265 121),(R Z2590 u116 116),(R u121 Z1265 121),(R u121 Z1265 121)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1358,(R u62 Z2771 62),(R u1 Z43 1)⟩,⟨(R u12 Z470 12),(R u32 Z1609 32),(R (R Z3155 u117 117) u126 126),(R u12 Z470 12)⟩,⟨Z903,(R u101 Z1997 101),Z3663,Z903⟩,⟨(R u21 Z1081 21),Z2388,(R u21 Z1081 21),(R u21 Z1081 21)⟩⟩,⟨⟨(R u1 Z104 1),Z1429,(R Z2858 u117 117),(R u1 Z104 1)⟩,⟨(R u79 Z550 79),(R (R Z1788 u33 33) u36 36),(R Z3259 u123 123),(R u79 Z550 79)⟩,⟨Z936,Z2052,Z3816,Z936⟩,⟨(R u85 Z1156 85),Z2420,(R u85 Z1156 85),(R u85 Z1156 85)⟩⟩,⟨⟨(R u100 Z177 100),Z1496,(R u57 Z2927 57),(R u100 Z177 100)⟩,⟨Z671,(R (R u100 Z1867 100) u116 116),Z3326,Z671⟩,⟨(R Z983 u81 81),(R (R (R Z2194 u44 44) u59 59) u171 171),(R (R Z4054 u42 42) u106 106),(R Z983 u81 81)⟩,⟨Z1220,Z2487,Z1220,Z1220⟩⟩,⟨⟨Z404,(R (R Z1550 u96 96) u126 126),(R u121 Z2981 121),Z404⟩,⟨(R u32 Z793 32),(R u101 Z1937 101),Z3519,(R u32 Z793 32)⟩,⟨Z1026,(R u101 Z2320 101),Z1026,Z1026⟩,⟨(R u121 Z1277 121),Z2613,(R u121 Z1277 121),(R u121 Z1277 121)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z1366 u28 28) u59 59) u155 155),(R u120 Z2795 120),(R u65 Z64 65)⟩,⟨Z491,(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160),(R u62 Z3178 62),Z491⟩,⟨Z920,Z2020,Z3689,Z920⟩,⟨(R u85 Z1104 85),(R Z2404 u15 15),(R u85 Z1104 85),(R u85 Z1104 85)⟩⟩,⟨⟨(R u65 Z128 65),(R (R Z1445 u76 76) u96 96),(R u120 Z2899 120),(R u65 Z128 65)⟩,⟨(R u79 Z556 79),(R u100 Z1800 100),(R u120 Z3295 120),(R u79 Z556 79)⟩,⟨Z946,(R u120 (R u100 Z2056 100) 120),Z3825,Z946⟩,⟨(R u85 Z1168 85),(R u79 Z2426 79),(R u85 Z1168 85),(R u85 Z1168 85)⟩⟩,⟨⟨(R u100 Z186 100),(R u62 (R u32 Z1504 32) 62),(R u121 Z2932 121),(R u100 Z186 100)⟩,⟨Z721,(R u37 Z1879 37),Z3412,Z721⟩,⟨Z990,(R Z2220 u123 123),(R (R Z4115 u42 42) u106 106),Z990⟩,⟨(R Z1229 u96 96),Z2541,(R Z1229 u96 96),(R Z1229 u96 96)⟩⟩,⟨⟨(R u1 Z414 1),(R u32 Z1558 32),Z3097,(R u1 Z414 1)⟩,⟨(R u32 Z797 32),(R u37 Z1961 37),Z3525,(R u32 Z797 32)⟩,⟨(R Z1039 u116 116),(R u62 Z2339 62),(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨(R (R (R Z1311 u28 28) u58 58) u154 154),(R (R Z2619 u59 59) u179 179),(R (R (R Z1311 u28 28) u58 58) u154 154),(R (R (R Z1311 u28 28) u58 58) u154 154)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1335,(R (R Z2645 u116 116) u123 123),(R u65 Z19 65)⟩,⟨(R u65 Z441 65),Z1592,Z3105,(R u65 Z441 65)⟩,⟨Z883,(R u37 Z1974 37),Z3610,Z883⟩,⟨(R u85 Z1060 85),(R Z2351 u42 42),(R u85 Z1060 85),(R u85 Z1060 85)⟩⟩,⟨⟨(R u65 Z70 65),(R Z1389 u123 123),(R (R Z2829 u53 53) u56 56),(R u65 Z70 65)⟩,⟨(R u12 Z516 12),(R u100 Z1754 100),Z3211,(R u12 Z516 12)⟩,⟨Z925,(R u120 Z2045 120),Z3742,Z925⟩,⟨Z1129,(R u79 Z2412 79),Z1129,Z1129⟩⟩,⟨⟨(R u12 Z146 12),(R u21 Z1458 21),(R u120 Z2909 120),(R u12 Z146 12)⟩,⟨(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140),(R u100 Z1845 100),Z3317,(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140)⟩,⟨Z967,(R u121 Z2102 121),Z3909,Z967⟩,⟨(R u32 Z1190 32),(R (R (R Z2458 u44 44) u64 64) u176 176),(R u32 Z1190 32),(R u32 Z1190 32)⟩⟩,⟨⟨Z293,(R u32 Z1514 32),(R u121 Z2941 121),Z293⟩,⟨(R u79 Z772 79),(R u37 Z1906 37),Z3488,(R u79 Z772 79)⟩,⟨(R (R Z1013 u28 28) u148 148),(R u100 Z2257 100),Z4124,(R (R Z1013 u28 28) u148 148)⟩,⟨(R u57 Z1248 57),(R (R Z2567 u58 58) u178 178),(R u57 Z1248 57),(R u57 Z1248 57)⟩⟩⟩,⟨⟨⟨Z35,Z1339,Z2662,Z35⟩,⟨Z459,(R u79 Z1598 79),(R u121 Z3143 121),Z459⟩,⟨Z898,(R u101 Z1987 101),Z3649,Z898⟩,⟨(R u21 Z1077 21),Z2383,(R u21 Z1077 21),(R u21 Z1077 21)⟩⟩,⟨⟨(R u1 Z92 1),(R Z1393 u123 123),(R u120 Z2839 120),(R u1 Z92 1)⟩,⟨Z528,Z1782,(R (R (R Z3234 u59 59) u64 64) u191 191),Z528⟩,⟨(R Z930 u81 81),(R u120 (R u100 Z2049 100) 120),Z3756,(R Z930 u81 81)⟩,⟨(R u21 Z1140 21),Z2416,(R u21 Z1140 21),(R u21 Z1140 21)⟩⟩,⟨⟨(R Z164 u36 36),(R u85 Z1488 85),(R u57 Z2924 57),(R Z164 u36 36)⟩,⟨(R u79 Z645 79),(R u100 Z1853 100),Z3322,(R u79 Z645 79)⟩,⟨Z972,Z2170,(R (R Z4023 u42 42) u106 106),Z972⟩,⟨(R Z1205 u56 56),Z2483,(R Z1205 u56 56),(R Z1205 u56 56)⟩⟩,⟨⟨(R u79 Z344 79),(R u62 Z1519 62),(R (R u121 Z2945 121) u123 123),(R u79 Z344 79)⟩,⟨Z777,(R u37 Z1913 37),Z3501,Z777⟩,⟨Z1017,(R u37 Z2278 37),Z1017,Z1017⟩,⟨(R u121 Z1268 121),(R Z2591 u116 116),(R u121 Z1268 121),(R u121 Z1268 121)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z1363 u28 28) u59 59) u155 155),(R (R Z2776 u53 53) u56 56),(R u1 Z44 1)⟩,⟨(R u12 Z471 12),(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),(R u62 Z3166 62),(R u12 Z471 12)⟩,⟨(R Z904 u17 17),(R u101 Z2000 101),Z3665,(R Z904 u17 17)⟩,⟨(R u21 Z1083 21),Z2390,(R u21 Z1083 21),(R u21 Z1083 21)⟩⟩,⟨⟨(R u65 Z116 65),Z1435,(R u120 Z2887 120),(R u65 Z116 65)⟩,⟨(R u79 Z551 79),(R u100 Z1796 100),(R Z3260 u123 123),(R u79 Z551 79)⟩,⟨Z941,(R u120 Z2053 120),Z3817,Z941⟩,⟨(R u85 Z1157 85),(R u79 Z2421 79),(R u85 Z1157 85),(R u85 Z1157 85)⟩⟩,⟨⟨Z179,Z1500,(R u57 Z2928 57),Z179⟩,⟨Z705,(R (R u100 Z1868 100) u116 116),Z3327,Z705⟩,⟨(R Z985 u81 81),(R (R (R Z2195 u44 44) u59 59) u171 171),Z4055,(R Z985 u81 81)⟩,⟨(R u120 Z1221 120),Z2488,(R u120 Z1221 120),(R u120 Z1221 120)⟩⟩,⟨⟨Z405,Z1553,Z3052,Z405⟩,⟨(R u32 (R u12 Z794 12) 32),Z1957,Z3521,(R u32 (R u12 Z794 12) 32)⟩,⟨Z1029,Z2325,Z1029,Z1029⟩,⟨(R u121 Z1280 121),(R (R Z2615 u59 59) u179 179),(R u121 Z1280 121),(R u121 Z1280 121)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1372,(R (R Z2804 u117 117) u126 126),(R u65 Z65 65)⟩,⟨Z502,(R (R (R u32 (R Z1632 u28 28) 32) u64 64) u160 160),(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190),Z502⟩,⟨Z921,Z2026,Z3690,Z921⟩,⟨(R u85 Z1106 85),(R Z2406 u15 15),(R u85 Z1106 85),(R u85 Z1106 85)⟩⟩,⟨⟨(R u65 Z129 65),(R (R Z1446 u76 76) u96 96),(R u120 Z2905 120),(R u65 Z129 65)⟩,⟨(R u79 Z557 79),(R u100 Z1801 100),Z3296,(R u79 Z557 79)⟩,⟨Z954,(R u120 Z2057 120),Z3854,Z954⟩,⟨(R u85 Z1170 85),(R u79 Z2427 79),(R u85 Z1170 85),(R u85 Z1170 85)⟩⟩,⟨⟨Z284,(R u62 Z1507 62),(R u121 Z2933 121),Z284⟩,⟨Z723,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z3417,Z723⟩,⟨Z992,(R Z2221 u123 123),(R (R Z4116 u42 42) u106 106),Z992⟩,⟨Z1235,Z2548,Z1235,Z1235⟩⟩,⟨⟨(R u1 Z415 1),(R u32 Z1560 32),(R (R Z3099 u116 116) u123 123),(R u1 Z415 1)⟩,⟨(R u79 Z805 79),(R u37 Z1969 37),Z3545,(R u79 Z805 79)⟩,⟨(R Z1040 u116 116),(R u62 Z2343 62),(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z2639,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1336,Z2649,(R u65 Z21 65)⟩,⟨(R u65 Z447 65),(R u79 Z1595 79),(R u62 (R u57 Z3106 57) 62),(R u65 Z447 65)⟩,⟨Z894,(R Z1983 u167 167),Z3632,Z894⟩,⟨(R u85 Z1062 85),Z2359,(R u85 Z1062 85),(R u85 Z1062 85)⟩⟩,⟨⟨(R u65 Z71 65),(R Z1390 u123 123),(R (R Z2830 u53 53) u56 56),(R u65 Z71 65)⟩,⟨(R u12 Z520 12),Z1757,Z3231,(R u12 Z520 12)⟩,⟨Z926,Z2046,Z3747,Z926⟩,⟨(R u21 Z1130 21),Z2413,(R u21 Z1130 21),(R u21 Z1130 21)⟩⟩,⟨⟨(R u12 Z149 12),(R u21 Z1462 21),(R u120 (R Z2910 u116 116) 120),(R u12 Z149 12)⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),(R u100 Z1846 100),Z3318,(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140)⟩,⟨Z969,(R u121 Z2106 121),(R (R Z3950 u42 42) u106 106),Z969⟩,⟨(R u32 Z1193 32),(R (R (R Z2460 u44 44) u64 64) u176 176),(R u32 Z1193 32),(R u32 Z1193 32)⟩⟩,⟨⟨(R u79 Z331 79),(R u62 (R u32 Z1515 32) 62),(R u121 Z2942 121),(R u79 Z331 79)⟩,⟨(R u79 Z773 79),(R u37 Z1908 37),Z3489,(R u79 Z773 79)⟩,⟨(R (R Z1014 u28 28) u148 148),(R u100 Z2266 100),Z4130,(R (R Z1014 u28 28) u148 148)⟩,⟨(R u57 Z1251 57),(R Z2588 u116 116),(R u57 Z1251 57),(R u57 Z1251 57)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1340,Z2753,(R u1 Z37 1)⟩,⟨(R u12 Z460 12),(R u79 Z1599 79),(R u121 Z3144 121),(R u12 Z460 12)⟩,⟨Z899,(R u101 Z1995 101),Z3651,Z899⟩,⟨(R u21 Z1078 21),Z2385,(R u21 Z1078 21),(R u21 Z1078 21)⟩⟩,⟨⟨(R u1 Z102 1),Z1422,(R u120 Z2840 120),(R u1 Z102 1)⟩,⟨Z532,Z1785,(R (R (R Z3236 u59 59) u64 64) u191 191),Z532⟩,⟨(R Z932 u81 81),(R u100 Z2050 100),Z3810,(R Z932 u81 81)⟩,⟨(R u21 Z1142 21),(R u79 Z2417 79),(R u21 Z1142 21),(R u21 Z1142 21)⟩⟩,⟨⟨Z173,(R u85 Z1490 85),(R u57 Z2925 57),Z173⟩,⟨(R u79 Z647 79),(R u100 Z1855 100),Z3323,(R u79 Z647 79)⟩,⟨Z980,(R (R (R Z2191 u44 44) u59 59) u171 171),Z4024,Z980⟩,⟨(R u120 Z1215 120),Z2485,(R u120 Z1215 120),(R u120 Z1215 120)⟩⟩,⟨⟨Z401,Z1532,(R u121 Z2974 121),Z401⟩,⟨(R u32 (R u12 Z789 12) 32),(R u101 Z1932 101),Z3505,(R u32 (R u12 Z789 12) 32)⟩,⟨Z1020,(R u37 Z2290 37),Z1020,Z1020⟩,⟨(R u121 Z1271 121),(R Z2593 u116 116),(R u121 Z1271 121),(R u121 Z1271 121)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z1364 u28 28) u59 59) u155 155),(R u120 Z2791 120),(R u65 Z62 65)⟩,⟨(R u12 Z473 12),(R (R (R u32 (R Z1629 u28 28) 32) u64 64) u160 160),(R u62 Z3167 62),(R u12 Z473 12)⟩,⟨(R Z906 u17 17),Z2009,Z3668,(R Z906 u17 17)⟩,⟨(R u21 Z1085 21),Z2394,(R u21 Z1085 21),(R u21 Z1085 21)⟩⟩,⟨⟨(R u65 Z117 65),(R (R Z1441 u76 76) u96 96),(R u120 Z2893 120),(R u65 Z117 65)⟩,⟨Z554,(R u100 Z1797 100),(R Z3262 u123 123),Z554⟩,⟨Z944,(R u120 (R u100 Z2054 100) 120),Z3820,Z944⟩,⟨(R u85 Z1159 85),(R u79 Z2424 79),(R u85 Z1159 85),(R u85 Z1159 85)⟩⟩,⟨⟨(R u100 Z180 100),(R u32 Z1501 32),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R u100 Z180 100)⟩,⟨Z718,(R (R u100 Z1869 100) u116 116),Z3328,Z718⟩,⟨(R Z988 u81 81),(R Z2217 u123 123),Z4056,(R Z988 u81 81)⟩,⟨(R u120 Z1224 120),(R u57 Z2490 57),(R u120 Z1224 120),(R u120 Z1224 120)⟩⟩,⟨⟨Z406,(R u32 Z1554 32),Z3090,Z406⟩,⟨(R u12 Z795 12),(R u37 Z1959 37),Z3522,(R u12 Z795 12)⟩,⟨(R Z1037 u116 116),Z2329,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨Z1288,(R (R Z2616 u59 59) u179 179),Z1288,Z1288⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z1373,Z2806,(R u65 Z67 65)⟩,⟨(R (R Z507 u76 76) u106 106),(R (R (R Z1734 u33 33) u36 36) u42 42),(R (R (R u62 (R Z3180 u58 58) 62) u64 64) u190 190),(R (R Z507 u76 76) u106 106)⟩,⟨Z922,(R (R Z2034 u36 36) u56 56),Z3694,Z922⟩,⟨(R u85 Z1107 85),(R Z2408 u15 15),(R u85 Z1107 85),(R u85 Z1107 85)⟩⟩,⟨⟨(R u65 Z130 65),Z1447,(R u120 (R Z2906 u116 116) 120),(R u65 Z130 65)⟩,⟨Z558,Z1808,(R u120 Z3298 120),Z558⟩,⟨Z956,(R u57 Z2076 57),Z3866,Z956⟩,⟨Z1180,(R u79 Z2428 79),Z1180,Z1180⟩⟩,⟨⟨Z287,(R u32 Z1511 32),(R u121 Z2934 121),Z287⟩,⟨(R u79 Z761 79),(R u101 Z1889 101),Z3425,(R u79 Z761 79)⟩,⟨Z995,(R Z2222 u123 123),(R (R Z4117 u42 42) u106 106),Z995⟩,⟨(R u57 Z1239 57),(R (R Z2562 u58 58) u178 178),(R u57 Z1239 57),(R u57 Z1239 57)⟩⟩,⟨⟨(R u1 Z420 1),(R u32 Z1562 32),(R (R Z3100 u116 116) u123 123),(R u1 Z420 1)⟩,⟨(R u79 Z807 79),(R u37 Z1970 37),Z3546,(R u79 Z807 79)⟩,⟨(R Z1041 u116 116),Z2344,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R (R (R Z1314 u28 28) u58 58) u154 154),(R (R Z2641 u116 116) u123 123),(R (R (R Z1314 u28 28) u58 58) u154 154),(R (R (R Z1314 u28 28) u58 58) u154 154)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
