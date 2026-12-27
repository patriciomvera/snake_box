import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s2749055 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162479) (lf 57349) (lf 57349)) (lf 1532077) (lf 7449731143) (lf 69826572574823)) (node (node (lf 756688309476966532) (lf 138550679928886) (lf 756688309476966532) (lf 756688309476966532)) (lf 132503030833321) (lf 120960776315076) (lf 1859795)) (node (lf 12282159251) (lf 12550824091) (lf 1135028616763703500) (lf 141304358904033)) (node (lf 55528357437477) (lf 117111747289221) (lf 59380406698020) (lf 3260715))) (node (node (node (lf 9463472261) (lf 116557896908816) (lf 9463472261) (lf 9463472261)) (lf 11611185293) (lf 1712209) (lf 132507191861423)) (node (node (lf 927837190414786694) (lf 139652204838996) (lf 927837190414786694) (lf 927837190414786694)) (lf 1532083) (lf 9076798002144061472918) (lf 13946306041455445753914)) (node (lf 119307280507017) (lf 1135012671898730668) (lf 123710025162959) (lf 3252619)) (node (lf 25841275035655) (lf 127008023109831) (lf 60480052543526) (lf 3244349))) (node (node (node (lf 11208302727) (lf 126454038577176) (lf 11208302727) (lf 11208302727)) (lf 12819226791) (lf 132506252353743) (lf 62129789599792)) (node (node (lf 1812127763) (lf 131956831289446) (lf 1812127763) (lf 1812127763)) (lf 30239925518358) (lf 4501428942933745877018) (lf 68726725247036)) (node (lf 12819112091) (lf 17114325167) (lf 53332690051105) (lf 3326229)) (node (lf 127004935774343) (lf 647245) (lf 132506789388457) (lf 3195211))) (node (node (node (lf 1677795333) (lf 105564391079976) (lf 1677795333) (lf 1677795333)) (lf 62126769446957) (lf 5839151123) (lf 9445818464106941382832)) (node (lf 47830433718279) (lf 106115288719513) (lf 68725987057749) (lf 8523825246)) (node (lf 1297089471455625232) (lf 9445602264933595545760) (lf 9445746397716005191888) (lf 3326241)) (node (lf 128104447402149) (lf 14027432133) (lf 13429788191944442740780) (lf 3244383)))) (node (node (node (node (lf 1106053) (lf 3285391) (lf 1106053) (lf 1106053)) (lf 3288703013) (lf 7449731087) (lf 69826572574767)) (node (node (lf 112711552868493) (lf 123158187999296) (lf 112711552868493) (lf 112711552868493)) (lf 106114751733905) (lf 52232641372183) (lf 17114783975)) (node (lf 14429642887) (lf 68723839311931) (lf 69825498701915) (lf 141304224686273)) (node (lf 11611218085) (lf 125358017388676) (lf 130307766132901) (lf 3211569))) (node (node (node (lf 13221601413) (lf 126453501706256) (lf 13221601413) (lf 13221601413)) (lf 15906218125) (lf 62128917192783) (lf 140203773255855)) (node (node (lf 2951623176328392572936) (lf 131955757547606) (lf 2951623176328392572936) (lf 2951623176328392572936)) (lf 12550824083) (lf 123709622509721) (lf 17114816731)) (node (lf 972865490711134344) (lf 106115691372719) (lf 15101321423) (lf 3326211)) (node (lf 56627600613383) (lf 126458200178887) (lf 131407277777063) (lf 3350935))) (node (node (node (lf 13355835527) (lf 1376296) (lf 13355835527) (lf 13355835527)) (lf 16040583343) (lf 123709085556881) (lf 132507192107185)) (node (node (lf 14161207443) (lf 139654083887216) (lf 14161207443) (lf 14161207443)) (lf 101717107859607) (lf 14832853147) (lf 141304224653501)) (node (lf 855771900466610318) (lf 4362567728) (lf 53332622934048) (lf 3277079)) (node (lf 819750800968704134) (lf 1695949) (lf 131957033566376) (lf 3342667))) (node (node (node (lf 2751602697) (lf 125355600674856) (lf 2751602697) (lf 2751602697)) (lf 62126769446929) (lf 14295916691) (lf 1007667)) (node (lf 10256632912558071889926) (lf 12416524441) (lf 12839492374438441861196) (lf 140204578824415)) (node (lf 12953329817) (lf 1613893) (lf 9445746397715736690848) (lf 3260709)) (node (lf 128104447385737) (lf 14832738501) (lf 139104396091597) (lf 3342687)))) (node (node (node (node (lf 1089541) (lf 3187075) (lf 1089541) (lf 1089541)) (lf 3020201997) (lf 16040730831) (lf 13503521126143398363182)) (node (node (lf 9731956871) (lf 138551351017536) (lf 9731956871) (lf 9731956871)) (lf 8855301943827497320616) (lf 51682885550102) (lf 16577781943)) (node (lf 2214797335) (lf 1423205656265465900) (lf 69825364451415) (lf 1157564759124345024)) (node (lf 125905424130181) (lf 6912860231) (lf 1062977070778040484) (lf 3326257))) (node (node (node (lf 1543577607) (lf 1245208) (lf 1543577607) (lf 1543577607)) (lf 7449485359) (lf 5436448785) (lf 1974385)) (node (node (lf 7674638247921714299016) (lf 126458870415456) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 12617973938) (lf 123159866687640) (lf 2072701)) (node (lf 972878685320454280) (lf 140200686117039) (lf 17114587355) (lf 3178765)) (node (lf 10846928735012546469894) (lf 5436399685) (lf 9076870068535266394278) (lf 3342661))) (node (node (node (lf 7305658333200028598407) (lf 1753174) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 35737416622121) (lf 1080978823360118928) (lf 132507057856689)) (node (lf 5704458245) (lf 9076653869361651925142) (lf 14698569883) (lf 1153060609606910140)) (node (lf 999903581619536014) (lf 141300197744829) (lf 141302345490649) (lf 3195163)) (node (lf 26940786663461) (lf 1679437) (lf 62129722662957) (lf 3342673))) (node (node (node (lf 92918464454791) (lf 139649252048936) (lf 92918464454791) (lf 92918464454791)) (lf 106114751783081) (lf 1744981) (lf 67076786634802)) (node (lf 100615582834835) (lf 4094124083) (lf 139103053766869) (lf 9445881521099734106302)) (node (lf 15101075617) (lf 6778691653) (lf 194620404039779) (lf 3211559)) (node (lf 8560118005452542083208) (lf 14832738445) (lf 139104127590573) (lf 3309923)))) (node (node (node (node (lf 106501) (lf 1179664) (lf 106501) (lf 106501)) (lf 12685025453) (lf 16040845519) (lf 132507192058063)) (node (node (lf 11745222791) (lf 125358553464916) (lf 11745222791) (lf 11745222791)) (lf 3691405331) (lf 9076798002144061571270) (lf 8389615707)) (node (lf 17593863946248) (lf 12953559213) (lf 12913288357382577635406) (lf 3162371)) (node (lf 15369281669) (lf 6912794631) (lf 1892455) (lf 3277107))) (node (node (node (lf 2617434119) (lf 116558433779736) (lf 2617434119) (lf 2617434119)) (lf 11879702695) (lf 6510223377) (lf 62129722499121)) (node (node (lf 1204243) (lf 126459138850916) (lf 1204243) (lf 1204243)) (lf 1499191) (lf 8255152219) (lf 68727664902236)) (node (lf 14698373275) (lf 17114325179) (lf 17114587343) (lf 3195157)) (node (lf 96218610196615) (lf 43985163288584) (lf 9076870067985174806694) (lf 3260743))) (node (node (node (lf 2751537159) (lf 1966192) (lf 2751537159) (lf 2751537159)) (lf 35737416605737) (lf 5839167571) (lf 9445818464107210014928)) (node (lf 1237015) (lf 12953526455) (lf 53332555817045) (lf 2089087)) (node (lf 53328528744465) (lf 141300197728433) (lf 141302345474257) (lf 3211553)) (node (lf 22542538801160) (lf 6241755205) (lf 68726792429645) (lf 3244381))) (node (node (node (lf 92919001325701) (lf 123157516910646) (lf 92919001325701) (lf 92919001325701)) (lf 132504104607919) (lf 990910679573217476) (lf 2023603)) (node (lf 14429659287) (lf 12819341499) (lf 139103053717709) (lf 9408965512754617893054)) (node (lf 123708011454609) (lf 46734412128261) (lf 59930162520101) (lf 3326247)) (node (lf 483373) (lf 5436465223) (lf 1080994217999302828) (lf 3244397))))) (node (node (node (node (node (lf 155653) (lf 3211631) (lf 155653) (lf 155653)) (lf 1532079) (lf 5302181903) (lf 62129856897103)) (node (node (lf 1207006484530044932) (lf 139650191573046) (lf 1207006484530044932) (lf 1207006484530044932)) (lf 106114751766673) (lf 1761367) (lf 1859763)) (node (lf 14429642899) (lf 16845856923) (lf 1135030266232471756) (lf 141304358904001)) (node (lf 55528088969221) (lf 125907840311429) (lf 55531914428452) (lf 3309867))) (node (node (node (lf 11074084997) (lf 117657408552976) (lf 11074084997) (lf 11074084997)) (lf 15906218149) (lf 6510223439) (lf 140203773452495)) (node (node (lf 1187857) (lf 123159664394326) (lf 1187857) (lf 1187857)) (lf 1466515) (lf 9076798001593970114710) (lf 17114833147)) (node (lf 119307817394313) (lf 106115691405495) (lf 140202833862871) (lf 3260675)) (node (lf 56628003282983) (lf 118211393151111) (lf 56631426072614) (lf 3277117))) (node (node (node (lf 13355786375) (lf 131951596797976) (lf 13355786375) (lf 13355786375)) (lf 11745419407) (lf 123709085573265) (lf 62129655382064)) (node (node (lf 3422740499) (lf 138553901154406) (lf 3422740499) (lf 3422740499)) (lf 3691298838) (lf 14967087323) (lf 141304224768221)) (node (lf 10805764239) (lf 1581121) (lf 53332689952801) (lf 3162391)) (node (lf 127005875364007) (lf 745549) (lf 131957033582820) (lf 3244363))) (node (node (node (lf 2751537157) (lf 116559507521576) (lf 2751537157) (lf 2751537157)) (lf 35737416572945) (lf 12470404365078758055954) (lf 9445818463007429755056)) (node (lf 47832447000599) (lf 101717107875993) (lf 68725987057741) (lf 8523726942)) (node (lf 1297089473536073752) (lf 9445602264933595480224) (lf 8302034753247350751392) (lf 3178789)) (node (lf 101716705222823) (lf 14832771277) (lf 139104396091621) (lf 3277151)))) (node (node (node (node (lf 1204357) (lf 3309935) (lf 1204357) (lf 1204357)) (lf 4094042157) (lf 4058707078566841466894) (lf 69826438291535)) (node (node (lf 94567664820356) (lf 125357211287616) (lf 94567664820356) (lf 94567664820356)) (lf 132504104607913) (lf 51682885648454) (lf 17114783959)) (node (lf 14429905047) (lf 68723839311917) (lf 53332690001999) (lf 141304224555201)) (node (lf 125905692598437) (lf 125358554259588) (lf 128108474179749) (lf 3244337))) (node (node (node (lf 13221798021) (lf 131951059927056) (lf 13221798021) (lf 13221798021)) (lf 8707709976289488437388) (lf 53331750412305) (lf 1080995317645164718)) (node (node (lf 2951695233922430500872) (lf 138552827412566) (lf 2951695233922430500872) (lf 2951695233922430500872)) (lf 12685041829) (lf 123709622493337) (lf 17114816699)) (node (lf 972878685320454294) (lf 12953575607) (lf 17114603743) (lf 3350935)) (node (lf 30239724199943) (lf 117661570228358) (lf 128108608413863) (lf 3178821))) (node (node (node (lf 11208417415) (lf 1490998) (lf 11208417415) (lf 11208417415)) (lf 16040452239) (lf 132505178579089) (lf 132507192074417)) (node (node (lf 14161240211) (lf 139654889193596) (lf 14161240211) (lf 14161240211)) (lf 105015642742935) (lf 14967070931) (lf 141304224522429)) (node (lf 999887088542466190) (lf 4362567712) (lf 53332622835744) (lf 3293463)) (node (lf 1035923583082487942) (lf 1794253) (lf 1941613) (lf 3178833))) (node (node (node (lf 2751668233) (lf 126455112319016) (lf 2751668233) (lf 2751668233)) (lf 91880723694654925561987088) (lf 14698602707) (lf 811091)) (node (lf 10256777027746147745798) (lf 106115288604825) (lf 12839492372788973043788) (lf 140204578824383)) (node (lf 15100813465) (lf 5704884293) (lf 9445746396616225063072) (lf 3309861)) (node (lf 6789194545579406164104) (lf 15906480325) (lf 139104396091565) (lf 3162467)))) (node (node (node (node (lf 73733) (lf 3219847) (lf 73733) (lf 73733)) (lf 7315234853) (lf 14966972615) (lf 13503584177088541343790)) (node (node (lf 11745239183) (lf 139650862661696) (lf 11745239183) (lf 11745239183)) (lf 8855234388183685070992) (lf 122610110881943) (lf 16577650871)) (node (lf 1677910025) (lf 12953559227) (lf 69825364418639) (lf 1157564759124213952)) (node (lf 11611185285) (lf 5302181895) (lf 1044961022799544484) (lf 3162419))) (node (node (node (lf 2617319431) (lf 92369177608216) (lf 2617319431) (lf 2617319431)) (lf 3154436111) (lf 62128917192781) (lf 62129856946257)) (node (node (lf 7674638256168252850316) (lf 131956428636256) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 12349489316) (lf 123159866671256) (lf 68727732019293)) (node (lf 155037179535378) (lf 17114341567) (lf 140202699579599) (lf 3260685)) (node (lf 10847144907794660253702) (lf 4765294601) (lf 8781695141208057757862) (lf 3162439))) (node (node (node (lf 1122313) (lf 1835104) (lf 1122313) (lf 1122313)) (lf 62125695688745) (lf 1080987069898670224) (lf 132507057660081)) (node (lf 151734215393284) (lf 9076626847213796245654) (lf 16846119067) (lf 1153060609606779068)) (node (lf 999903581216882830) (lf 106115691389105) (lf 123709890961617) (lf 3277083)) (node (lf 26940786663433) (lf 5436448837) (lf 68727060930637) (lf 3277139))) (node (node (node (lf 92919001325703) (lf 105565330604086) (lf 92919001325703) (lf 92919001325703)) (lf 97318524493969) (lf 6241820741) (lf 2056439)) (node (lf 118207768879251) (lf 8254890043) (lf 123709890928845) (lf 9445881521099733975230)) (node (lf 106113677861009) (lf 5704818693) (lf 15504023779) (lf 3227943)) (node (lf 8560118009301034123400) (lf 15906480269) (lf 130307497500845) (lf 3342691)))) (node (node (node (node (lf 303109) (lf 92368640737296) (lf 303109) (lf 303109)) (lf 11879686285) (lf 14966972559) (lf 132507192058031)) (node (node (lf 13892706439) (lf 126458065109076) (lf 13892706439) (lf 13892706439)) (lf 3959840787) (lf 8191327264458147414166) (lf 8389615675)) (node (lf 88520954929289) (lf 16980123837) (lf 123710025195735) (lf 3187075)) (node (lf 1026915284316102788) (lf 56630687948871) (lf 61029808365607) (lf 3309875))) (node (node (node (lf 4764917767) (lf 117657945423896) (lf 4764917767) (lf 4764917767)) (lf 12819243183) (lf 7583965201) (lf 62129789829200)) (node (node (lf 188435) (lf 131956697071716) (lf 188435) (lf 188435)) (lf 30239992635415) (lf 6241869851) (lf 68727664902204)) (node (lf 119859250946194) (lf 12819292335) (lf 9371954918371161194702) (lf 3227925)) (node (lf 127005338443943) (lf 4698177544) (lf 132506789404901) (lf 3293511))) (node (node (node (lf 13745036271621) (lf 2064508) (lf 13745036271621) (lf 13745036271621)) (lf 26941055115281) (lf 6107603027) (lf 9445818464107210014896)) (node (lf 30238247673875) (lf 12416639145) (lf 68725987057755) (lf 69827243663455)) (node (lf 53330676293657) (lf 141300197728417) (lf 141302345474209) (lf 3244321)) (node (lf 26391030841352) (lf 7315497029) (lf 68726792429613) (lf 3277149))) (node (node (node (lf 92919001391241) (lf 125356540198966) (lf 92919001391241) (lf 92919001391241)) (lf 132503030849681) (lf 120960776315090) (lf 2056419)) (node (lf 100615582834823) (lf 16845873339) (lf 1008927827197329612) (lf 141304359002353)) (node (lf 1008911880453030032) (lf 55531042021381) (lf 55531981545509) (lf 3162411)) (node (lf 483375) (lf 6376005711) (lf 1135039063399170220) (lf 3260781))))) (node (node (node (node (node (lf 155655) (lf 3244399) (lf 155655) (lf 155655)) (lf 12483674284) (lf 7449862223) (lf 62129856897071)) (node (node (lf 95117487743109) (lf 116561118134336) (lf 95117487743109) (lf 95117487743109)) (lf 132504104607917) (lf 52232641470487) (lf 1728691)) (node (lf 118209782145171) (lf 9224227824150620029082) (lf 1826911) (lf 141304358772929)) (node (lf 1315075283132653572) (lf 125908377182341) (lf 59380406452260) (lf 3326251))) (node (node (node (lf 13221568645) (lf 123154966773776) (lf 13221568645) (lf 13221568645)) (lf 12684992653) (lf 7583965263) (lf 140203773452463)) (node (node (lf 44533509398537) (lf 125358687682646) (lf 44533509398537) (lf 44533509398537)) (lf 12550856883) (lf 123709622509781) (lf 16980599003)) (node (lf 119309428007049) (lf 12953575611) (lf 15101321431) (lf 3293443)) (node (lf 30239321546759) (lf 127007486173319) (lf 60480052314150) (lf 3309885))) (node (node (node (lf 10134610055) (lf 138548666662936) (lf 10134610055) (lf 10134610055)) (lf 16040452263) (lf 132505178595473) (lf 141303419363565)) (node (node (lf 10403111059) (lf 139653412798566) (lf 10403111059) (lf 10403111059)) (lf 105015777091751) (lf 14832853203) (lf 139105067180253)) (node (lf 12819112087) (lf 35738221944865) (lf 53332555735073) (lf 3211543)) (node (lf 127005338427527) (lf 745551) (lf 128108541542568) (lf 3260747))) (node (node (node (lf 22541666230281) (lf 117659019165736) (lf 22541666230281) (lf 22541666230281)) (lf 62126769446953) (lf 14430150867) (lf 1007715)) (node (lf 47832446984211) (lf 12953526441) (lf 68725718556749) (lf 141304358985919)) (node (lf 1297089473536073744) (lf 9445602264933327044768) (lf 9445746397716005191840) (lf 3195173)) (node (lf 97318121808009) (lf 15906513101) (lf 132507057823949) (lf 3293535)))) (node (node (node (node (lf 1204359) (lf 3342703) (lf 1204359) (lf 1204359)) (lf 7315267629) (lf 14027448519) (lf 69826438291503)) (node (node (lf 112161729912964) (lf 126456722931776) (lf 112161729912964) (lf 112161729912964)) (lf 132503030800529) (lf 51682885648406) (lf 17114783927)) (node (lf 118209782145159) (lf 1423172670715281452) (lf 69825498701911) (lf 141303419248833)) (node (lf 11342749829) (lf 1630279) (lf 130307497435301) (lf 3260721))) (node (node (node (lf 882795696314450053) (lf 138548129792016) (lf 882795696314450053) (lf 882795696314450053)) (lf 1433647) (lf 6510223437) (lf 1144046262788145326)) (node (node (lf 6493974569610265067656) (lf 139652339056726) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 12685090981) (lf 123159866687700) (lf 16846119099)) (node (lf 972878684850667656) (lf 140200686117047) (lf 140202699612375) (lf 3211529)) (node (lf 56628540203047) (lf 126457663250566) (lf 131407143297191) (lf 3227973))) (node (node (node (lf 13355901063) (lf 1572928) (lf 13355901063) (lf 13355901063)) (lf 8781505959783715618958) (lf 132506252353681) (lf 132507191877809)) (node (lf 945853788618670227) (lf 7010591510958326464662) (lf 16846151899) (lf 139104127525053)) (node (lf 999903581619568790) (lf 4362469408) (lf 53332488618016) (lf 3326231)) (node (lf 1035927981531652230) (lf 1794255) (lf 68727060930661) (lf 3211601))) (node (node (node (lf 79790579942186610048679940) (lf 131952670539816) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 91882494582086001678942224) (lf 14430134419) (lf 811059)) (node (lf 10256777044238822162438) (lf 864792845495894168) (lf 123709890978005) (lf 140203773386943)) (node (lf 12953329809) (lf 6778626117) (lf 1859683) (lf 3326245)) (node (lf 8560118009301034123428) (lf 13758931085) (lf 132507057627309) (lf 3195235)))) (node (node (node (node (lf 2483101701) (lf 3309947) (lf 2483101701) (lf 2483101701)) (lf 7315365933) (lf 16040714439) (lf 13503584176538181550126)) (node (node (lf 13892722831) (lf 117661971955796) (lf 13892722831) (lf 13892722831)) (lf 1466419) (lf 119311441649815) (lf 2056315)) (node (lf 18143619768329) (lf 139101174472891) (lf 12913153249393756520526) (lf 1157564758318907584)) (node (lf 15369347237) (lf 6912925767) (lf 1062975421309026468) (lf 3195187))) (node (node (node (lf 4764803079) (lf 100065759117336) (lf 4764803079) (lf 4764803079)) (lf 7449468967) (lf 53331750395921) (lf 62129856946225)) (node (node (lf 7674638256168252850312) (lf 138553498501216) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 12617924772) (lf 1794139) (lf 68727731888189)) (node (lf 12550627475) (lf 12819325111) (lf 14967038159) (lf 3211535)) (node (lf 10847144912193109417990) (lf 5436399625) (lf 9076843046387410583718) (lf 3211591))) (node (node (node (lf 22541666164743) (lf 1867876) (lf 22541666164743) (lf 22541666164743)) (lf 62126769446959) (lf 1080987069898653840) (lf 141303419314385)) (node (lf 1243039678253383684) (lf 9076653869361651826838) (lf 9224371956933029675162) (lf 1139548160517701820)) (node (lf 1318945) (lf 141300197744801) (lf 141302345474265) (lf 3326235)) (node (lf 26940786647049) (lf 6241787981) (lf 68727060930605) (lf 3178845))) (node (node (node (lf 84122371432581) (lf 116560447045686) (lf 84122371432581) (lf 84122371432581)) (lf 132503030849705) (lf 50583239802948) (lf 2023651)) (node (lf 10268893319) (lf 3959840795) (lf 139103322218709) (lf 9445881521099197104318)) (node (lf 123705863905425) (lf 6778560517) (lf 15436906723) (lf 3260711)) (node (lf 8560118009301034107016) (lf 8707854109071898083468) (lf 139104127393965) (lf 3178861)))) (node (node (node (node (lf 565253) (lf 100065222246416) (lf 565253) (lf 565253)) (lf 15906250925) (lf 16040714383) (lf 140203907735759)) (node (node (lf 113811198697607) (lf 131955623329876) (lf 113811198697607) (lf 113811198697607)) (lf 1378133375436873746) (lf 9076798002144061571222) (lf 8523833435)) (node (lf 119307817394327) (lf 139101174472877) (lf 140202833862875) (lf 3195139)) (node (lf 1368103) (lf 56630687883271) (lf 61029808136231) (lf 3178813))) (node (node (node (lf 4765048839) (lf 123155503644696) (lf 4765048839) (lf 4765048839)) (lf 11879702671) (lf 62128917192721) (lf 62129789829168)) (node (node (lf 417811) (lf 138553766936676) (lf 417811) (lf 417811)) (lf 3691397158) (lf 6376087635) (lf 68727664771132)) (node (lf 10805797015) (lf 140200551833775) (lf 1843297) (lf 3277077)) (node (lf 100616656707719) (lf 5369282568) (lf 128108608659625) (lf 3342663))) (node (node (node (lf 1140924421) (lf 2080894) (lf 1140924421) (lf 1140924421)) (lf 62125695672361) (lf 5704933395) (lf 8892402629997261095088)) (node (lf 47830433718291) (lf 12416639129) (lf 68725718605909) (lf 69827176546398)) (node (lf 53330676293649) (lf 7121298999747529801888) (lf 141302345441489) (lf 3277089)) (node (lf 26391030824968) (lf 7315628109) (lf 13429734148748914294828) (lf 3293533))) (node (node (node (lf 684626317392527492) (lf 126456051843126) (lf 684626317392527492) (lf 684626317392527492)) (lf 106114751766697) (lf 118761551708356) (lf 2056403)) (node (lf 118207768879239) (lf 12819325083) (lf 1135030266232520916) (lf 141304359002337)) (node (lf 1351717) (lf 11953940565911115702276) (lf 59930162274341) (lf 3195179)) (node (lf 163831125229612) (lf 7449747535) (lf 1135037413527748780) (lf 3309933))))) (node (node (node (node (node (lf 141838207991812) (lf 3260783) (lf 141838207991812) (lf 141838207991812)) (lf 1417261) (lf 6375989263) (lf 69826572574799)) (node (node (lf 112709673787525) (lf 117660629778496) (lf 112709673787525) (lf 112709673787525)) (lf 132503030833297) (lf 47834326425623) (lf 1126035161941164210)) (node (lf 12282159239) (lf 1548349) (lf 53332690034775) (lf 141304224686305)) (node (lf 1315106069726666756) (lf 116561924366468) (lf 125909316706469) (lf 3178801))) (node (node (node (lf 11074117765) (lf 125353990062096) (lf 11074117765) (lf 11074117765)) (lf 15906349229) (lf 5436465169) (lf 131407143362735)) (node (node (lf 44533509529617) (lf 126458199326806) (lf 44533509529617) (lf 44533509529617)) (lf 12282388627) (lf 119311441764505) (lf 16980598971)) (node (lf 828750302635278472) (lf 140200686117051) (lf 140202833862863) (lf 3318163)) (node (lf 56628540153895) (lf 127008023044231) (lf 128108608643271) (lf 3326269))) (node (node (node (lf 11208351879) (lf 139648178307096) (lf 11208351879) (lf 11208351879)) (lf 12819226767) (lf 132506252353741) (lf 132507192107217)) (node (node (lf 12013723795) (lf 138554572243056) (lf 12013723795) (lf 12013723795)) (lf 105015777091735) (lf 16846135515) (lf 139105067180221)) (node (lf 14966513807) (lf 35738154827808) (lf 53332622934096) (lf 3227927)) (node (lf 127005875298439) (lf 181425459019852) (lf 131957033582760) (lf 3293515))) (node (node (node (lf 1677860873) (lf 123156577386536) (lf 1677860873) (lf 1677860873)) (lf 62125695639569) (lf 14698586323) (lf 1007699)) (node (lf 47832446984199) (lf 12953526425) (lf 12839366271999406669900) (lf 141304358887615)) (node (lf 10805780625) (lf 9445602263833815416992) (lf 9445746397716005126304) (lf 3227941)) (node (lf 128105521160357) (lf 14027432077) (lf 132507057823917) (lf 3318163)))) (node (node (node (node (lf 9798992004) (lf 3252619) (lf 9798992004) (lf 9798992004)) (lf 4094009381) (lf 14966989007) (lf 13503584177088541540430)) (node (node (lf 1216014783430647814) (lf 131954281152576) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 132504104607889) (lf 47834259308566) (lf 16577781975)) (node (lf 1253401) (lf 1423205656064114732) (lf 69825498701903) (lf 1157564759124345056)) (node (lf 15369314469) (lf 5839118407) (lf 1062977070778040516) (lf 3309873))) (node (node (node (lf 1105927) (lf 139647641436176) (lf 1105927) (lf 1105927)) (lf 3288719399) (lf 7583965261) (lf 1144045712428351662)) (node (node (lf 7674566190327676371080) (lf 125359358771296) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 103366442500260) (lf 119311374647448) (lf 1144052860663316666)) (node (lf 7969822190145161576584) (lf 12953575599) (lf 14967070935) (lf 3227913)) (node (lf 56628540137479) (lf 126458200121478) (lf 9076870068535266394310) (lf 3293509))) (node (node (node (lf 13356032135) (lf 1736788) (lf 13356032135) (lf 13356032135)) (lf 1450033) (lf 1080987069898670284) (lf 132507057856721)) (node (lf 5704458259) (lf 9076653869361651925158) (lf 14967070875) (lf 1153060609606910172)) (node (lf 999903581619568782) (lf 35738154827808) (lf 123710025212121) (lf 3162395)) (node (lf 1384489) (lf 14631420108) (lf 62129722662989) (lf 3293521))) (node (node (node (lf 84122371432583) (lf 138549740404776) (lf 84122371432583) (lf 84122371432583)) (lf 91882494649641645491191824) (lf 981902380739747986) (lf 679987)) (node (lf 10268893331) (lf 1531963) (lf 139103322218715) (lf 9445881521099734106334)) (node (lf 15100813457) (lf 5167947781) (lf 6913040483) (lf 3162407)) (node (lf 8560081976655523119240) (lf 15906611405) (lf 139104127590605) (lf 3228003)))) (node (node (node (node (lf 4630585349) (lf 83572547584016) (lf 4630585349) (lf 4630585349)) (lf 11879686309) (lf 13893165199) (lf 140203907735783)) (node (node (lf 113811198713999) (lf 123159530176596) (lf 113811198713999) (lf 113811198713999)) (lf 3959873587) (lf 118211661586583) (lf 8523849851)) (node (lf 2214797321) (lf 16980091067) (lf 12913288357932669026382) (lf 1157563658807279808)) (node (lf 125905692565637) (lf 5839052807) (lf 1062977070777794724) (lf 3227955))) (node (node (node (lf 1543626759) (lf 105563317338136) (lf 1543626759) (lf 1543626759)) (lf 495422350444249102) (lf 7584096337) (lf 62129856716849)) (node (node (lf 7674638256168252833928) (lf 139653010145376) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12617973924) (lf 6376104027) (lf 68726792364093)) (node (lf 14698111123) (lf 140200551866551) (lf 17114587351) (lf 3178773)) (node (lf 100617059377319) (lf 5369282628) (lf 9076870068535266164902) (lf 3227975))) (node (node (node (lf 1677795335) (lf 1884262) (lf 1677795335) (lf 1677795335)) (lf 62125695688721) (lf 1728595) (lf 141303419314353)) (node (lf 151738241925124) (lf 9076653868811560468630) (lf 1810525) (lf 1153060608667254972)) (node (lf 35736342700049) (lf 106115557105825) (lf 123709890961569) (lf 3178785)) (node (lf 26391030841380) (lf 7315529805) (lf 62129722466349) (lf 3195229))) (node (node (node (lf 92918464454789) (lf 117659958689846) (lf 92918464454789) (lf 92918464454789)) (lf 106114751783057) (lf 121510599237829) (lf 2023635)) (node (lf 12282175639) (lf 549472143847866394) (lf 139103322218701) (lf 9445881518900173848766)) (node (lf 123708011454617) (lf 55531042086981) (lf 1876069) (lf 3309863)) (node (lf 385069) (lf 1695823) (lf 1135039063399366828) (lf 3195245)))) (node (node (node (node (lf 4630814725) (lf 105562780467216) (lf 4630814725) (lf 4630814725)) (lf 12684992677) (lf 8781650092566125265038) (lf 140203907735727)) (node (node (lf 13892968591) (lf 138552693194836) (lf 13892968591) (lf 13892968591)) (lf 1499315) (lf 9076770979996205891734) (lf 8523833403)) (node (lf 101715094462601) (lf 16980091053) (lf 15101321435) (lf 3227907)) (node (lf 30239724216359) (lf 12027736550504854511622) (lf 60480052543558) (lf 3195197))) (node (node (node (lf 10134560903) (lf 125354526933016) (lf 10134560903) (lf 10134560903)) (lf 16040468655) (lf 101553901350691461298487312) (lf 508967238280806448)) (node (node (lf 679955) (lf 139653278580836) (lf 679955) (lf 679955)) (lf 3691397142) (lf 8255168603) (lf 563017030879117372)) (node (lf 10805797007) (lf 17114325175) (lf 53332690051153) (lf 3293461)) (node (lf 127005875314855) (lf 5369266184) (lf 132506789404841) (lf 3162443))) (node (node (node (lf 22541666164741) (lf 100066832859176) (lf 22541666164741) (lf 22541666164741)) (lf 35737416605713) (lf 6107619411) (lf 9445818464107209818288)) (node (lf 30238247673863) (lf 106115288719529) (lf 53332555767885) (lf 8523825262)) (node (lf 1297071879269580816) (lf 9445602264933595545776) (lf 141302345441441) (lf 3293473)) (node (lf 92919941079177) (lf 6241755149) (lf 13429788193594314162220) (lf 3211615))) (node (node (node (lf 756683911430455428) (lf 131953610063926) (lf 756683911430455428) (lf 756683911430455428)) (lf 97318390276241) (lf 120960574963908) (lf 2056371)) (node (lf 118209782161559) (lf 16845889723) (lf 1135030266232520908) (lf 141304359002305)) (node (lf 24741763391493) (lf 125908377247941) (lf 59380406698052) (lf 3244331)) (node (lf 1433773) (lf 6375989319) (lf 1957999) (lf 3342701))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x122a466c3950915 0xb52467c39b0a16 0xb42166c2cd0cf2 0x1a5c37042d5853e) (w 0x234e22c848c91a3 0x235635c866708e9 0xc9e19383310409 0xac246bc6670dc1)) (q (w 0x14cc24c48d985ce 0x19b416048db8d16 0xe5424848dd8b46 0x19e434185b091bf) (w 0x238e30086de91c3 0xad40c781890bf1 0x1bba472c68507d6 0x11ea473c6770cfa))) (q (q (w 0x19a415f48e988ce 0x23b6337848c91d7 0x23be367867d08f5 0x1272478c6a30d9d) (w 0x23d607c88f38d16 0x3a47bc6970d79 0x128247cc0ef01ea 0x1dd224dc49b0cee)) (q (w 0x5c444844a19012 0xb9c4304775916a 0xcbc10248fb85d2 0x15bc2cf48fd864a) (w 0x1a8c37f86d291ff 0x240e40987c09203 0x1fee3ed88090ff5 0x1b4a0a4c3330291)))) (q (q (q (w 0xc6c48049058d46 0x1a8c18f86d2920f 0x812485c6fd1213 0x19ac2c1490d8682) (w 0x1a3419f82d0921f 0x218417188729223 0xb84175885e9227 0x244443949139226)) (q (w 0x1a5c36e49159126 0x2466292849c922f 0x122c48dc6670db9 0x5260b48148923b) (w 0x23ec41982e5106d 0x248634b86de923f 0x2412491c6a30da1 0x204c3a849258dfa))) (q (q (w 0x249e0c482048ea3 0x3aa494c6790561 0x9f4102492b8e8a 0x24be1758848925b) (w 0xd9a119c2330579 0x172c36a49318516 0x178c36b493389ae 0x1c9e393874a926b)) (q (w 0x1f1a3a5c67f0da1 0x7f41e387830fce 0x24e630f8204926f 0xac249dc315063a) (w 0x102448e493d8546 0xa2c1af44038806 0x247618d86d28813 0x5a449fc33306c9))))) (q (q (q (q (w 0x7f439587849283 0x250e232847a8f0b 0xb324a2c68d05a1 0x25261958947837a) (w 0xd7a4a5c33302a1 0x253618d8189064e 0x23d24a7c6a70409 0x203c3a348f58a6e)) (q (w 0xba416e885e8e8f 0x254e171884a92a3 0x8123a6c72b0e99 0x6dc1664955842e) (w 0xcde19b820492af 0xb424acc4e11089 0xa2c0fa495b8656 0x257e2b7858292bb))) (q (q (w 0x126a4b0c5cb0dad 0x1a7437049638a4a 0x259e35284d492cb 0x15824b4c169024d) (w 0x1a34169496b89ee 0x1e0e3c181fc92db 0x15a24b7c4f51249 0x1b8a4b8c16b0a56)) (q (w 0x18042cf49738c02 0x14ac4a549758ade 0x1a4c169494b82e2 0x3ec078800e92ef) (w 0x25ee0aa834e92f3 0x9a41a7497d849e 0x1ab6356868692ff 0x26061e389031005)))) (q (q (q (w 0x19a437049838c22 0x1bba4c3c2bd130b 0x1a440b49898d46 0x2636407871e9317) (w 0x17ea4c7c0070efe 0x26462c785930446 0x11fa4c9c31f0409 0xacc15b86850d96)) (q (w 0x265e26b847e932b 0x1f0a4c9c3171325 0x26361e38007131a 0x16024ccc67f0df1) (w 0x1434245499b8cca 0x267e2f78590933b 0x332394c72b0e51 0x20443df472b8546))) (q (q (w 0x268604183c70e62 0x268e23a866b0afd 0xac419a821f0409 0x269614f82d50566) (w 0x8124d3c2a50d0d 0x116424549a9854a 0x26b634b86b89357 0x11d24d7c6a50d0d)) (q (w 0xdc444549b18cde 0x21ec2e6887e9367 0x26de21b854c936b 0x196c20685ed079d) (w 0x87432c49b98cc2 0x78c0e449bb8cc2 0x1aac10241e38472 0x26fe2ea86ba937b)))))) (q (q (q (q (q (w 0x2706330824f069d 0x4624e1c26503b5 0x10f42a549c581b2 0x27261b88474938f) (w 0x1a4e5c4210a99 0xd8a38fc7210e3e 0x17f2390c2410472 0x17f632d866107ca)) (q (w 0xeea356c46b0d59 0x1e1440649cd80d6 0x200c409871c939f 0x21ea4e8c611000e) (w 0xf6c35c49d386e2 0x275e035884893ab 0x70c4ecc9a905a1 0x277614f82ae93b7))) (q (q (w 0xef24efc1bb0409 0x278e03589e1886e 0x15324c7c98f03f9 0x10dc1db49e58872) (w 0x1dfe3bf81fc93cf 0x15fa4f4c66d0579 0x1f0c1e349eb8cca 0x27b618982048f87)) (q (w 0x11d44f7c6670d79 0x27ce1b883b693e3 0xad24fac21f0561 0x17c42c849f7852a) (w 0x27ee0ad884c93f3 0x1a4fec4df08e9 0x1be238cc71b0e32 0x27fe354871b8a62)))) (q (q (q (w 0x462500c5050a91 0x1a8c3784a0381be 0x281e33782c0940b 0x123a504c3850b25) (w 0xbec1904a0b8cde 0x173435c4a0d844e 0x284619f86f8941f 0x1a1a3a7c8110e9d)) (q (w 0x1be2509c469054e 0x6fc4304a158672 0x99442c4a1790e6 0x286e03a80ae9433) (w 0x2d405683e7089d 0x287e03d80b4943b 0x1272510c0530779 0xc043434a2388ca))) (q (q (w 0x240c3ef43018606 0x240e28c8303878e 0xd3a50ac6ab1429 0xc644f64a2584c6) (w 0x87e10f832093db 0x11f250fc28d143d 0x5541a54a2788ca 0x19841f2865a9453)) (q (w 0x28b603581da9457 0x123c517c66b0b3d 0xd8413b89ec9463 0xa0c1934a3386ca) (w 0xaba51ac36106ce 0x874368867f042e 0x28e604980b4946f 0x81251dc6010db9))))) (q (q (q (q (w 0x8641494a3d8c4a 0x28fe1b28361047e 0x127a520c5210931 0x290e349810508da) (w 0x29161b38217056d 0x1a4c19685230de5 0x292629586f2948f 0x1682525c3690b29)) (q (w 0x36448a4a4d8ade 0x13402782d2922b 0x29460be82b6949f 0x18b2280c5010ac1) (w 0x183449b4a53882a 0x19ac2d14a558c16 0x29662b985b094af 0x293252dc4c90275))) (q (q (w 0x8c1594a5d8c02 0x9e41b24a5f8262 0x298e332859e94c3 0xd841b3828511f9) (w 0x299e220856894cb 0x15a2534c5250ad1 0x1aea535c4410a42 0xe342dc4a6d8b9a)) (q (w 0x1612538c5ff14df 0xbe410f4a738b9a 0xefa10fc2b30562 0x29de0348a758876) (w 0x23f453cc23906c9 0x23f253dc31913da 0x29f61b083670506 0x23f413b80930499)))) (q (q (q (w 0x29f418c89ed14f6 0x29fe33f82b094f7 0x11d426b8a818da6 0xca414282049507) (w 0x2a161b083670646 0x168a543c1c3059d 0x123a544c56f072a 0xe342d14a8b94ae)) (q (w 0x1a3419682ce951b 0x2a462528a22951f 0x291a549c023056d 0x295c2454a478e0a) (w 0x178c3684a57872a 0x2a5e1ca848e952b 0x16d24aac23b12a9 0xa844aa4a998086))) (q (q (w 0x2a6e1b382b1056e 0x234254ec38d0779 0xd6451c4a9f8a0a 0x2a8e52885849543) (w 0xaca552c683055d 0xf942b54aa78d06 0x2aae1f9808c9553 0x16d2394c729000d)) (q (w 0x2ab62b985bb0d1e 0x27b2557c069077d 0x10ec3214ab184f2 0xca453c82ce9567) (w 0x2ad60e382d294f3 0xd9c1b2832913d9 0x2ae61ca85a4956f 0xc8219bc33d066d))))))) (q (q (q (q (q (q (w 0x6641594abb8406 0x2afe12282ce957b 0x1a34351833d0de2 0xb5412082d29583) (w 0x1a9c1028ac3853e 0x1a445434ac58ce6 0x2b1e34882d4950f 0x23ca4fac9f50565)) (q (w 0x180431e48f38a46 0x2b2e1838a509593 0x20aa566c5ff0df1 0x1a1a567c26504c6) (w 0xcdc16a4ad185f6 0x2b562b785a295a7 0x2b5e2e586950da1 0xa4256cc6950da9))) (q (q (w 0x2b0c4d24adb842e 0x2b4e3468ad2934b 0x2b76196868d05a9 0x264a56fc3950775) (w 0x1bc2560c29f1582 0x99c44e4ae1937a 0x23f41b24ae39042 0x10ec40b4ae582e2)) (q (w 0x2ba627a847a95cf 0x1592575c23f1379 0xc541024aed8a0a 0x15cc2d74aef863a) (w 0x2bce2ff85b895e3 0xb3257ac02508f9 0x187c4de4af78656 0x244257cc6f70de6)))) (q (q (q (w 0x2be257dc29f01ee 0x1a2430b8a15121a 0x2adc5588a8495fb 0xc641428366950b) (w 0x2c0633d859495ff 0x26f410283390de5 0xc6c54d83609607 0x1bd433986f69537)) (q (w 0x1bde1b888bc8deb 0x2c1601382210335 0x2b72506c6c71419 0xb7457d4add85b2) (w 0x2c1e2538a2695f7 0x28da4a4c1071291 0x1a444ed4a37863e 0x2456071891493b7))) (q (q (w 0x100a53ec16d14f9 0x5b453d44038a26 0x1c96392800694f7 0x1a38ec71d000d) (w 0x1dec0fe40078e46 0x1dee3be81fc8e47 0xa720fec78103f9 0x1e6414e477d8f2e)) (q (w 0x1e563ca829c8f03 0xa723cbc79b0539 0x1efc1e3429d8f26 0x1e663e083c68f27) (w 0xf1a3cdc7c5078d 0x1f241e347bf8f8e 0x118e3e98462878f 0x15c23e0c7ef0ae1))))) (q (q (q (q (w 0x1fb42b847c58fe6 0x1f263f885708f8f 0x1a822b8c7eb0ae1 0x20443a146a1902a) (w 0x1dbe408876e8e87 0x20023d9c8110f65 0x204439147d39022 0xa76408829c8e47)) (q (w 0x15c23c9c8110f25 0x204c39c45719022 0x1d9640987648e73 0x1f5a3cfc8130f3d) (w 0x204c3fb47d79026 0x1c76409871c8fd7 0x1e523bdc8130ef5 0x204c3cc47959026))) (q (q (w 0x1f1e40987c68f33 0x1cea397c80f0e5d 0x203c3b3473b901e 0x1dce40787728ecf) (w 0x1eda3d6c80f0f59 0x203c3be47b7901e 0x1f0640787c08efb 0x201a3b4c8090ed1)) (q (w 0x202439947ed9012 0x1e36404878c8e67 0x1a3dcc8090f71 0x20240fe40079012) (w 0x1e6e404879a83fb 0x1d7a39fc7e70e7d 0x1f9c3d7475f8fce 0x1eee3f387ba8f5f)))) (q (q (q (w 0x1f723e7c7e70f9d 0x1f9c3f247dd8fce 0x1c963f387248fcb 0x1db23dfc7e70f7d) (w 0x1ea43aa476d8f52 0x1de63d487788eab 0x1e9a3a0c7a90e81 0x1ea43b047a78f52)) (q (w 0x1e463d487908ec3 0xb3216fc2df1291 0xb944a647a993b6 0x1b042e585948fcf) (w 0x27d4011819a8fdf 0x1a442da47f18566 0x1b4a3fbc1bf0fe7 0x19f4400c5f9044e))) (q (q (w 0x23bc23d848107d6 0xc84158480789ea 0x202633f86ab13ea 0x63c407c2a30565) (w 0x204e19b89449023 0x205613485cd1565 0x160c10683db126d 0xe5c38f49458b02)) (q (w 0x123424884611293 0x276e134834c929b 0xa7c584c18d0565 0x200640086ce9617) (w 0x3a586c4410ac1 0x2c4623d8b0f88d2 0x2baa589c06503b9 0xd8437986f50432)))))) (q (q (q (q (q (w 0x1a2c29b833306ca 0x2c4e1338b1295d7 0x1b7a58ac36908fd 0xa5415f4b178bfe) (w 0x2c6e0ad89b69633 0x2b258ec421016d 0x1ae258fc23b048e 0x2632590c5810cca)) (q (w 0xefa591c45d08b6 0x275c1b88b25886e 0x10cc2a64b27909e 0xadc0be85829653) (w 0x17e2595c4750cd6 0x2cbe1f78b2d8446 0x19e436886d3055e 0x14142514b318ce6))) (q (q (w 0x1b4c10e894e9667 0x6a44c7494f8dae 0x1a8c3794b358346 0x2ce62ff863c966f) (w 0x2cee4918a050b96 0xb3c0be819d03ad 0xc3a59ec29f13ba 0xac259fc7230f3a)) (q (w 0x9dc1024b418542 0x14c05b4b438506 0x73c0be8b0503ba 0x2d1e06d871e968b) (w 0x2d2633682971289 0x15bc30081a70b41 0x2d3614b87849697 0xf1a5a7c50912c9)))) (q (q (q (w 0xad25a8c4290866 0x7740be8b199632 0x4ca5a9c1170222 0x19f424f40c18182) (w 0x150c31b86e296ab 0x1b7c34f878496af 0x2d665a7863716a2 0x3b25adc1a71499)) (q (w 0x190a5aec0070e92 0x2632499c54d1266 0x1a2c59d4b5f81b6 0x2d8634a86d29677) (w 0x151c5b1c6e109ae 0x15b42e485b096cb 0x73c0ce81d10b02 0x2da614b898e96cf))) (q (q (w 0x2dae0ec82bd0306 0x18c42ff863516cd 0x18ec56b86de96cf 0x226c3478b6695af) (w 0x16025b6c899034e 0x36c3368b6b03aa 0x2db416182bd01be 0x97412988990c6a)) (q (w 0x2dbe132834e96db 0x2d725b8c0070e91 0x76c06880cf0072 0xb644254b738232) (w 0x2dde37f885c96eb 0x2cf634982d91679 0x2c625bcc111057d 0x1ff42f04b7b8222))))) (q (q (q (q (w 0x2c8c23a4b7d8f7e 0x33c06f872896ff 0x1ca25c0c11901a2 0x2e045c1c05f00aa) (w 0x143c1e34b85819e 0x2d442a6854b09be 0x2e265a78b85170f 0x1ca414b80db057d)) (q (w 0x6040d2819f0f0a 0x2e2e0ee81db0306 0x36c5c6c299057d 0x2e3c5c18b8a971f) (w 0x2e2e5a98b889707 0x4cc2a089b105ed 0xc4434f80050dc2 0x1de43d38785036a))) (q (q (w 0x173c2be83c70eaa 0x2cf24d8c213169e 0x2e4643d8b3d8656 0x26c60ee89b103b5) (w 0x181c3048b91022e 0x10dc32186410c02 0x256a5c8c3430d62 0x1a4c14f82d90216)) (q (w 0x154067872892b7 0x2d3c5c38b7300be 0x2e1e4278b8b1722 0x2dda5c8c13305ed) (w 0xb641584b93970e 0x21dc5cbc29f172b 0x2e4c4568b8b9716 0x11d25c9c6ff109e)))) (q (q (q (w 0x14242a44b9989b2 0x6d40eb4b9b89b2 0x154067871e973b 0x10a43e18b7300be) (w 0x2e2a5b9cb9b0866 0x2cda5c3c84f170e 0x2e7e3458b8b8a6e 0x25825d0c68b166d)) (q (w 0x25862a6864309ae 0x258259dcb3b10b9 0x2e965a98ba3886e 0x2e9e19583331105) (w 0x1b4c5d4c6a310b9 0x2e945d38b3a9757 0x2eb616c89dc9677 0x17e41118ba510ee))) (q (q (w 0x1a8c49186d307de 0x18c45c38b3b115a 0xfbc2fc4b3b9726 0xafa5c9c6d1170f) (w 0x45c0ed4ba58cde 0xcfc16b819d175f 0x2d4c439829f0216 0x2ec60ad88870d16)) (q (w 0x2ec45d9c4371265 0x6d25d8cb3b0d46 0xf1c4d8877900aa 0x143c30086090b9e) (w 0x10dc5b28ad70c86 0x224c5a98baf169e 0x26c6358815b1116 0x2e145a88b9b10b9)))))))) (q (q (q (q (q (q (q (w 0x21745b9896095af 0x1c544d8896115ae 0x213c318853d1762 0x14c0ee49619676) (w 0x1a9c36949b182fa 0x2cee048800e95af 0x4245b2c103001d 0x2d4c59e884a96e7)) (q (w 0x14dc1998ba0975f 0x27ea5dac6ff1763 0x1cf25d7c851175e 0x6c06b80df000e) (w 0x1ac08c81dd171e 0x85c0cd4bb788e2 0x2eee1f6808c9773 0x2d044ee8b431689))) (q (q (w 0x10f440c884b05b2 0x25845d78bb70842 0x1e4c3ea84ea968b 0xf7420284b7177b) (w 0x15342a586430c82 0x20725dfc4710d62 0x10f45a2816d167a 0x25845d78bb7177e)) (q (w 0x2cf6015838892c3 0x18c429e87151745 0x2cf24b0c961175e 0x1a8c5d94b4587d6) (w 0x2ece0d385a29747 0x2e8c4b04bb78ade 0x1b4a4b0c851175e 0x14b41e74ba387de)))) (q (q (q (w 0x2efe2be8642975f 0x1ac21b83bf03ba 0xc1c1a7884c9783 0x25864b0831b13f6) (w 0x2d9c5e1c6690579 0x2d225b3c6e30dc2 0x36416182bf03a2 0x2d26282850f0946)) (q (w 0xb0c5e2c1a50e51 0x1ac1b883be978f 0x2c9e0e78b269793 0x2da25e5c1a50581) (w 0xb0c15f80d1034a 0x2c9c42a4b69971e 0x2f3637f8362964f 0x21725e7c6ff166d))) (q (q (w 0x2f360aa89fb179a 0x2f325e8c5cb0c75 0x2f364fd885d0666 0xd725e9c33306c5) (w 0xb641684bd585b2 0x2f664ad884a97af 0xcac5ea4bdb93f6 0x5b44ad881c97ab)) (q (w 0x2f7e480885c97bb 0x278a5f0c31b1099 0x151c5a78b49071a 0x215c347825316ae) (w 0x2d5e1278bcd1696 0xb045a3c0df168d 0x2f8c14c80d697c7 0x2f8e39d81d90306))))) (q (q (q (q (w 0x1a3c5ab854116cd 0x212c5e68b4b10ae 0x2154428846517aa 0x2584127815513f6) (w 0x1ac08c4b57964e 0x15341b4899696cf 0x2f960358437077e 0x2c9c4288be788ca)) (q (w 0x4340074b5796ae 0x221c4fd8be697d3 0x9945938b570636 0x13844d6496192c2) (w 0x21d444089b5164f 0x94c0888b6896af 0x17342bf4be784ba 0x227c5b6892097d7))) (q (q (w 0xd9c16c8b5717ce 0x1b64387824f02aa 0xd9a5f6c53d0c62 0x18c45ab82d917ba) (w 0x2db431d4bef849e 0x22642e68b5916db 0x2fb45f78b89113e 0x1c3c12e825304ce)) (q (w 0x2d6629e86310db2 0x2ada5f6c4e10a99 0x99c5ee82d9049e 0x2fbe34b8a6c956f) (w 0x2d5a5f8c89f1132 0x2e2255bc631156e 0xc1c5f88ab717ce 0x18c436c870f16b2)))) (q (q (q (w 0x17345934ab78a7a 0x2adc448888b110a 0x1e741864ab784ca 0xbcc5abc723164f) (w 0x13845acc6c10d72 0x220443d8b898b9a 0x5545d3835d05b2 0xbcc3c28b5097cf)) (q (w 0x1b0435c854d0d32 0x21ec2e684e117e3 0xcb43874bf39102 0x2c825fac36706ba) (w 0x2fd25fbc5cd09c2 0x14f45f982d917ba 0x9745f382670c62 0x2584127826504a6))) (q (q (w 0x2ade4b08ab7109e 0x13842a686390d81 0x213c5ed830710b6 0xb0255bc961156e) (w 0x74435c86690222 0x21542708bf70b9a 0x1a645a84be790b6 0x13842a686390d72)) (q (w 0x2f9e5f38b8510b6 0x7540e88be30efd 0x1b0435c8b2105e6 0x2fcc2a28b6c97e7) (w 0x22642e6825d04a6 0x161400e871e97e7 0x2e3c15e81d1034a 0x2d443e18785052e)))))) (q (q (q (q (q (w 0x138c26d8b6d0852 0x22642e68bf317e2 0x94c55b8be7113e 0x221255bc96104ba) (w 0x2adc448888b1712 0x2584132825304ba 0xbcc3c98b26956f 0x1ae421484330d32)) (q (w 0x17340c086430d82 0x21545b6c4e117ee 0x1e0a5c4c34310b6 0x2e225f3c19f052e) (w 0x22625c4cab712c2 0x2e2655b8b891782 0x2fc60ad8b6d1115 0x2fc442a834d16d9))) (q (q (w 0x56c1a64b6d90b6 0x2e245b6888517e3 0x215a55bc961156e 0x16bc1e387290732) (w 0xe3420083750cf6 0x14dc4f183bf0df2 0x21744eb868b0666 0x73c4688b8f0b92)) (q (w 0x150426d84e30c62 0x15145ed863b0bfe 0x94c12e85cd16b2 0x2f944fd885b04ca) (w 0x1b7c4814b6d88ca 0x25845b688549713 0xa5c3384961956e 0x2db629a849a956f)))) (q (q (q (w 0x1daa5f2c69b0d79 0x2fd60c38bf38e4a 0x21525fcc68b0df1 0x258642889611782) (w 0x1b7a5b4c20d16d1 0x8c43714bc18462 0x2ff637f892297f7 0x2e8258bc695162d)) (q (w 0x1c245fe85eb064e 0xad414f82ec97ff 0xe40ec4c01856e 0x1f32601c0550232) (w 0x98c4264c058f32 0x177c3f58788980f 0x8341eb8c0984de 0x268c2a18bfb1817))) (q (q (w 0xc6c5e683711792 0x27ec0ac815b049e 0x2c8c5e58880981b 0x256c06881110cde) (w 0x2f24216842308ea 0x56c60686f71122 0x1e4c3fa85de981b 0x304610683d7181f)) (q (w 0x3044609c45b1391 0x30562a6854907f6 0x305460bc3711345 0x762606c961181a) (w 0x23f41b14c1580be 0x2d2260dc5eb1833 0x1b845e08543153a 0x17ac36886730d2a))))) (q (q (q (q (w 0x1c241b188fd169e 0x2f344eb885908ca 0x73c18d8bdb109e 0x275e4fd8155049e) (w 0x2f0254ec20d181d 0xe7a5a4c22f1786 0x25140ec856f007a 0x2d2413781f90412)) (q (w 0x14243cc87890f6a 0x1c0c5e94bcd87fe 0x3076391878697a7 0x742c24c1f84de) (w 0x25844eb885a9843 0x2c5c32f49d7981a 0x23f42f58b178da2 0x308e43f870906c6))) (q (q (w 0x19b4612c1d10579 0x177a613c57f0b0a 0xa5c15e4c29841a 0x30b639b80d69857) (w 0x1bec4c44c2f8e32 0x30ce19f8b369863 0x30d608c81d30581 0x308a610c1831841)) (q (w 0x2732611c31b17ba 0xf1c5e6872906ea 0x1ac08c80bb01be 0x2f36216850907f6) (w 0xd0c210824f1846 0x21fa611c43912b6 0x256c5ffc88317fe 0x1ca261bc31b0a0a)))) (q (q (q (w 0x8bc3ff81d90306 0xd0c1068c0b0bbe 0x30ee0be89f69873 0x30fe2c08c3d8ce2) (w 0x1ef2620c375185d 0x27340c1839f0e52 0x30fc2b78c410b0a 0x30e448184bd097e)) (q (w 0x1ac08c80bb01be 0x30dc216831b07f6 0x15242a68c230872 0x3b43a683c69847) (w 0x8b41374c379806 0xd2c3c982050f0e 0x3004183831f062e 0x2ec61b817d0412))) (q (q (w 0x43c035842d0232 0x14241fd8961039e 0x309c1ba898c9873 0x46460880bb01be) (w 0x258461c806b085a 0x15d261cc50907f6 0x262414f86870c2e 0x1194351868b0df6)) (q (w 0xec2be89cc987f 0x1fd43a180ed1806 0x46405d820d0bbe 0x1bec5d04c4380d6) (w 0x21cc61f8892988b 0x2dc261fc885111e 0x300c2c280ed06ea 0x2dc603581190176))))))) (q (q (q (q (q (q (w 0xd2a623c2451325 0x5f46008c49860e 0x30fc626cb711897 0x73c087842d1886) (w 0x10e461c850512c2 0x27341ba8718987f 0x9443098b5b073e 0x1fd43d987d3109a)) (q (w 0x2ec1fd820d0bbe 0x313e035811901be 0x17fc30b8b5b1119 0x224c37d868b1312) (w 0x31042c24c51911e 0x7445b54c538176 0x3144128825918a6 0x46405d80df189e))) (q (q (w 0x30e461f806b085a 0x30344b08c230872 0x275c2a685490a0a 0x220421c8bcc96d7) (w 0x1b7a5e6c34312b6 0x30e634f8c238c22 0x24dc0e885a31006 0x10b45b8857b0f32)) (q (w 0x42c251838d139a 0x304423288810d26 0x30b25b8c25904a2 0x309c1e9879306ea) (w 0x2f344488b71171e 0xfec28285091822 0xc6457c4b71913e 0x1c0c16c832d06be)))) (q (q (q (w 0x309e33685a2979b 0x5b457c831917a5 0x1c0c21c882d0666 0x3a616c68b049e) (w 0x313261fc10d020a 0x73c087842d1886 0x231c4658c2d1122 0x31044e64c2d8a0a)) (q (w 0x36406f84a3071a 0x30b403581190176 0x11945b888cb0d16 0x15242828b6b113e) (w 0x258460689d70a9a 0x9bc3c883c693af 0x1ae45e0820b0bb2 0x1a5c47b85090a1e))) (q (q (w 0x2dc611782c296d7 0x83460f82f116f1 0x2c843348c24981b 0x303435e4c258d72) (w 0x30361068c1f0d36 0x60c186871f0f41 0x37c33481d90d7a 0x2e3c16182bd022a)) (q (w 0x83460681fb045e 0x56c0ac8bdb184a 0x30961848936981b 0x23dc1058bc116d6) (w 0x1764284854d07f6 0x1842616c6970d72 0xec5c485790b46 0x33c0768c030072))))) (q (q (q (q (w 0x2f0461680650232 0x1efc405879b0e92 0x1a5c35c85d90a12 0xf1c5c2854d07f6) (w 0x1764284854d07f6 0x35a620c6970d72 0x1d24621c0ed0002 0x2ec3c9879b0e6e)) (q (w 0xfec61680650232 0x1ae42ec85090a9a 0x3092616cc410d2e 0x309610586971782) (w 0x1844626c56f0ce1 0x202c49b8b89052e 0x2ec3cd84630f7e 0x30945b580650232))) (q (q (w 0x82c2ec8c41185a 0x23dc28486b91782 0x15341fd89610d2e 0x2e2610586c096d7) (w 0x304c4814c258bb6 0x268a609c54d07f6 0x304c616c5d906ee 0x2f961848be49827)) (q (w 0x3b44e68b5b073d 0x2ec06b800106ea 0x3b6309806b0232 0x1ce43a187b30fa6) (w 0x309413787890f0e 0x27323a1c54d07f6 0x60c2be8b5d0076 0x310608c81d90176)))) (q (q (q (w 0x1ef4627c39f1399 0x15f406f8b5b0e52 0x76462080db0306 0x1a6435c806b0232) (w 0x31062a683fb1206 0x17641e989eb0d71 0x8c41178c4098a7 0x30342a68c530e86)) (q (w 0x1eec40680ec8e87 0x1e0c3c2873f0e4e 0x9445f2854d07f6 0x10e46068c250e86) (w 0x30342a68b6b1826 0x224a076c9d712c2 0x30342a447438a6e 0x3b64b089d701da))) (q (q (w 0x29324ebc03b0b45 0x230a5b5c231045e 0x31444484c0d8c2e 0x30962b785809827) (w 0x310616c89ed056d 0xffc628c4050b3d 0x46405d872898ab 0x216a62bc1d50306)) (q (w 0xc6c5cb4c598636 0x275e01c89d698b7 0xcfc34585370de5 0x224c4398c5d8d46) (w 0x742c14c5f9122 0xd8c199885c98c3 0x318e0aa89fb18b2 0x7543368c0b0b01)))))) (q (q (q (q (q (w 0x319608c8c3516e2 0x1982633c5371195 0x15bc2bf4c698c2e 0x6d403581d898d7) (w 0x1c6462b8c1498db 0xad260ac7f50ffe 0x310462bc8911326 0xc6c4ee4c41853e)) (q (w 0x2b744654c6f85b2 0xcf45024c7198de 0x224444788930c3e 0xf3a19ecc4118e2) (w 0x2ffc26183ef0a66 0x220c18d89011246 0x21fa5ffc88110e6 0x31c644088730e12))) (q (q (w 0x1ce43cc84df01ad 0x8b405d826f0f12 0x7540c18c410232 0x303a639c17d0412) (w 0x25142c081f907ba 0xf641ee858483f3 0x1f6c06784ea98eb 0x31de3e1879b0e3e)) (q (w 0x19944058bc11845 0x2a7461285810f7e 0x12dc2a08c7318ea 0xf7c4d04c738a1e) (w 0x60c5ae80370152 0x31d461b40378176 0x96c08c80bb006e 0x12dc2878c7300ca)))) (q (q (q (w 0x302201bc5410a7e 0x42c16b49a1841a 0x1b8261bc6931813 0x82460f8c738d3e) (w 0x1de46364c7997f6 0x1b741fe8611101a 0x300c61285810cca 0x152c5fd8c0b18f2)) (q (w 0x2b0c16c8c0698db 0x46406c86931882 0x19940fc4c0780ca 0x301c0be8b4f0dc2) (w 0x2f6c2a58c6d0856 0x3b4638803717f6 0x36c38e41f992c2 0x4643c48c0781be))) (q (q (w 0x8240ea818304de 0x745af8c349883 0x2a742c085850cda 0x20a5afcc0318ea) (w 0x1cc404780a907be 0x36c38e87190e6a 0x60c620811901be 0x143c5af820903aa)) (q (w 0xf7e2a0853f096e 0x19b42398b690afd 0x7440ea82c117c6 0x301c104826f0f16) (w 0x8240c1826f0f12 0x1e2e33286e08e63 0x31d44d08b698b02 0x1cc65a481590e62))))) (q (q (q (q (w 0x1b7440283fd0c21 0x36c332801d0e3e 0x30942c085851806 0x2d246058c4118ca) (w 0x1cc42a584391343 0x25840fc8b4907be 0x1cc45ed41f981da 0x1cc6076854112c2)) (q (w 0x1b5a5f1c5eb11f9 0x21fc18d8bdd1836 0x93c01b888110e6 0x2d241ef4bdd89ae) (w 0x2d740be8c0287bf 0x172c33f8c21056a 0x46436b86d30176 0x220443980650636))) (q (q (w 0x135c1ef803717ba 0x152c4d08c6c806f 0xad433f86d287bf 0xf7a5eec31b1343) (w 0x258401b854b0872 0xde39881f901da 0x312a0fcc3dd1539 0x56c1a181cf021e)) (q (w 0x1e644018c2287bf 0x31d42c08c250cca 0x12dc28781f907be 0xdc12880ed12c2) (w 0x30a43c287fe8e63 0x306e26c80d69817 0x7e65b48b4f03f1 0xf7c0fc83fd0dc5)))) (q (q (q (w 0x3b44b087310a96 0x223a01bc03702b6 0x23220fcc6fb0dfe 0x7e60fc88930e12) (w 0xb02398c31105ed 0x9bc14b8789180e 0x1c0c4654b69983e 0x7e60fc88c71122)) (q (w 0x258401b824f18c6 0xb6462c82b6980f 0x2ffc4ad8c5e9847 0x1a4c19e4c3583f2) (w 0x15fa19ec1f917fe 0x137c6174bff87ba 0x1c39e8c1b078e 0x46406d80df0e52))) (q (q (w 0xcf64e2833c9837 0x319c620c6170de9 0x312e46388cb1186 0x2d6a609c7431825) (w 0xccc62586f50bfe 0x2f74625c8cb18ce 0x5f40ea833d1826 0xc4219ec1f909ae)) (q (w 0x302c3ff82f70f4e 0x12ec25c820d1852 0x31d460d8b5f1842 0x2d9c0ec82bb045e) (w 0x16142398c2e96bf 0x304e38f87f91852 0x2d9c06d8c751806 0x30a43fd84ea9837))))))))) (q (q (q (q (q (q (q (q (w 0xf1460d80d11842 0x16023fdcc7516be 0x74c60a8c2913d2 0x31d45b380db0ff6) (w 0x301c19e8c351806 0xde4b080ed006e 0x275a19ec6fb10b1 0x119423f47fb8ade)) (q (w 0xf7e1ef803696bf 0x1dc46148c250369 0x2ec394871d0ffe 0x31d4601811303b2) (w 0x301e0ad825116ce 0x15bc3fa876f0369 0x7642c285831852 0x31d4603805f003a))) (q (q (w 0x3b44b083df1806 0xf7e01b825102b6 0x2e2e34586fb1715 0x5f4603cc49056d) (w 0x304e63a8c12982b 0x1f7427583c5189d 0x30a43fa87fd0f66 0x740ec8585034e)) (q (w 0x36c609805f01a2 0x30546018c7516ce 0x43c1ef82b905da 0xd0c0768961039e) (w 0xef201bc03702b6 0xff436e43df80d6 0x1aea3d9c50f0a96 0x1cda3eec5db0416)))) (q (q (q (w 0x1adc1a54c138f26 0x1aec2be83be982b 0x1c33487a3061a 0x2dc45c782bd01be) (w 0x15145ed8b6903f6 0x7440ea820902b2 0x15e433847a38306 0x27ac35d4b698d66)) (q (w 0x2f5e14f8bd69837 0x1e4c627c4230779 0x35c61787370076 0x1e8c631c1190176) (w 0x75427084db09c6 0x56c63147a38306 0x138c0ea81830f46 0x30ba3d1c4e109b6))) (q (q (w 0xac0074c638176 0x319e35b858498cb 0x318c00e8c150b09 0x13840ad8c0316ce) (w 0x258407680370f46 0x31c65ec884c98db 0xbdc3c487510265 0x83435b8c1f04de)) (q (w 0x161411782bb0cca 0x17c00e81d90b06 0xefa63cc0db18c6 0x318c00e8c7b8872) (w 0x300c5b38c7900ca 0x1f72601c4e109b6 0xafa3eec5db1336 0x4445b88c1f052e))))) (q (q (q (q (w 0x31c460181590fba 0x3b401b87a318da 0x280a01bc85512c2 0x6c0ec40ed80aa) (w 0x2e261068b888f47 0x1bcc37c86170e2d 0x60c02f81dc9807 0x31e601b834c98db)) (q (w 0x76c08c803918c5 0x31fe3498bd698fb 0x31f2638cc7918e1 0x1eca63ecc6d00d6) (w 0x2d8638487c316c2 0xb5a63ec03718f9 0x2d8442e4c81838e 0x316442d890110b2))) (q (q (w 0x34406780ed0e3e 0x137c26c8c71109a 0x258463c8c7d09c2 0x2d7c4274b6189ae) (w 0x151403583bf06d2 0x2172638cb6109ae 0x1b4c34a8c798dc2 0x216c48088590e12)) (q (w 0x31c427089fb18b2 0x258426b8b610a82 0x31c60be858496c3 0x268a641c6850939) (w 0x2c8a642c3d307ae 0x4640ed84750072 0x3441df8c850846 0xdc63e806b06e2)))) (q (q (q (w 0x2e0c3de4c7d96c2 0xeec1df8423073e 0x67c0d28b590afa 0x6040ed815b034e) (w 0x2e0e5ed806b03ba 0x1b7a5edc50f0dc1 0xfa427f4c878d3e 0x2622645c47d1913)) (q (w 0x17ac4914c8d8c3a 0x27ec63e4c8f863e 0x31f45b08b829923 0x2ec442e4b83806e) (w 0x2e0c0fc8c351896 0x324463e815b12c2 0xc1c47b8c5892c3 0x2eb45bd884a9707))) (q (q (w 0x2e0c03581dd02fa 0x2d8463e8c9112c2 0x1bec4824037806e 0xde01b8854920b) (w 0x25861e983d711a9 0x2d863df87fd0bb9 0xf5c5b04b7b842a 0x2ec640686109707)) (q (w 0x152261ac30b131d 0x1a6435e4c4b89c2 0x32460c1858298fb 0x1e0a649c3090695) (w 0x16c264ac25104b2 0x214264bc61b0386 0x1bec6474037806e 0x2f341428af89933)))))) (q (q (q (q (q (w 0x2f36381868d065a 0x326e16c832906bd 0x1bca64ec4b30939 0x1bec6478c9f866e) (w 0x11942514ca18d46 0x329622d84749947 0x1b52653c3350409 0x261415f4ca98d4e)) (q (w 0x1c0c1938af89957 0x9e41938ae0995b 0xeea570c703050a 0x69c0ec4caf86ea) (w 0x2d6c20085a29963 0x2c2659c1a70ade 0xe220a1c0b70286 0x32d623d847d07d2))) (q (q (w 0xf3427f4cb78016 0x32ee35386d09973 0x2e844c482491605 0x17ac3684cbd991e) (w 0xeea65fc2051326 0x6042c24cc186d2 0x1bbc33d85ae9987 0x331e1a08af8998b)) (q (w 0x332628785090f7d 0x332e28785090f85 0x2e6228cc4b70a31 0x14d41e74b9988b6) (w 0x2442667c52f199b 0x17343214cd18216 0x335620a86f899a7 0x29ec519824913d9)))) (q (q (q (w 0x153253dc16d14fa 0x9e41024a7d886a 0x10e42a54cd7850a 0x323e647832699b3) (w 0x128a66dc67f0565 0x337e06c8cdd871a 0x338625186810b69 0x338e595830713e1)) (q (w 0x268e27085cd1345 0xd3a672ca7b1041 0x9140e44ce78616 0x1b02674c5b50b5e) (w 0x9243154ceb860e 0x2e865d0898919db 0x33be24d80d90585 0x3342678c46d001d))) (q (q (w 0x13e44784cd1853e 0xd043784cf38bd2 0x2440564cf58c3e 0x2bc0498ada99ef) (w 0x1ef41cf4adb816e 0x31ee0338c7a99f3 0x108c1db83ff0a95 0x33f65b8834c99f7)) (q (w 0x15fa67fcb6b0699 0x812680c36d0bb2 0x2854681c28104ea 0xfac1c44d058cba) (w 0x342662a854a9a0f 0xb02682c6171a09 0xfe42cf4d0b835e 0x34266848d0d87fa))))) (q (q (q (q (w 0x184a682c5bf1a09 0x840594d0f9006 0x97c1a74d11816a 0x344e0db82ce84bf) (w 0x61268ac52d0931 0x17fc2d04d178426 0x1af434a86650df2 0x346e20a83ac9a33)) (q (w 0x13cc68ec4ed079d 0x140c1e584fc9a3f 0x1c8c3fa85dc89fb 0x1c3a480e88a07) (w 0x348e0ac8cd89a43 0x2cc05a80210119 0x52c12380a08043 0xc64522414d829a))) (q (q (w 0x2a6a123c705064e 0x1a345024a458e16 0x349e38386ce9a4b 0x1202694c5050915) (w 0x178c3674d2b89ea 0x338e1b88ce29a5b 0x306a55ac6911569 0x34c61b88d2f8b9a)) (q (w 0x2b86344861715c1 0x2462699c3710775 0x2a6248cc4a901f2 0x17942cb4a998082) (w 0xb4c020812c9a6b 0x34e62e5857e9a6f 0x2ff269dc0ff0939 0x187c577835f0c92)))) (q (q (q (w 0x1bfc5024d3d940a 0x34fe21b854a940b 0x4ba6a0c0750261 0x350e037816701ea) (w 0xa4a6a2c0ef001d 0xc9c1b04d47847e 0x28026a5caff1a93 0x162c0cd4a0182aa)) (q (w 0xe541db4d4d8056 0x4c26a8c3691a9f 0x164a6a9c12b007e 0x27d40cd4d55954e) (w 0x1a440e54d578566 0x5542a44d598486 0x3576233847e9ab7 0x23da050c0a102a1))) (q (q (w 0x6542c84d5f860e 0xdc45954d618bce 0x358e21b85469657 0x304a6b2c5730b21) (w 0x92455f4c138846 0x359e083800e957f 0x119424f4d698202 0x34f66478d3c9ad7)) (q (w 0xb326b6c04b0395 0x181c36e4d6f833a 0x303e1098c0e9ae3 0x35ce06e80e10e51) (w 0x35d63e183c7129a 0xe3c201c4030815 0xda423c440b8c0e 0x1bcc55f89bc9aef))))))) (q (q (q (q (q (q (w 0xd726bcc3370dea 0x29d26bdc16d1686 0x13d436b4d7d80ce 0xc2c5c4834e9aff) (w 0x360e071848e9b03 0x1a1a498c2e51261 0x1a5c3384d858ae6 0xac41518c649b0f)) (q (w 0x362e23f8d89856e 0x1bd26c6c16b0ac9 0x92c0a84d8f8c3e 0x11ea6c9c6f51b23) (w 0x11342b34d958956 0xad26ccc7071b2f 0x63c15b4d9b8332 0x185c3774d9d85d2))) (q (q (w 0xbcc55b4d9f8d12 0x119425388f49b43 0x34163448d0491eb 0x18746d1c5270de9) (w 0x369e02983ba9b4b 0x4aa6d4c68f093d 0x36b61758dab82d2 0xada6d7c1690261)) (q (w 0x11fa6d8c18f05ca 0x14ac37a4db38b1a 0x36de29c86f49b6b 0xc743684db98c3a) (w 0x33d26ddc5f10d46 0x110c2b44dbd8d46 0x1274209849e9b7f 0x59c03d81269b83)))) (q (q (q (w 0x11ec1f4847c9b87 0x322e645847a9b8b 0xd326e3c3a111b5 0x13cc2404dc984c6) (w 0x1264026849c9b97 0x4241d1849a9b9b 0x374608484a29b9f 0x4626e9c5e30b21)) (q (w 0x33b43794dd580ce 0x38c08c4ced8dde 0x376628688d09baf 0x376e03982eb03e5) (w 0x128a6eec19d0585 0x23f41ae4ddf8746 0x378e1738a9a9bc3 0xad26adc4d71ab5))) (q (q (w 0x1b4a0f3c2b103ce 0x19f46e64de58cfa 0x2aa436b4de78ce6 0x37a630089209553) (w 0xaca6f5c52b0acd 0x5ac2b54ded831e 0xa8c23680cc9bdf 0x148c2b04df181e6)) (q (w 0x32ee2f18cba9be7 0x17ea6fac23b0cbd 0x15cc2c94df78452 0x259e28d89669bf3) (w 0x4a26fdc70b1239 0x19f43674dfd80a6 0x37fe1f083e508f2 0x19024dfc30b137d))))) (q (q (q (q (w 0x17ea700c2690876 0x11ac6e64e03844e 0x381e13286409c0b 0x32f26dec6fb1b79) (w 0x188432d4cbd8df6 0x382e0e785c49c13 0x1262706c0f90251 0xf342618e0f875a)) (q (w 0x11d2708cdc509fe 0x129c4a14e1389c2 0x3856235849c9287 0x12724edc15d13b5) (w 0x34da70bc46b0a5e 0x172c3214d3781f6 0xcfc16b4e198daa 0x387638389349c37))) (q (q (w 0x1b3a70fc69305ad 0x388635185e30df6 0x2842711c2350c25 0x13d423c4a118d1a) (w 0x13d437e88f09c4b 0x38a60df82d29c4f 0x288a715c0250259 0x14142b14a238d26)) (q (w 0x38be14f82b29c5b 0x6d2646c5271919 0x1f3c3bb4e318ee6 0x1a3470d4e33887e) (w 0x38d609a83049c37 0x38ba71bc2db0561 0x386a71cc2db031e 0x167c0ce85ff1332)))) (q (q (q (w 0xe9c67849998b46 0x33c6347849b093a 0x63c71dc2a1055d 0x24b6138892c9c7b) (w 0x38fe0dd827503e5 0x123a720c691059d 0x1a242d74e4388b2 0xf7425b83c69c8b)) (q (w 0x269e34889a69c8f 0x392630b86890b6d 0x167c2d182350361 0x39362b987f69c97) (w 0x2bae382817115d5 0x2ca727c4e113e1 0x1caa728c21d0452 0x11ac4b34e5388d2))) (q (q (w 0xbf409d496789de 0x349619b8d2485fb 0x23b607188ed057d 0x1b3c11382f90409) (w 0x3dc1664e558da6 0x1a2c2358d149caf 0x396617e814a9a2b 0x126a72dc4ad0255)) (q (w 0x165272ec0ff0952 0x16f47264e5f8be6 0x92c20e862a9c9b 0xb0401e848e8497) (w 0xf8432e4e6181ce 0x1be4282848c9cc7 0x29660e18a589ccb 0xaca733c4f51285)))))) (q (q (q (q (q (w 0x17e43684e698d0a 0x6544fc4e6b89ee 0x39be0b483609cdb 0x172c738c3070da9) (w 0x1534321834f09ae 0x9a421e815d1ce7 0x39d61ed83b6887b 0xe1a73bc79b08c5)) (q (w 0x19f42514e7987d6 0xc641934e7b8df2 0x39fe2ee86ba9cfb 0x3782740c2e91b85) (w 0xc4c71e4de182d2 0xec42a34e8385ca 0x27b41938a609d0b 0xeaa530cd4b15fe))) (q (q (w 0x1cc0934d4b882a 0x3a2607b81269d0f 0x11fa745c39513c5 0xbac7374e8d8cfa) (w 0x3a3e09a80cc9cdf 0x2ba2748c2731471 0x379625584f51bca 0x1522749c40f0ad5)) (q (w 0xf542754e958a1a 0xfe4333899c9d2f 0x1a4452c4e998f66 0xbac03c813094b3) (w 0x3a7601583869d37 0x15a2554c4f71551 0x2ba274fc175089a 0x1bca750c465094a)))) (q (q (q (w 0xfcc6fb4ea38d2a 0x36ee37f8dba87e7 0x37fa585c2db1615 0x16fc71f4df787c6) (w 0x37b61748dec9bff 0x2022474c4f111d1 0x18e460848098d46 0x30b62728c2c9823)) (q (w 0x2a123f3c6ff0fcd 0x1a346504a8585b2 0x2e863458ba09943 0x323a530c70314c1) (w 0x8243ee4c8f8e06 0x32e61e48cb88fbb 0x35e2205c5130815 0x1a246014d798d1a))) (q (q (w 0x34f63818d3c9807 0x114e22a83c908a5 0x11562d986750b6d 0x32da2d9c2a31bd9) (w 0xf5464245b788d2 0x314e1ea8c52990b 0x102a4b0c4e512c1 0x1a2c65e440b884a)) (q (w 0x136426f83c6996f 0x268433e8db2997b 0x262a6f6c6d30dae 0x42c439498b80d6) (w 0x3a965b581d69c7f 0x3a9e0d4805503b1 0x365a754c6fd1311 0xfac36b4d978e02))))) (q (q (q (q (w 0x3a761f48e9c9d57 0x3ab623080dd091d 0x12bc2b24eaf872a 0x30ce3468c329d63) (w 0x1682759c2f10579 0x3ad611889e993d2 0x167a75bc073001d 0x3aee2b78eb9872a)) (q (w 0x122c1db84571629 0x3afe1958bd69d7b 0x3b06351868d0d0d 0x3b0e2f5831f0dad) (w 0x3b1627784f7079d 0x3a7e29184a91d3d 0x232a763c0330361 0x3b26422888115f6))) (q (q (w 0x2632765c0dd0919 0x122c06e8ecd8736 0x1f7c28b4ecf91a6 0x173c2bf4ed18f32) (w 0xb02769c66b06da 0x11d276ac0e50532 0x30d276bc4e513aa 0x30d623a86bd003a)) (q (w 0x34a76cc2350c29 0x396a76dc7190e6e 0xfec1de4edd85d2 0x61a4d5c38f1356) (w 0x96c21f4edf8412 0x33c5fa4ee184ba 0x76c0ec820901a2 0x2a244514bf580d6)))) (q (q (q (w 0x250c2538e109dc7 0x6740dd88b11dc6 0x22bc4f6892d03d6 0xc6c150867900f2) (w 0x2c24342818d056e 0x5dc0984e1185ce 0x1e46d74ee38956 0x24b41b24ee585ce)) (q (w 0x214454488569dcf 0x22e428688de9dd3 0x16fc42e8ee9114a 0xf3a774c19d0e1e) (w 0x1be4775c5390a62 0xd640f581f51dd2 0x36418d818d1dce 0x3bb612281ea9dd3))) (q (q (w 0x3ba2777c9ed125a 0x19fc33c802d0702 0x2c2447e82a11dde 0x3ba60c682b70632) (w 0x13244f68243029d 0x11fc1f884ff0986 0xd640f58ee90052 0x23f415086851dce)) (q (w 0xadc18c831b1612 0x17041f94ee9831a 0xe145048595005a 0x5a477481269ddf) (w 0x3b942538eef1c22 0x63415b8aa70636 0x3846173800900f2 0x23e2772c4ff08fd)))))))) (q (q (q (q (q (q (q (w 0x1cc4b44ee99c22 0x384417385b3001e 0x6e44f64eef9dd2 0x1cc093835703d6) (w 0xb9c15982a3001e 0xb9c4b44ef19c22 0x3b92779cee912d3 0x189422a4ee58712)) (q (w 0x215c2e68c249deb 0x3bd442a8c5910b2 0x364277ac31b0e1e 0x3bd4381865d0a76) (w 0xd941f783e30a77 0x14ea6c8c3c905ce 0x364423f83eb07c2 0xd9477283c90756))) (q (q (w 0x11a4729813711fa 0x7a40ef8073001e 0x27b44968ef30246 0x3ba47778ef102fa) (w 0xb9c18c831b0626 0x1be2091c4a71c22 0x9c46f041378c4a 0xb9c09182b70312)) (q (w 0x364607a81268a77 0xac4150853b0409 0x48c17382b70312 0x14ee0dc81ea8247) (w 0x3a4cdc99b14d9 0x4c26edce111bb6 0x376a772c35703ca 0x48c772818f0b6e)))) (q (q (q (w 0x14ec1024ddb85ce 0xa8c0078073125a 0xadc15983190626 0x36ba29dce1105ce) (w 0x14ec09182e703be 0x3c0b48d5283bf 0x384417382b10546 0x7a46d74e118246)) (q (w 0x14ec0ef8e111bb6 0x16e2091c2e70246 0x15920efc689147a 0x13842a3453b9d26) (w 0x3940738eda947b 0x148c2514daf81c6 0x8d43204ddb8d16 0x199c6b84e11845e))) (q (q (w 0x19041068b7c9ae3 0x12f42314e938c76 0x38de14f8e3688c7 0x3aa772c30b0d79) (w 0x3ba615f82bd0072 0x126a777c8110b6d 0x126a778c04b009e 0x1b72779c03f0086)) (q (w 0x52a77ac69d0a22 0x23ac36f4ef782de 0x144428989369df3 0x112422183ce9df7) (w 0x3bf637e8c328893 0x152277fc68108fd 0x2302780c54b07aa 0x6ca781c6070c16))))) (q (q (q (q (w 0x1f6a782c7250eee 0x6c2783ce970f36 0x2ec4eb87250eee 0x10041cb89d09e13) (w 0x16c24e8c8cd133a 0x3c2e2b981bf0b7a 0x3c363bf87730361 0xeda787c4370c81)) (q (w 0xf3a788c423071e 0x19b42d04f138986 0x3c5e0d38f158582 0x2812755c3e91d55) (w 0x165441f493b9276 0x3c6634185cb0b9a 0x3c6e0f9802303d9 0x1152573cae71085))) (q (q (w 0xb745614f1d93be 0x32c268813a9e3f 0x288e07f8a229e43 0x3c8e3c987d509cd) (w 0x181c36e83fb0c75 0x144c1c7848a9e4b 0x3ca616d89dc9e4f 0x1f0a795c0bb1db5)) (q (w 0x1842796c50b0a0e 0x6dc4d44f2f8462 0x2af24d4c2cd1026 0xcdc37c4f3185ba) (w 0x3cd61b5898c9e67 0x29ba714c6911c51 0x1a447854a6f833a 0x3cde02183aa9e17)))) (q (q (q (w 0x11f279cc5bb0b61 0x354c1588d890d0a 0x16c402785ae9e77 0x37461d38dd09e7b) (w 0xaf279fc1a71511 0x69c0ed4f418b36 0x3d162ea89369e87 0x35b61678d6d05a1)) (q (w 0x1bc2032c06503b5 0xe3422a4f478d12 0x3d2e2308c2e9e93 0x3d36160866f1b05) (w 0x1f043384f4f81c6 0x3d4e072848c9ea3 0xaca7aac6891409 0x38c6554f5785ba))) (q (q (w 0x355a7adc50d1eb3 0x360a7aec29f05ba 0x395a7afc0e3174a 0xa7c1674e5785c6) (w 0x3d8e24482c29ec3 0x6c0c24f6595aa 0x83c10a85809ecf 0x3dae07c81269ed3)) (q (w 0x309e0d38c270579 0xa64495c71d1255 0xe740738a8a9edb 0x3dc63b3877e9edf) (w 0x3dce34c84dd0d71 0x261a7bac679055d 0x1ac0ee4f778a0a 0x309c7b189869ef3)))))) (q (q (q (q (q (w 0x273c3094f7b834e 0x3dfe02783ac9efb 0x1dda7c0c6970d75 0x151a7c1ce4b0e4a) (w 0x4aa7c2c4370a1a 0xeb27c3c16b01f2 0x5f42ca40498092 0x3e2e5a3877e9f13)) (q (w 0x338a7c6c4db0a8d 0x345c2bf4f8f89c2 0x1edc1cf4f918b06 0x3e566158c1e9f27) (w 0x3e5e287860b0db9 0xdf27ccc01d18c5 0x32927cdc7290f62 0x3e7e1b88f9d89ba))) (q (q (w 0x3e860c0825903b9 0x392a602cc05087d 0x15bc3fd848901c6 0x60c1bd85829f47) (w 0x3e9e1ce8ad49f4b 0xf642a64fa98352 0x15327d5c42d077e 0x3eb6216836d17fe)) (q (w 0x18402b871d0f11 0x18cc4904faf84da 0xf1c3b081649f63 0x3ed627286b89f67) (w 0xefa7dbc6070c81 0x69438f4fb980d6 0x9941a44fbb8efe 0x3efe07188d29f7b)))) (q (q (q (w 0x3f0634c84b70d71 0x2d427e1c11111a5 0x3f162a4854b09b6 0xb527e3c6090efd) (w 0x1341d54fc985b6 0xc2c13083489f97 0x1e6c3ed84e89f9b 0x3f3e26f854c8fb7)) (q (w 0x38c01a80331e99 0x3f4e3bd87709fa3 0xeda7eac3d50c85 0xda47ebc3fb07fe) (w 0x3f6e0858a909fb3 0x3f6a7e9cfd30365 0x298c4714fdb8d26 0x116476b4fdd8c02))) (q (q (w 0x3f8634f88e29fbf 0x25027f1c68f1521 0x135c7c24fe58e0a 0x3fa63f881269fcf) (w 0x28ec7f5c6650b41 0x69c76a4fed8c02 0x3fc603483bc9fdf 0x29f27f9c507126d)) (q (w 0x39c38f4a7d89c6 0x3fde0d78f6e9feb 0x190a660c0531981 0xdc44874ff9842a) (w 0x3fee1d98474921f 0x76a7fec15d1b91 0xfec3204fff807a 0xec7955001880a))))) (q (q (q (q (w 0x1164469848b2007 0x4c0c181dca00b 0x40267e08ed0a00f 0x772805c52b1df9) (w 0xffc247500d803e 0x1c72808c8d3201f 0x1bf459b5013834a 0x405e088834ca02b)) (q (w 0x35cc394839d091d 0x406e25b8ca4a033 0xe740ed80311c85 0x90c0e5501d8352) (w 0xbc41a4501f808e 0x391c2bf50218f2e 0x12fc3e1837708ea 0x405c469848f07fe))) (q (q (w 0x1c7c810867108b2 0x34422c90190e4a 0x391e2b7901d019e 0x11d217ac2f50981) (w 0x2172260c37717fe 0x184a5ffc84b1c36 0x7445268ad50802 0x1ffc4068c29184a)) (q (w 0x14446394b6b96d6 0x182c3c19021878e 0x30a461281d1149a 0x406439287ff16d6) (w 0x2dae7d4825104b2 0x1f0c1a581112021 0x1e0c5f2830909ba 0x34422c87250e3e)))) (q (q (q (w 0xe6c6285011819e 0x116480c83c71d9e 0x3b3e200891698a3 0x1e4a811c5130916) (w 0x14ac6cb502587fe 0x9448088b6aa04f 0x1304723826504b2 0x34422c856f1f52)) (q (w 0x1547ff4b6b819e 0x391e6b98729091e 0x6d40fd830f068d 0x4440898fa103b6) (w 0x137425b88d31fff 0x1c741e387a10ee2 0x27341cb838f0e3e 0x2f241b889c9190a))) (q (q (w 0x33c06884591c8e 0xcfc38086f4a053 0x40b630b852b2057 0x144c817cf2f190d) (w 0x2014817877ea063 0x40ce33286dea05f 0x20341e38f2f0982 0x19b42608798a06b)) (q (w 0x1a7c30882f71006 0x1d543c28133190e 0x3848085035a06a 0x2f92808c25104b2) (w 0x40de3e1877f09ba 0x3b4281cc4dd18f9 0xd1481c9035a06a 0x10fa81dc0550232))))))) (q (q (q (q (q (q (w 0xe5c1c787290fa2 0x2f241b88c85139a 0x98c31880cf01a2 0x30b480847d1a052) (w 0x23242958efd118e 0x99463988b310fe 0x3843929017192a 0x40a606780d111a6)) (q (w 0x21fc4638efd1191 0x325413290311166 0x20343d087711ffe 0x35cc38f871d0e4a) (w 0x31da77ec50501c2 0x27241cb8c85096e 0xffc06884591792 0x116477e848f1fff))) (q (q (w 0x1f4481480cf01a2 0x404480b4efd96d6 0x3e7c1e35011985a 0x34422c8e47207b) (w 0x1c7a81fcc2d019e 0x96412890372076 0x123c1ff903f04ca 0x116477e8c2d2022)) (q (w 0x1f4481480cf01a2 0x13643e147d196d6 0x122c780854907f2 0x15325b5c4590a96) (w 0x142c7968cbd190a 0x3846b9871f16d6 0x1f440ad8b6702b6 0x40f23e8c0cf01a2)))) (q (q (q (w 0x176c35d4b6b8e52 0x1f463e888489dfb 0x40460d38ed51319 0x2f247ff8c8516d5) (w 0x3ffe06780d107fe 0x360c7ff81a50585 0x40a607188d308b2 0x160a3e8c7d11092)) (q (w 0x30f623984b9187a 0xbd633482f50f2d 0x21744258add1099 0xbd4338869d206f) (w 0x234c06c8be1187a 0xbd43384c3d88b2 0x30f442d84dd0d32 0x3e94260872518a2))) (q (q (w 0x3743e884590ade 0x223a17ac8d301c2 0x1a8c48286d517a2 0x402c4494bd19126) (w 0x3afa61ec88910e6 0x230c44088910d22 0x40ee48b90369d7f 0x7640ee822f0369)) (q (w 0x3004637884aa07f 0x5f43e8810f17c2 0x34438e8771207e 0x38417a811301ba) (w 0x100481d4c6f91a6 0x31bc75f8c2d16d6 0x37407082f501a2 0x1164469848b01b2))))) (q (q (q (q (w 0x2e5c42542f58fa2 0x224261ecbe1187a 0x1c141b04c6fa072 0x40ee62c87751196) (w 0x410616c8a8f10b9 0xb6435e903b1169 0x30f46378ba71096 0x1444338879705e2)) (q (w 0x1c9428384b7097e 0x3e9426080cf18a2 0x1f4422c856f1f52 0x36481b4c3d85ea) (w 0xf40ec4c51891e 0x38402a848f18df 0x1dc4089903ea077 0x40ec7ff871d091e))) (q (q (w 0x3ffe06780d108b2 0x19c4178829d164d 0x11d42be857b0d7e 0x1e0a35fc4b7097e) (w 0x5945e082671872 0x2132593c1810d2e 0x316c4254c398fa2 0x13a45938118a087)) (q (w 0x391c3ea880303aa 0x1e643df87611ae6 0x144428983c70f26 0x308e6118880964f) (w 0x33c0688459164d 0x15f44d64b279ffe 0x3ffc22c8b2708ea 0xffc6284b27985a)))) (q (q (q (w 0x1afc6168b271da2 0x6040be90431846 0x2c9e22c80cf1ffe 0x1b0435c869b0619) (w 0x11d41e3857d0f4e 0x1afc59384e10a16 0x30e48218c23185a 0x33c7ff817d0302)) (q (w 0x1f4422c82f5187a 0x2a0217ac8492052 0x13a235fc31b0e16 0x1a6c73f44e98faa) (w 0x1e4c49b87f50fa3 0xa7c70d4b2789ba 0x30e634d86ba9847 0x61c0ed81f70369))) (q (q (w 0xd1a61ed03f1dbe 0xd1e76f8187041e 0x2bde44082d915ed 0x1dc43b583951879) (w 0x344089871d0e4a 0x122c07180dd01c2 0x314617a845911a6 0x35cc1ef83fb078d)) (q (w 0x166c3384e7f8912 0x13a22cdc2f1190e 0xbda274c793164e 0x308c4494b278182) (w 0xc243e84c2390e6 0x44c23983ba8fa3 0x166c1a54fff8912 0x3b7c64a81d90d3e)))))) (q (q (q (q (q (w 0x166e28b884d202e 0x10fa7ffcfff18a1 0xd1c0ee826304ca 0x3cb41e283df109a) (w 0x1f3438f84891cfe 0x38438e87250ed6 0x1f7c088859a868f 0x1dc4392876b187a)) (q (w 0x38c07081130e3a 0xf041e183d30a9a 0x11647ff8475068e 0x33c0688c5105ea) (w 0x40da1a3c1130222 0x38c06c8e7f0a22 0x93c1b1459b8686 0x3ffe821885a9cff))) (q (q (w 0x13944d683db08e9 0xf0422c85171ffe 0xf4c2a64fff8786 0xf047ff8cbd08ea) (w 0x1ca43ef83470b36 0x34462884590e3a 0x44407080e3019e 0x1ca476f903a868f)) (q (w 0x3a2cdc76d1c8e 0xf547dc4e478332 0x33c2cd8fff878e 0x123c1ff82f501a2) (w 0x314425b8459068e 0x2ea4696501788e6 0x1a8635086709753 0x1c943b8876b1879)))) (q (q (q (w 0xe541cb90298e3a 0xdac1e3503b80d6 0x123c1ff85112087 0x33c81d848ea08b) (w 0x411281dc45901a2 0x5f4159504588b2 0xa5414b8c9503ba 0xe5c3e287250ce2)) (q (w 0x145c25f806b072a 0x40ec15c82ed208a 0x123c1ff810f109a 0xd1c2cd87e918a2) (w 0x11d417a80d1019e 0x410a81dc459202e 0xd1c2cd848f07fe 0x11d417a80d1019e))) (q (q (w 0x31442838459202e 0x12dc7ff5017a076 0x166c24783ff08e6 0x3ffe22c80d1019e) (w 0x2aa81dc511078d 0x1e0c12d81dd0422 0x145c25f8671052e 0x30f40cf808f2076)) (q (w 0x1d643b8876b02ca 0x1c743928bf50e6a 0xec41cb81190f8a 0x11d4035839506d6) (w 0x1fa424783ff1ffe 0x116406880cf0b36 0x3b7c0ed408f8686 0x2e245ac40ab83b2))))) (q (q (q (q (w 0x11d2108c64304a6 0x23c2838cbd2086 0x123c1ff859b202e 0x314406880cf068e) (w 0x23e42482f508b2 0x3cb212dc59d0585 0x1c943cb42f59292 0x1a5c7ef83c6868f)) (q (w 0x15322cdc5110a26 0xc2c77e473582b6 0x252604788308f2f 0x293661281d11499) (w 0x212c5fac2dd15a5 0x16e40b8872098a3 0x28ec36e88410bfe 0x24d42f88843040a))) (q (q (w 0x19ec34a86a70dae 0xc6c6fd870b0ce6 0x3bf622c848b071a 0x1f143b187791879) (w 0x2bec43c4fff8ae2 0x25b616e896ca02f 0x13a281dc72701d1 0x13a626e89370612)) (q (w 0x1dea61cc3091871 0x26323e8c7eb0fa2 0xd9a3f5c373071e 0x232a821c31b0e16) (w 0xb9c0bb90431fca 0x22d448388b69fcb 0x68c49b4fe59fca 0x38c43bf50478736)))) (q (q (q (w 0x217464c8c509c63 0x412657d887e98a3 0x2f845e84c5198a2 0x5c8064bd19122) (w 0x212c57d885ca01b 0x216c483885ca097 0x16d2827c84d209b 0xca41025051838e)) (q (w 0x414e16883238646 0x1b5c4d085cb18e1 0x1e8e00987a29343 0x4156009801b03b9) (w 0x99412c89cf1e5d 0x100411a900520aa 0x122c7bd86e3130e 0x220282bcc7308b2))) (q (q (w 0x325282cc84505ba 0xec05d90552076 0x213463990571a42 0x122c01d80bb011e) (w 0x25b281dc8d308b2 0x25b644088cb053e 0x2164813c16b204d 0x20c442e88531032)) (q (w 0x20b481388c6a0af 0x99482b5027916a 0x135c802905504c6 0x40ee047903b109a) (w 0x217441880d918a1 0x25b44224c5184ca 0x20fa4b6c0d918a2 0x20f477e870b1342)))))))))) (q (q (q (q (q (w 0x2bcc4584c518636 0x1c2c33c86830dc6 0x31441738a830562 0xc6c62d884b034e) (w 0x67422c848b071a 0x2bcc468885a95e7 0x4014009801b03b2 0x40ec23984d7011e)) (q (w 0xfe4200863a95e7 0x3bf601d8d2098a3 0x416e17381771489 0x417662d883510f2) (w 0x400a82fc1691cb5 0x234c23a848b003a 0x418e047906188b2 0x1a741e34af395e6))) (q (q (w 0x419637186e10802 0x1ea4653c33b194d 0x419e30d85b88f53 0x40a600e83712051) (w 0x142834c5f10b29 0x233c81f506b8122 0x1d143a487990942 0x11d45cc84df01d2)) (q (w 0x4014009801d0036 0x2ec22c848b0076 0x202c79748cf91a6 0x1a7c3c287bf04ba) (w 0x1b8c37090650802 0x2e645fd81a709be 0x6c82a81d908ea 0x233c8028013003a)))) (q (q (q (w 0x2bcc22c848b011e 0x185c2b98e44919f 0x111c1e74af38b76 0x1f22832c44117f7) (w 0xe3c1ca906d8f7e 0x41bc3df86a0a0df 0x1f2433846a1871e 0x974129877ea0e3)) (q (w 0x17861ee85e0a0e7 0x41d627284dd0f85 0x7ec1798c4d0369 0xe541d99028989b) (w 0xa7c56082b0a053 0x2a4137507785ba 0x9941ea8e32a0f3 0x41541df903f04c6))) (q (q (w 0x11d480280130036 0x11641c783952052 0x41ee05d8d209c67 0xec05d808f1c65) (w 0x38ce46984590916 0x15e4054863b04dd 0x233c81b457983aa 0x38ce71988d301b2)) (q (w 0x1b0283ec6cd0b29 0x14ac57e507f87b6 0x420645f88bb1172 0x41f433a8dbd1325) (w 0x15cc83e5083952a 0x421e33486b8a10b 0x40ea844c08f2009 0x422400e84750686))))) (q (q (q (q (w 0x3f94426503b88b2 0x93c04788312076 0x7423a84d720aa 0x40ee22c88cf2112) (w 0x1f3434d8ee10f09 0x1f041e387990ce2 0xf5481d907509ba 0x11d482a838f077e)) (q (w 0xaec0d3819f003a 0x422400d801303b2 0x116471988d30916 0x10fc13183108f9b) (w 0x12ec3d387cf05ee 0x302c60887ff0ffa 0x12ee31c820d0bbe 0x1adc49b8755164d))) (q (q (w 0xefc25d8f9f207a 0x83422c8475071e 0x3e946108c750cca 0x11d40cf82bb0f9a) (w 0x7400d905503b2 0x234c24590890026 0x11d225dc4591c66 0xbcc1a545df9d0a)) (q (w 0x1a8483785450ce2 0x6744b682bb077e 0x6c0ee81d90916 0x116446990050026) (w 0x137c26c88cf011e 0x1a8623984bb09c2 0x20c41738a8310b5 0x11640fc884d18b2)))) (q (q (w 0x23c8028013164a 0x12ec27086a108e6 0x2722350d063119e 0xd142a547cd89c2) (w 0x1e9c06082f70622 0xfe43fa87ff0e9e 0x8bc54e8c291816 0x3043984311841a)) (q (w 0x1d643a8879f0ef6 0x99c31c854b02be 0x19b4332831104ca 0x30840ec822f041a) (w 0x4c00d90071f4a 0x23c26c84df200a 0x122c46986a10976 0x31188b2))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,220453289377796),(16,62871669684270893737582734),(27,1026874047126118425),(36,126457663250575),(50,216195324652494865),(71,92364815900697),(80,549707644132965457773498335366),(85,10773348921551653765124),(96,155037179535383),(118,247720521641435143),(145,1008923427472744601),(155,77078245480481981489201327),(161,7674638251220450508936),(164,9408708756992618053774),(166,67102983767830900373586054),(239,77077544414117043620905126),(241,833265998501306502),(243,128105722560681),(252,1157494381789184064),(254,220455974060076),(264,37783101313557162728357929),(271,1135012672032932018),(281,30239925592079),(291,9408852893623721066656),(293,131957436235919),(301,499956188252135446),(303,292766964148076561),(334,1751932144508624914),(358,855785096552431766),(362,1107989974287310998),(367,106115154387079),(378,29319956398883716089397252),(382,119859586490514),(384,1108009767241474203),(385,192970331111500),(392,50779459639734203409145897),(401,106115691372716),(403,140200686117036),(411,140200551833772),(414,141304359002224),(419,2140065534968940511236),(483,224306412503116),(495,43985163067417),(505,138554573168781),(513,38387453479846891496267846),(516,77380144655278989490192553),(517,69826572378191),(542,9335178463332792803345),(548,123709689569425),(553,131956429430928),(554,1071984270166769830),(561,14757823148216879308818),(589,999917878962077846),(592,3285287),(605,6198538406013522583593),(608,454917444139106381),(628,170159794680888893517279396277449465905196),(638,138553499295956),(640,5192920848324896149784143857320140),(641,33853944789819433645621292),(652,12913288357382778961998),(669,9445746396616225054880),(696,213861857525859),(700,227489855797359425006805100850754769338636776033599500),(717,15053115190025522962517),(729,125905424031891),(731,125358822826131),(751,3579091739247865643079),(752,13429788191944442880044),(766,633901471333153050184327233708),(848,6198556420412032065577),(854,9076816018191838306482),(863,1139534415548391608),(890,1153061708313116862),(891,1135032458745126981),(908,213856219611140),(909,9408965512754617868478),(910,216055242866692),(911,218254266122244),(912,9445602263833211363488),(913,213858904293420),(914,222652312633348),(915,3318039),(916,224851335888900),(917,115459056910483),(919,3252489),(921,3285261),(922,436899746759057433),(924,3219733),(925,3252501),(927,3318037),(928,3350805),(929,1004420927289540672),(931,3252503),(933,1153060608666992819),(934,3350807),(935,3186971),(936,3219739),(938,3350811),(943,3318049),(944,3350817),(946,3219749),(947,3252517),(948,3285285),(950,3350821),(951,3186983),(953,3252519),(954,1134995625105686592),(956,3350823),(957,216057927548972),(958,1787960941527588882),(959,217707194990636),(960,1801471740409700370),(961,222105241501740),(962,224854020571180),(965,8523636830),(966,3285297),(968,3350833),(969,213861052039244),(970,1769946543018106898),(971,563017030409134125),(972,216060075294796),(973,220458121805900),(977,2751774725),(979,3350845),(980,1040432681274671254),(982,3252549),(983,3318085),(985,572024229395554336),(987,3252551),(988,3285319),(989,3318087),(991,222657145061452),(992,218259904036963),(993,217709342736460),(994,224307217989731),(995,216060880781411),(996,222108194734179),(998,563005485268770898),(1000,973058653942692927491902128172),(1001,3187055),(1003,3219805),(1005,4575224926977527496780),(1006,68726255132717),(1010,3318111),(1011,9408978994412280684709),(1013,222855504344233872805989597190),(1014,3285359),(1015,69219341984054532276715580),(1016,1026921882056982665),(1017,8560329705973257527462),(1019,8560329705973257527465),(1021,56631627014151),(1024,77380587633869427754893516),(1027,77380587588826834210062549),(1028,140204578439352),(1031,12349374611),(1032,125906430795923),(1033,9408668240540568223894),(1034,563012082606809105),(1126,56631157776466),(1128,8523849822),(1129,51682885672982),(1130,563009333223923780),(1131,8523595859),(1132,106115490005145),(1133,9408812373322977894598),(1134,463909248217432086),(1135,56631157776406),(1136,1071984270166614182),(1137,69827176570983),(1138,8855504624503970300073),(1139,1153061708313116883),(1140,139102919524565),(1141,8254840854),(1142,51682885427225),(1143,9445872506202152960213),(1144,1153061709319864540),(1145,9408852906269715611798),(1146,140202162692249),(1147,69827377725500),(1148,10268893316),(1149,101715093749800),(1150,12953575596),(1151,60480052568134),(1152,1148557007965921468),(1153,4649007398023202455628),(1154,1148557009375428796),(1155,140204712886465),(1156,1153061709319733421),(1157,1148557008301686957),(1158,140200551858348),(1159,55531042136100),(1160,1148519072331612310),(1161,833250047998476328),(1162,475424592240896690130000224279),(1163,69827377872990),(1164,1108009217821393049),(1165,69826371108947),(1166,1153060609606779073),(1167,101709120864280),(1168,8523849838),(1169,1153061709319864508),(1170,1148557008301686972),(1171,102266259710117),(1172,16577429688),(1173,3172948079714691497988),(1174,106115355779241),(1175,106115288473640),(1176,9445818439364976648352),(1177,626473224678613065226743316512),(1178,9445872508951536042172),(1179,3320765255823988736044),(1180,1148550412171165868),(1181,77078356160951919358492861),(1182,12617973907),(1183,9445881489759491457184),(1184,9445881489759491457177),(1185,120960709206169),(1186,250093509938992619872183500836),(1187,7010591510957722353799),(1188,92369177993301),(1189,1148541612990840974),(1190,1787980734951243780),(1191,9445872497403912134830),(1192,101715093667880),(1193,101716168220726),(1194,105015844151461),(1195,7010591510958125162646),(1196,9297843613625530097688),(1197,14429986999),(1198,72846340790327503502999688),(1199,56631627382820),(1200,68725181653069),(1201,1013428677844189334),(1202,8523595867),(1203,1139534415481462938),(1204,106113140965512),(1205,77380587521269540660576461),(1207,1148557008301629628),(1208,9445881507353825247385),(1209,69826572509278),(1210,572019281996062790),(1211,7932928714643804045462),(1212,100615582834820),(1213,88515048603696),(1214,97317584117820),(1215,508942496047562769),(1216,201766424133708),(1217,33854018585810625662386222),(1218,8523595827),(1219,69825297047590),(1220,9445881522749001547998),(1221,83572547723273),(1222,3320765255821304053764),(1223,2140029502323630850052),(1224,76171182117838041390874820),(1225,16980091054),(1226,9482765981703577469092),(1227,117112082825309),(1228,5172623582532897940802930366758982),(1229,4612194984565687156772),(1230,572010484829143110),(1231,9335097462319832735908),(1232,9445872497403911512132),(1233,4612194980717128228932),(1234,135252279746710),(1235,9224412492627606724791),(1236,77076031591943567811354774),(1237,47834460708872),(1238,69827377856604),(1239,9335160511064878760114),(1240,90718903599145),(1241,1026926273861558336),(1242,8855464076159572877366),(1243,62128917282848),(1244,633898146676441616215547707565),(1245,9445818464106941382829),(1246,140204578291884),(1247,563017031214440493),(1248,633898146676441610708996030496),(1249,508942494772543496),(1250,83015275585544),(1251,508960090515308561),(1252,55531511914578),(1253,114905475416096),(1254,38487470710809),(1255,201764276387884),(1256,21103766337813157110295239067227537412),(1257,1026920776303419446),(1258,563017029805252677),(1259,56631425687559),(1260,74355948497810652302508182),(1261,62128917061649),(1262,103366442541220),(1263,1040433780048076967),(1264,62128917102600),(1265,508960088904769561),(1266,53332488224785),(1267,62128917102660),(1268,60480052191270),(1269,67627213692996),(1270,12953559214),(1271,68725651431484),(1272,563000536661000252),(1273,55531042111558),(1274,12349489325),(1275,12617809971),(1276,9335097462319832473764),(1277,105559626096665),(1278,436895898602676292),(1279,1148553160883396798),(1280,122606351818844),(1281,247715573369208839),(1282,9408979023553499766974),(1283,45633423851542),(1284,8560320698775009263749),(1285,47833453846550),(1286,138004615659709),(1287,563017031214735452),(1288,1148555359906676919),(1289,9224480046622218576019),(1290,1148553160883421371),(1291,8523260544995784310824),(1292,131945757810729),(1293,62870046267194771252543621),(1294,594278926303732231058777817224),(1295,72845455238512379174199438),(1296,9194569798),(1297,8191327264458348617881),(1298,292766963879641105),(1299,118761685950660),(1300,10805059644),(1301,9445818464106941358256),(1302,26391030841369),(1303,60480052420678),(1304,495452589698629654),(1305,9445602264933326913681),(1306,77380661164111953577377937),(1307,1153060605177241773),(1308,7674638264415596716168),(1309,572024230469492830),(1310,563003286044188752),(1311,5192891141994123632034088530215056),(1312,74357239914028594649227462),(1313,972895730301067411),(1314,1139534413736378528),(1315,9408965501208202059959),(1316,9445881521099733999806),(1317,1062975421308764229),(1318,4058770141607484596265),(1319,9076694401758298259591),(1320,12617973797),(1321,1144046262788087982),(1322,38387490413869084560539692),(1323,56631157776422),(1324,8781695141208258961583),(1325,121508518387858),(1326,572019281996062758),(1327,7969822200041236013189),(1328,1148550409084141728),(1329,67627347927110),(1330,9445818439364976771232),(1331,77380144799411771631329440),(1332,9445746394417134698656),(1333,77380144799408473029337248),(1334,563017031214735420),(1335,9076870067985173766183),(1336,9076838540034976899143),(1337,563012082606833700),(1338,62126970511368),(1339,62126970707985),(1340,633899656173292975843179880608),(1341,140750441873553),(1342,563003284902903825),(1343,16845865144),(1344,1153060607593251000),(1346,1153054008711504032),(1347,8523251547150365376687),(1348,56631627538470),(1349,463918595072901142),(1350,109408319979558),(1351,9408708773487305965734),(1352,9076811516241478590614),(1353,103366442164357),(1354,9445872513900143747260),(1355,56630687973398),(1356,9076843046387410083975),(1357,1153060605781278880),(1358,37480832969667857997201457),(1359,14966317181),(1360,636364051456599911014700556424),(1361,846777892263993412),(1362,124807187726500),(1363,15235219620),(1364,77380587521266241387331744),(1365,130303671771268),(1366,8892371100950437871782),(1367,43985028849681),(1368,132504104706225),(1369,62129655119889),(1370,8523224525002509566087),(1371,549493036112371767),(1372,60480052453414),(1373,1135012671898640556),(1374,125906430869637),(1375,9076874545743393079471),(1376,9445881522745175900343),(1377,1107986675685253270),(1378,9335183005970855198870),(1379,1040435979876753558),(1380,572019282331623472),(1381,12348530725),(1382,9408965512753543889007),(1383,1080943079768596521),(1384,9076816013242291151026),(1385,1148519072331563158),(1386,56631627399206),(1387,1153060607593251003),(1388,1139540462862303355),(1389,4868293345967381810634574317846664),(1390,140200686051478),(1391,56630687858696),(1392,1148550411634352305),(1393,8855391997672062066729),(1394,9445746381770670342316),(1395,1080947483116970008),(1396,1139534415280120018),(1397,1148541614467588280),(1398,9445746396616224669791),(1399,139101174472878),(1400,9076870068535266418886),(1401,1148550411634647238),(1402,972894631594369157),(1403,9298028299147228971062),(1404,77380661402831873436532908),(1405,17114259609),(1406,9445881516150925017260),(1407,9445818439364708245664),(1408,1130533264211607716),(1409,9445881518899099713708),(1410,125355601207437),(1411,118211795779737),(1412,101167016517765),(1413,12282306693),(1414,77380144799411771899838671),(1415,117112149426308),(1416,990910679572594820),(1417,508929300297359377),(1418,120960574963781),(1419,633901773564598933445542281343),(1420,103365099315222),(1421,508960090381361177),(1422,6493974569610130817105),(1423,7047444454062500708488),(1424,563009333827960868),(1425,3136320334185749331972),(1426,62128917086216),(1428,508960090381459488),(1429,846777891794157653),(1430,1080994217999302821),(1431,1080994217999442085),(1432,77380587620358628872519864),(1433,9076766473646993752159),(1434,31131979875570177766735876),(1435,9445881522749001416894),(1436,131399223705648),(1437,80274080784516),(1438,125358017388709),(1439,558479892791279660),(1440,12617998520),(1441,106115355779217),(1442,130307430326437),(1443,1787959290313760772),(1444,69822679752751),(1445,4685981958111746252841),(1446,1842002487587225644),(1447,8523620443),(1448,1837530776884428881),(1449,6936223496085327585305),(1450,9261373529272213880982),(1451,288263915149049900),(1452,4612172457768974139436),(1453,495452590638030889),(1454,3173083187703512612868),(1455,120960709206212),(1456,33853944789827131569438764),(1457,9445872479807631769693),(1458,118207634522244),(1459,22542136057878),(1460,37782953708079925550268453),(1461,309515538334588153195650924548),(1462,972895730905170070),(1463,508942496047636512),(1464,30239858483222),(1465,14429642884),(1466,12953526326),(1467,141304224292990),(1468,30239925477401),(1469,33853944789827131569438781),(1470,37480722248671019093557292),(1471,27808430148951558582222852),(1472,15089819488501457166344),(1473,33853944789827131770781740),(1474,15089819488502061203481),(1475,1080994217999442092),(1476,68725651152941),(1477,1148557009375387838),(1478,3691167763),(1479,3691192339),(1480,85233771693742297719390226),(1481,633901773896658352168154661036),(1482,106115490046130),(1483,12953551031),(1484,53332421550148),(1485,572010485097603104),(1486,727939572700668332718904606726),(1487,1153061709319692478),(1488,633902378470248625024578281678),(1489,9445872513899875115196),(1490,5570486294),(1491,106115690905654),(1492,9445872508951536042110),(1493,1153060607593250942),(1494,106115490046116),(1495,1148540514956067020),(1496,15053047628335000698926),(1497,463924642386993193),(1498,140204712845505),(1499,463926291654434857),(1500,1026918033095172228),(1501,108313439215748),(1502,4575211414528975290444),(1503,4169419068205819101221),(1504,69827176046639),(1505,8254840870),(1506,15089684372816524361732),(1507,15089684372815383511044),(1508,454910296977645593),(1509,247725470047715335),(1510,1148550411030372535),(1511,9408979023552426025150),(1512,66498004196050639228895296),(1513,9408924951217557602464),(1514,869298094457880736),(1515,1107991623957405846),(1516,14429986870),(1517,69827176439887),(1518,1153060607593291940),(1519,1139531664957341822),(1520,16980090944),(1521,1139543212782264511),(1522,68725651284027),(1523,14905216937577322717223),(1524,968374535333232772),(1525,563012082607079492),(1526,563003285440167968),(1527,572025879736918076),(1528,53330676416537),(1529,161079661477892),(1530,1148518521837396118),(1531,4612194980717128228900),(1532,9408965508355497582782),(1533,1085491219885859022),(1534,1148557009039663292),(1535,801732003204415542),(1536,864794493823778968),(1537,631425591586592153365460287678),(1538,33853465129440271045066768),(1539,101166076141600),(1540,9076766462650871070886),(1542,9408974517205159870566),(1543,37480832969667857997201445),(1545,1247550429136035916),(1546,563009883046682656),(1547,59380406648917),(1548,9445602263833278513312),(1549,563009333827764284),(1550,167679415926828),(1551,33852284393686771224117264),(1552,59380406231045),(1553,7084297404314439647286),(1554,59380540940324),(1555,56629546901545),(1556,13429788193594314162225),(1557,3959873574),(1558,68726255427661),(1559,46180696375300),(1560,9408979023553701462238),(1561,1153061709319749815),(1562,20771662115917615945649282286008549382),(1563,968378385771675814),(1564,68726725025851),(1565,12616884261),(1566,5963751411287831758925739235262468),(1567,118209782145156),(1568,9445881516150925017278),(1569,84030527453301166380867602),(1570,9408979020803647135934),(1571,139104261480615),(1572,12684107808),(1573,563003286044188704),(1574,5963278512146756822074980332527622),(1575,53331616120840),(1576,62129655373895),(1577,68726255394893),(1578,56631426277455),(1579,7084351460706658254912),(1580,12953559164),(1581,16980123831),(1582,1153061709319692471),(1583,77379185420048368298098742),(1584,55531914166277),(1585,46181031919620),(1586,108312969494662),(1587,4612140933121606918180),(1588,77380661380308928101482672),(1589,59380540940356),(1590,454889953395154949),(1591,319778115947659271),(1592,90716957876292),(1593,8523595835),(1594,55531578957860),(1595,307037240588845604125068541956),(1596,17046650974),(1597,53330877554705),(1598,68725651497020),(1599,968380035508920470),(1600,74357461157846294518218887),(1601,9076798002144061317270),(1602,55531042119757),(1603,8523726907),(1604,1135030266232520901),(1605,9298167939327409692882),(1606,77380661434359820882550991),(1607,1148557009375207615),(1608,454917442997919749),(1609,68723839295520),(1610,1819489987478298665),(1611,74357830281905344559374511),(1612,140204713058477),(1613,9445602263833748308143),(1614,609134207365628273693404889238),(1615,77380661420849020725026988),(1616,1148557009375445175),(1617,9076798001594171441302),(1618,50583642480708),(1619,12819292332),(1620,1139540462862303419),(1621,69825297047574),(1622,9408947495606255362220),(1623,55530034888709),(1624,463901000940683272),(1625,463926292258414633),(1626,1026939476592181380),(1627,1148557009375445207),(1628,138553499295951),(1629,9445872508951535780027),(1630,1837521980522930254),(1631,9445872513900143394990),(1632,13221568582),(1633,486444289656987689),(1634,633902378211985201893505482950),(1635,77380661402831873436410028),(1636,1824027674583752780),(1637,1783495277937418316),(1638,122610177990860),(1639,14967038156),(1640,140202162454711),(1641,563012082606932016),(1642,77078245480477032680317118),(1643,132504104681649),(1644,53332622442513),(1645,16845832356),(1646,9076798001593969721415),(1647,9076798001593969074199),(1648,609136625549340423124380074134),(1649,828731057691656277),(1650,9445687834975513772048),(1651,562985690770808864),(1652,609136625549358428175966994566),(1653,103912238317660),(1654,633902378359595187678180262094),(1655,8191327264457340936230),(1656,8523395679932774531204),(1657,9445881522748665798861),(1658,9445881521099734130863),(1659,6493974569610130817159),(1660,15053002578593220976646),(1661,53331616104480),(1662,292764215503224854),(1663,463926291318824992),(1664,68726255534157),(1665,132503634845865),(1666,77077913394052658443714729),(1667,130307430326404),(1668,463924644199129120),(1669,463901001544548359),(1670,56631426162767),(1671,14462814868921438027822),(1672,7674638256168252850309),(1673,74355948497810652570968233),(1674,1148538315999994054),(1675,1315111017260556292),(1676,5172623582532897679568312717508646),(1677,131407076188294),(1678,1013431426489106636),(1679,123709890928846),(1680,1992356458997280194564),(1681,53332622385169),(1682,9445881522748464226476),(1683,9335178533710866424028),(1684,122601385640006),(1685,1139534415280120004),(1686,9445872513900143747292),(1687,563012082606833724),(1688,563012082606972988),(1689,55531042029576),(1690,8892375604549394137252),(1691,74356907728502485467472007),(1692,130298906689604),(1693,74357129233564152391721113),(1694,9408979023553701093560),(1695,62128917299232),(1696,7969822190145161535621),(1697,972878684850626695),(1698,84122774061188),(1699,8855513613009849483408),(1700,77380661164111953577476256),(1701,131406002446470),(1702,1049447026616762533),(1703,56630687957060),(1704,108308808261712),(1705,972878685320454279),(1706,1044961020786180260),(1707,1026921882056982660),(1708,9113515823514512384134),(1709,121506840191070),(1710,120960977641668),(1711,103912372674652),(1712,1085495068914892973),(1713,62128917299292),(1714,1062977070912282788),(1715,100615448576132),(1716,12282159236),(1717,9076770979996407218326),(1718,609136019573626447386241253544),(1719,855785096552300583),(1720,572019281391935567),(1721,1842020078028251140),(1722,28413077566733106960080900),(1723,990910679573217349),(1724,77380661294714143680905388),(1725,7121298999747664085137),(1726,62126970576913),(1727,9445872506202488479932),(1728,563000535318634528),(1729,391858252256043033),(1730,9224480049372071608498),(1731,572025878730129458),(1732,108314513309830),(1733,8117526774614171517062),(1734,9445746397716005191833),(1735,9445881516150320775343),(1736,828750302635163783),(1737,77380661294717441678770326),(1738,1013430876733325465),(1739,77077913344508114605703313),(1740,76473450434700800018350225),(1741,125906699305093),(1742,125906699231385),(1743,9445881521099398504670),(1744,441397847553171511),(1745,9445881514501254799550),(1746,9445881516150522241214),(1747,9194487876),(1748,8523368657784919343254),(1749,972883634733392022),(1750,972883633726759062),(1751,47832446984196),(1752,125907034931369),(1753,8744788136213570273445),(1754,1153061708313141438),(1755,1153061708312993982),(1756,1153061708514320574),(1757,1148557008569901229),(1758,1148557009711145135),(1759,77379554490087314904318097),(1760,9076770979996205965462),(1761,828755250437603473),(1762,118761551708365),(1763,9408879927867479834831),(1764,35736879628305),(1765,1013428677710028996),(1766,9076798002144061571207),(1767,999917878962151559),(1768,9076838537839242788999),(1769,9335137996365948010660),(1770,17593863946257),(1771,391843406298685448),(1772,69827377766487),(1773,9408852905719624155286),(1774,11207630870),(1775,74357129229057803783684231),(1776,7121289990348714901657),(1777,1153060605781082265),(1778,9445872500154369015961),(1779,1130525566757953671),(1780,69827377897575),(1781,9445881507354093682848),(1782,9445872502353862238396),(1783,9445746396616225063065),(1784,118207836004499),(1785,77380661308244735987212496),(1786,77380144857966262831538351),(1787,9445872495206566863053),(1788,1044962122512498852),(1789,1139548159779504321),(1790,972865490711134217),(1791,8892371076208741654664),(1792,62129789476881),(1793,1135039063399170237),(1794,9076798003793396162695),(1795,508967236401635369),(1796,77380144848956864486310063),(1797,128108541542441),(1798,972895727750684808),(1799,609136020754362200886062203014),(1800,62127776063527),(1801,563003285440184388),(1802,9076798003793396162710),(1803,1108005919353659542),(1804,76473782453557429774450736),(1805,1148518522240155798),(1806,9335137994716412084412),(1807,7932955736241568268438),(1808,1148557009375502556),(1809,13503584177088541343783),(1810,9335065929974743187652),(1811,1148557009039925461),(1812,8523224525002509721750),(1813,7969880750134456926341),(1814,8302025743848535490655),(1815,12349530276),(1816,30829748465705265861550086),(1818,9224227824150620029075),(1819,12617965737),(1820,15369429161),(1821,103366643876004),(1822,1031427681311719593),(1823,968379483134885942),(1824,8523251547150365376678),(1825,47834460635158),(1826,9408911461862038323398),(1827,125905155539078),(1828,9408924972660920205478),(1829,88859848212345678522023942),(1830,1040457421293019305),(1831,563003285440069692),(1832,8744693534779314937998),(1833,117108324352147),(1834,9445872513898734149806),(1835,855784545857093785),(1836,67103426629303556386209934),(1837,67707742059747068282609814),(1838,8302034750497363517593),(1839,8449626711987856973988),(1840,391858251249369095),(1841,72846562344937562689806512),(1842,631424986976139899957829845014),(1843,1139534415213011097),(1844,14161477796),(1845,5192923331761425220963724221186220),(1846,1139538264443338925),(1847,9445602264933595422873),(1848,1139548160517701693),(1849,626473221911529387229417177120),(1850,59928753053766),(1851,27204004159657838140555282),(1852,130306356584580),(1853,631423777755100336306609701014),(1854,140200686117053),(1855,9445602264933595349041),(1856,92919001432209),(1857,125907034923177),(1859,6789163015433339715719),(1860,828762947488784520),(1861,4169428084752130580505),(1862,138003474981060),(1863,945858738031607955),(1864,7674633757517434462344),(1865,307043285955912527111399260236),(1866,572010485164728352),(1867,12839492372788973043793),(1868,4685909891720273322016),(1869,7969862727490080022661),(1870,121510263562405),(1871,77380661380305078736593041),(1872,139103322169557),(1873,9445881518899099844731),(1874,3800484168587807080484),(1875,463893304023654407),(1876,9408979023553500029150),(1877,1153060606586691772),(1878,47833453633555),(1879,56630687506451),(1880,633893310382813301946463813784),(1881,33539064520742),(1882,463901001477644326),(1883,761192459464155268),(1884,60480052543575),(1885,60480052568151),(1886,8117526710835718258758),(1887,9297834621270286139446),(1888,9408979012556504359090),(1889,1153060609002799277),(1890,139103322218702),(1891,10846928735012546469897),(1892,1134976383651856408),(1893,423386199231766547),(1894,255042852133805447216663412740),(1895,572025878461669447),(1896,4649011904371877331020),(1897,62129185644621),(1898,47832447107091),(1899,563017029335531597),(1900,13503584176538181550119),(1901,13195347542020),(1902,67707742059738821945401494),(1903,1315106070062211076),(1905,8301994206005149507720),(1906,563017029805154349),(1907,77378373754334915199312032),(1908,10256777044790389964818),(1909,17114587340),(1910,72240106916522971331068040),(1911,972894629849800851),(1912,999917878961823879),(1913,999917878961578119),(1914,69826371084375),(1915,8302034716959037333646),(1916,69826370789398),(1917,38386900045993434027507756),(1918,2619680866042317520900),(1919,124809335447748),(1920,53332622811168),(1921,1080990362929848399),(1922,30829305680793252013326340),(1923,37480131907821365780660300),(1924,255045268767824442580340498436),(1925,1071983720276615337),(1926,17531416839961858464342022),(1927,62129789739056),(1928,53332153065540),(1929,122610379243724),(1930,495452587550883862),(1931,495452587550908438),(1932,485326600881513494463178973208),(1933,8560118009301034123397),(1934,71939646596761015184359593),(1935,1107986125392388246),(1936,14161494171),(1937,3542193746401240399948),(1938,572024230469533775),(1939,69824827506767),(1940,103366375317668),(1941,13195683086340),(1942,1783478785128718412),(1943,13503521126143398363185),(1944,1031424931928416389),(1945,77078245480485829779841196),(1946,27203967239140392348729348),(1947,117661570228361),(1948,74357830308926942525276326),(1949,7969952809929598566553),(1950,9076870068535266394247),(1951,463926292795285545),(1952,499956190131183666),(1953,463901001410486280),(1954,309519165997544756920166334510),(1955,9445881521099197178046),(1956,1071984270166507591),(1957,391859352639684612),(1958,3210048751038498021398),(1959,391851654179504153),(1960,14647264289761727758386),(1961,423386199232012307),(1962,9408979019154983493822),(1963,100617260662937),(1964,572008835561480217),(1965,572010484828921881),(1966,1026921331629957252),(1967,47833453879321),(1968,1107989974287311014),(1969,427889798121185318),(1970,3800484194979173294118),(1971,160531650773029),(1972,55531914371117),(1973,968375085693083784),(1974,25993934493259411985842180),(1975,463918594066268167),(1976,161082346160172),(1977,68726725238869),(1978,135802304004260),(1979,122604069773350),(1980,26391030824985),(1981,572013783363805225),(1982,38085295888475773427105836),(1983,126457663250599),(1984,69827377856572),(1985,255045269358156281734655688708),(1986,572019281593335895),(1987,1013428677844074649),(1988,1062975421309026341),(1989,17531453733450004876681220),(1990,563003286044237904),(1991,828731057691697237),(1992,10773353456489376055300),(1993,14647174208971610841094),(1994,277317913642401565425711497232),(1995,572024229798355023),(1996,46184119066630),(1997,30226244885681618611650564),(1998,68725584339012),(1999,68726255476821),(2000,454899299512557576),(2001,727939876666328871027303718935),(2002,454917444138770437),(2003,463926292795146247),(2004,463926292795170823),(2005,53331481591816),(2006,454917444944371744),(2007,2271751207637107473953484406128649),(2008,572025879736983633),(2009,29017540436006924584230928),(2010,563017030879060045),(2011,572019280452378672),(2012,43985028849689),(2013,143617668984422448746939432964),(2014,62126769537065),(2015,423386199433338905),(2016,68726725271643),(2017,423386199433158681),(2018,15053106176229332729888),(2019,14610393325660497461292),(2020,1107989974220087446),(2021,117661570228375),(2022,68727060570157),(2023,436895898468458528),(2024,391843405828792327),(2025,30829748429675369062522886),(2026,508966137762521136),(2027,6375989316),(2028,13221224527),(2029,1013431976379195575),(2030,69826572509254),(2031,563017029469773901),(2032,69826572509243),(2033,8523409194030192042134),(2034,66498041314734712009228384),(2035,995365344221339735),(2036,68915560921586091460599958),(2037,67627347927078),(2038,572019281996005414),(2039,463918594066292755),(2040,43985163067409),(2041,240189082819664412155060797484),(2042,14647106637931078631428),(2043,56630687752199),(2044,508950742452011053),(2045,414377900465774601),(2046,53330676359185),(2047,252569994812406485323683512324),(2048,62128782958640),(2049,39034273587204),(2050,423386199433084932),(2051,55528558764037),(2052,38085775490320789081276492),(2053,140204712927415),(2054,37936372719621),(2055,427889798859579414),(2056,2089311044680208033113542966165508),(2057,14499388562457818710020),(2058,9408979023552627589310),(2059,1148541060550230070),(2060,123616465476733266517180420),(2061,52232909922372),(2062,3800421139084214607879),(2063,126455112851599),(2064,15053115169133661093947),(2065,572025877991931983),(2066,1751952487889862727),(2067,631425590479436173188988141584),(2068,215427259129071415233020575750),(2069,9408924975959052632247),(2070,1148550411634614455),(2071,980486898641324024753576853548),(2072,906210496284201217608028479537),(2073,8523726947),(2074,686634336996225828361648847588654983769202202581152399378),(2075,82471828324406),(2076,68725584339004),(2079,88859811120683203371794438),(2080,869295345343185022),(2081,9335065917328413032608),(2082,123315119501576697106964502),(2083,2089311044680134223620899460161575),(2084,1148549856643383350),(2085,10268688438),(2086,120959232098428),(2087,120954735788096),(2088,74357498236005667501957255),(2089,74356059178275094828253334),(2090,3221561349),(2091,8117134907564345196560),(2092,1135008819244875800),(2093,139103321989273),(2094,1139516815039709208),(2095,67707742059752017695547542),(2096,423388948346871832),(2098,132506252427473),(2099,74357830277398994273820838),(2100,9335083949869669654692),(2101,7305658333200229924999),(2102,3763586205431351590988),(2103,3689794720588882346055),(2104,14905518706793661481010),(2105,1783487578738401321),(2106,1783494178157273166),(2107,1153061709319430297),(2108,413801968990553399821884927436806659604488),(2109,243207575561093124),(2110,76473007717346079250292900),(2111,563000536124137532),(2112,633894217187642256193265385572),(2113,5192928284428645720626264068882596),(2114,76473081517833172970610852),(2115,68726725247027)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2749055,get4 s2749055 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2749055 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4012398c2e7056d 0x23c188847506f6 0x4182188c4590d42 0x23c188837b89c2) (w 0xcdc59b43118976 0x1b3c43f85f10d1a 0x22ca25dc6a31a5a 0x3fc2350c6fd0df6)) (q (w 0x365c2b3882d0842 0x328445d479f8e02 0xcf425d47cf90f6 0x11c0e544bb8f9e) (w 0xdac1cb87ea8f9f 0xf3a467c48f0fd7 0xd4637496d8d4a 0xe401881d89507))) (q (q (w 0x582541ca83091e 0x34b2593c34b04c6 0x159c413844112da 0x2abc383816b1b32) (w 0x1c1c38488889817 0x1f6c1ee8fd49823 0x365e805884a98df 0x31be80084b718dd)) (q (w 0x222c346832d179d 0x1c2c45b4e3390f6 0x1bfc37e88889d0b 0x3b8474288929dc3) (w 0x3b8661988729d0b 0xeda7eac0e5091d 0x3d1a7f8c2bf0912 0xdac23a50058c2e)))) (q (q (q (w 0x1bcc3448856a077 0x12fc338503d8d46 0x15cc30b8f38a0c7 0xcb43794f398d12) (w 0xc41de50898d1a 0x422e1ff83fb091e 0x42361ff80e9091d 0x423e1cb80590775)) (q (w 0x1aec2ee87c10ff1 0x69c2d250918ce2 0x42561fd83b6a127 0x123c54b83b31879) (w 0x1286250903e987b 0x31ba562c0f71589 0x1804838509784ca 0x84c0ee50718db6))) (q (q (w 0x1ebe3d7876aa133 0x1640558039091d 0x1efc3b583972137 0x356284ec0012116) (w 0x9947394d59808e 0x27d44bc8ad29ce7 0x232c82c829f157a 0x427e42288bd1102)) (q (w 0x2ec3b587771879 0x212c6508858987b 0x40a424750a190ba 0x40a600e84591a42) (w 0x20f2850d0a1213d 0x49a6cbcd97202e 0x5ac07b8e2f1362 0x211c44188b705ba))))) (q (q (q (q (w 0x141485082651b2e 0x41dc44949b1a13e 0x3a1482e8873106e 0x40a24d8d09f1362) (w 0xdac84e87bf187a 0x11d261ec459003a 0x365e1328c3d18de 0x30f280bc67b0b1d)) (q (w 0x302a83bc5130a22 0x1f6c42c83d107aa 0x98c40b4c0b89ae 0x5540b78307069e) (w 0x20fc4218eb11c3a 0x135c24184711816 0x2b12605c45908ea 0x22cc16e8d2d1d86))) (q (q (w 0x1414605883d115e 0x212c22c847509ae 0x214c3838858958b 0x144c2889077158a) (w 0x144422c8d971362 0x2132562c9b10a26 0x230a562cac520ba 0x26943488c3d15be)) (q (w 0x3dc0b5812700a6 0x211444088b520b2 0x26c42888513158a 0x210a4d8c311011e) (w 0x142c61e4ac5a092 0x39cc25d4adf8a0e 0x14fc2a0885d0d46 0x116456f847509ae)))) (q (q (q (w 0x224a25dc50d0a0a 0x316c56fc83715f6 0x5a437f83609817 0x220c1738ba70636) (w 0x12ec605883510e6 0x26c42868ec90a1a 0x3aa225dc311011e 0x26c64c986890c4a)) (q (w 0x89c8408d2d1182 0x302e35186d30d9e 0x302c4578d2d1165 0x163a605c6a30d42) (w 0x39ce2f18d978b76 0x22fc46288c90ae6 0x99480050499816 0xffc20290932092))) (q (q (w 0x3945c650778a0a 0x24944d8888c971b 0x5c0ec49b1920e 0x427e76a8729003e) (w 0x252c1b0823d13d9 0x1c147f282e70666 0x3644638e071122 0xfec202848f0f3e)) (q (w 0x14144658ed107fe 0x3b6a3cfc8b502d6 0xefa4a5c26520aa 0x5dc6f14fe58026) (w 0x3a1442388b71126 0x5dc12383609bc7 0x19e45e750a185ce 0xc6c17383270562)))))) (q (q (q (q (q (w 0x20f445788891b76 0x429618d90a0a147 0x2aa853cf39118d 0x39c0d2848f006a) (w 0x190a854c7650e3a 0x2a5c60590ab84ca 0x1a8c36785cb0762 0xad484288c0a15b)) (q (w 0x81c840817d2106 0x32543c1894b03ba 0x2ac14a8297033e 0x1c943e287630ce2) (w 0x741b487290e32 0x42b45c686fd0d46 0x116454b83970dfa 0x172c7c450818766))) (q (q (w 0x3e26132864303ba 0x15cc7c48e731191 0x2bf2739c8c5117e 0x3e2435088b31932) (w 0x420445788b10ae6 0xec454b83b31ce6 0xda428284590912 0x36bc24746a1897e)) (q (w 0x23c22c86a11ce7 0x3b42350c01d0622 0x1a8618886a106d6 0x12b441281670251) (w 0x1a47629081907a 0x123c06c89ab00a6 0x1a841fb83ff20ee 0x1164241847106d2)))) (q (q (q (w 0x1a8604783110976 0x217283bc1a70585 0x122484b90771816 0x415a605c4d70a0a) (w 0x1f7c854905504c6 0x12dc26b8517212e 0x11d4605848f0176 0x11d4605909508b2)) (q (w 0xc4425d84590d42 0x2f1c82246a1811e 0x2f1e00e8daf171a 0x200c82a82590ef5) (w 0x67c4a586111db6 0xb0c77c8297034a 0x5841a54c0b857e 0x1a7c0fe8b3f0eba))) (q (q (w 0xaec81787c10ce2 0x764128825904c6 0x36bc009801b20aa 0x3dec60580e71296) (w 0x1d7622c8513171a 0x231c055819d1e71 0xecc38c8f890ec6 0xda446583970762)) (q (w 0x381a7c4c8bd0ae6 0x16e446385ff0762 0x3e2476a819d1e72 0x232c45e86890ae6) (w 0x2a5c4614f89871a 0x3e2622c84891f12 0x231c0be85bb0b25 0xaec64a894b03ae))))) (q (q (q (q (w 0x1f142b98671052e 0x252e05d88bd1186 0x1f7c28b84bf184e 0x39c85487290e4a) (w 0x11647c4848f0176 0x741b4875d0d42 0x3e2604783110976 0x185c4a586950ddd)) (q (w 0x1ca439286890e02 0x381c05d88c3118e 0x1014845848f2126 0x747c483ff07f6) (w 0x22d4282845906d2 0x12ec3ae86a11196 0x409a4a5c08f0622 0x1e7c1ea9097155e))) (q (q (w 0x252c23a84d7096e 0x1d7435088451196 0x23c18884bb08b2 0x3aa431183ce8d43) (w 0x4294446475d8d12 0x428c27b875d1082 0x1d7674290491bc6 0x1d7483990990c7d)) (q (w 0xa5c0cf8ed90efe 0x1f143b186710156 0xecc394871f0e32 0x12d425f83970762) (w 0x42a43ef88030a2e 0x2e341b4850508b2 0x11642448a97003a 0x18fe00e84591ce6)))) (q (q (q (w 0x1a48408ec51361 0x309c06c89ab00a6 0x18fc1fb83ff091e 0x116424184711bc6) (w 0x15cc6cb463f8a0a 0x252e5c687ea8ebb 0x213231fc63f0a22 0x3a14282903d0666)) (q (w 0x1a8404783111bc6 0x309a4d8c1cf0d62 0x12ec4d881a71ec6 0x26c60e783110d62) (w 0x1f6c76d83d51fc9 0x26c42898511211e 0xc44358845908ea 0x12ec5c681cf011e))) (q (q (w 0x39ca4d8c1cf0d62 0x11644d8801d0c7e 0x1ac4350808f0976 0x3b6a31fc1cf0622) (w 0x3b547b789b18f46 0x7476d4d97834e 0x3d8e0e7808f1bc7 0x11647b180e7119d)) (q (w 0x18fc28386b10976 0x12ec5c681cf0622 0x23227b1c1cf0d62 0x215448381f91752) (w 0x3e263588bd11d26 0x409e76a87a301a5 0x409c0d38ed91f11 0x1efc3c9880b0e6e))))))) (q (q (q (q (q (q (w 0x11d426b853f09be 0x12ec04784591ec6 0x141c286850b0d62 0x3e260e783110c7e) (w 0xd2c6d08c950699 0x150426f87bf0f92 0x142c22c8f6308ea 0x12ec31f8f890a0e)) (q (w 0x365c0e783110d62 0x73c04786b10976 0x3d8e5c687288c7f 0x142c1e3909d003a) (w 0xc4422c836b0a0e 0x1da40c34f89839e 0x3e2461e502f8e7a 0xc44283850b011e))) (q (q (w 0x29845624f89839e 0x40f61098186958b 0x11647c48e1310b5 0xbc43c04f898c7e) (w 0x1d8c3b485710ce2 0x12fc7e09039207a 0x7425d808f187a 0xc448458a83000a)) (q (w 0x3ffa2b8c459039e 0x2f424786710766 0x23c22c90290176 0x30f425f801d039e) (w 0x15c40e7808f0622 0xecc83d900e8767 0x23c00e83110ae2 0x20d21d9c459039e)))) (q (q (q (w 0x426a2b8c2d905ce 0x1cf43c9876907fe 0x1400080d30e6e 0x41bc6c38ed08f03) (w 0x3b6c24780bd07fe 0x1c9c8464d87a0f6 0x40fc3b887770f32 0x361c00180130036)) (q (w 0x94c32147278f02 0x1c9a6c3c63b0c2a 0xecc23a84b709ca 0xc4404784590976) (w 0x123a7ffcf89039e 0x1164807c0e7072e 0x40a45c68edaa053 0x747ff81cf011e))) (q (q (w 0xd8431289eca053 0x411638283330dea 0x4aa7b1cf63078d 0x8fc4f650499a8a) (w 0xb9c0bb90a106ca 0xb9c82250578e0a 0x230c45a87751196 0x3b4427288311122)) (q (w 0x3cba822c4b70a0a 0x415477d86df04ba 0x2e343388edb052e 0x1f040d2819f1016) (w 0x41d43a090270f7e 0x11642cd869709ca 0x73c18884b7011e 0x23c822885b20df))))) (q (q (q (q (w 0x3e2431f81cf0622 0x11647ff902908ea 0xfec81483b69f13 0x73c1888f8907fe) (w 0x2ade34d8ab69f13 0x1d0454b80bb01a5 0x3b7a7ffc01d078e 0x1cf4541901d0ed2)) (q (w 0x23c22c80d31db6 0x93c0eb4769839e 0x3b7e15b835d02fa 0x220c0ce829f2081) (w 0x2e9c2b88ac51dbe 0xc1c3b48fef109a 0x153410886c102aa 0x747ff83d307b6))) (q (q (w 0x23c22c84e11c26 0x141c286850b1f12 0x12ea108c1cf0622 0x73c04782111b2e) (w 0x2b7c43942119f12 0x2b7e1839038958b 0x365e0b481711079 0x1a341968a791ad9)) (q (w 0x5dc4294a79853e 0x91c82b86f49dbf 0x214c41887051dbe 0x91e426857110ba) (w 0x21642b8c70d1509 0x214c6f4884b203b 0x23c123884d1b2e 0x3e240e783110a0a)))) (q (q (q (w 0x23c4d842478422 0x69c76a8f6f039e 0x2a5a123c2471f12 0x2ac029812701b2) (w 0x1e8c7b787190ec6 0x1dd40d382e71daa 0x91c25d88451122 0x23c22c8f890422)) (q (w 0x762108c63f039e 0x288409342479ade 0xb446ac81509363 0xa7c07b832b059a) (w 0x142c0478c3c9ab3 0x384c0e783110a0e 0x3fbc3b44d6f88b2 0xb0c0d28de29edf))) (q (q (w 0x35bc6f1cdaf171a 0x23c22c8e13003a 0x40bc0694d6f839e 0x2a5a7c4c0051506) (w 0x741d987690176 0x3b421d9c45908ea 0x3cac3b4c48f07fe 0x12dc6b7808f08b2)) (q (w 0x3fbe27281cf0622 0x123c07487d10e89 0x96413284e907fe 0x3fbc001905504a2) (w 0xecc25b84e50f02 0x73c047831108b2 0x145a1d9cd6f0422 0x1dfc3f187c120c6)))))) (q (q (q (q (q (w 0x2f476a819f03fa 0x123c1ff8f891db6 0xf6c76841fd9b5e 0x7f418590390d82) (w 0xffc7b78be51ade 0x11d400e8daf091e 0x116410883b3011e 0x1da20fec1cf0622)) (q (w 0xecc6b784591b5e 0x13940e78311096e 0x3d443bf47d183fa 0x325235ac3090d6a) (w 0xd2c34d81610ebe 0x123c15d86b52122 0x9940d384e907fe 0x1e8c128825904c6))) (q (q (w 0x7f427287d120aa 0x73c047831108b2 0x7f61d98d6f0422 0x1c9c3c08f2b152d) (w 0x14446b786971fbe 0xc4404781fd08b2 0x99427443b3839e 0xecc82a825104b2)) (q (w 0x23c22c8c3d08ea 0xc4428985111ade 0x8440fe86971fbe 0x41bc23a43b3839e) (w 0x144c1d98bc71ef6 0x73c188845903fa 0xece0b0834e83fb 0x378a274c06902c1)))) (q (q (q (w 0x23c22c8475003a 0x1ad60e781fd0976 0x3b644618e93214d 0x232c45e819d034e) (w 0x1d0481387bf1016 0x1ad429f84df197a 0x1a84285850d0a0e 0x18fc10881fd0976)) (q (w 0x7f60e7808f0622 0x8460ed8031091d 0x17345908acb0d81 0x7f422c87cc8977) (w 0x1a868238ea48c7f 0x7f435ac4591391 0x1e061378b9c8e4f 0x41e23e6c4b71da1))) (q (q (w 0xa74041816303f6 0x2da4399878d0eb6 0x76c39b873d0e76 0xe401880d31506) (w 0x101c24780bb20f6 0x176c3e683ff07f6 0x2e443bd429d8b9a 0x40fc3b887cd8ea2)) (q (w 0x1e8c336856f045e 0x4c00d90071f4a 0x176c14e80030002 0x12dc22c8c1b0d66) (w 0x7f427084e50622 0x1c9c23981cf011e 0xa7605d87688007 0x139418884b708b2))))) (q (q (q (q (w 0x1da60e7872709c2 0x1f4601c803103b5 0x58c24781fb0af2 0x101c2028083061a) (w 0x1e943ad83ff07f6 0x1cec3c987330f1a 0x3b6c39b873d0e7e 0x16140c0876901a6)) (q (w 0xc35b8c210afe 0x139418884b708b2 0x73c04781fd09c2 0x2482001c72708e6) (w 0x1a5c5e081d7046a 0x40fc03487810107 0x306c53685db16d2 0xed432145798d2e))) (q (q (w 0x18dc1df473383b6 0x1b7c308873303aa 0x60418681fb189a 0x15bc2bc86b70b0a) (w 0x2ec05e848f0ce2 0x1efc4058697000a 0x3e942b7903e83ab 0x34c00080130036)) (q (w 0x1e9c3c881d50af3 0x144c2cd87790e82 0xc4425b84590006 0x73c04781fd09ca) (w 0x1e0a001c72708e6 0x176c338829b0d42 0x7562b785810d66 0x32541ff81a10421)))) (q (q (q (w 0x1cdc39f87930e46 0x7f20d0c0d31db6 0x2da42bf421186e2 0xa720eac56f03aa) (w 0x1dcc2bc429b896e 0x12843a4429d8e76 0x2a0c76d80e90026 0xc2459381da8943)) (q (w 0x3b6c0d080390062 0x23fc250801b0302 0x41d41ff8405091e 0x116414d829d0eb6) (w 0x18fc0fe8c2d011e 0xc440018727096e 0x40c41a44039839e 0x176c2e686b71df6))) (q (q (w 0x1efc40585850106 0xd32041c4b70a26 0x325411a81db09d2 0x306c36f8309126e) (w 0x754041818116d2 0x84405d80bd091e 0x1efc34b863f08b2 0x12dc0fe8c2d0a26)) (q (w 0xe42cd87610e4e 0x73c0018311011e 0xe428987c3053a 0x23c1888727096e) (w 0xe0e781fd185a 0x116481a4039971a 0x7f461681cf0622 0x2a60b180a88107)))))))) (q (q (q (q (q (q (q (w 0x58e3c18c1f0ebe 0x1e343ab80a904dd 0xbdc06087530e9e 0xfec203848f02c6) (w 0x1e8c0cf808307fe 0x3b6c0098019200e 0x173435b866d0ade 0x160c54186b30bb6)) (q (w 0x12dc270808f0b0a 0x1c9c01c81cf0622 0x7f400184590422 0x123c81287368033) (w 0x6400d8daf01a6 0x116439384b70072 0x30b40e7808f0622 0x1d6200cc1fd0006))) (q (q (w 0x98c1a581610f9a 0x19b476d900704a2 0x6404785831506 0x73c18884b709c2) (w 0x1acc22c82110072 0x1c9c35b81fd0bb6 0x2da414b81a08107 0x23c2ed80830036)) (q (w 0xc4425b8019185a 0x11643938039039e 0x682001c1fd0006 0x306c61083090616) (w 0x12dc01c82110006 0xc4404784590e4e 0x640fe8c2d039e 0x6614f8f568007)))) (q (q (q (w 0x413a01cc1a71ec9 0x4aa041c4d70a1a 0x407a054c0f702d6 0x3afc57b81510b32) (w 0x211444080f70656 0x3fa20b1cd9720ba 0xa7c16e80f702d6 0x20dc43988890343)) (q (w 0x1414047808302c6 0x7f42bb81cf0622 0x24ca041c7270006 0x1a8c30a860f04a6) (w 0x22444498bd117c2 0x1efc4058039209a 0x143429f854109be 0x12dc26b80030a16))) (q (q (w 0x20c0e783110e4e 0x3e94808403983fa 0x15bc6598fa90982 0x216a041c1fd08b2) (w 0xe442941638006 0x1c2c1738eb083ab 0x11c40b181d50d7e 0x1c9c26b85050906)) (q (w 0x23c01c83111b2e 0xd3a01cc84d039e 0x18f42a185cb1ce2 0x1be413285ff1c0e) (w 0x1a8c346833f1086 0x141442388351942 0x3b2439384d72096 0x143401c8003011e))))) (q (q (q (q (w 0x30820b1c1cf0622 0x34a0ead0071852 0x381c0ea829b971a 0x1ff440590271db2) (w 0x137c65e87bf0e82 0x58c04187270a7e 0xc44285850d0a0e 0xe400181fd011e)) (q (w 0x2afc4c94163839e 0x73c4a441d59e66 0x101e3468c9e853b 0x20d437e86a31216) (w 0x412c41e8847108a 0xc0b1872709ae 0x73c04783110a0a 0x5f400c884a8943))) (q (q (w 0x3a22274c7db18ea 0x15e616e829f0fe2 0xc0fe84e90539 0x144c39384b702c6) (w 0xa7625081cf0622 0x60c3368daf057d 0x11643ed8c750982 0xa740b1800303fa)) (q (w 0x12860e78311096e 0x12dc25083c10f3d 0x1164422872709ae 0x73c001808f0622) (w 0x2d6c42044a182c6 0x2cdc37a86890bfe 0x13041a08b028983 0x210437e890b0d12)))) (q (q (q (w 0xd044c944c1908e 0xf9440086470dea 0x1b3c492816b0ace 0x130442e86a30dfa) (w 0x20c047816310a6 0x128439384d7096e 0x14140fe8577053a 0x31d2041c1cf0622)) (q (w 0x302c3ed8daf0036 0x3dec5c6821108ea 0xa7404185110a26 0xc4422c803902c6) (w 0xc0fe81cf011e 0xddc80c83c68007 0x11640688475019e 0x21340b688188073))) (q (q (w 0x1ddc0fd81b08107 0x16841ce8725068e 0xd1a0b1c56f11fe 0x184c0fd82351f4e) (w 0x2f480c880d02c6 0xc22c867101a2 0x9c44f641638ade 0xccc382836506c2)) (q (w 0x7f600188488363 0x1c341458aff15c9 0x9f44f68d488423 0xef214ec93f04e2) (w 0xc4606781170fd6 0xc1c1598f190d81 0xc4441f8db1031e 0x252417289b70a86)))))) (q (q (q (q (q (w 0x116470983690a0e 0x63c2e08d548623 0x128642c8855068f 0x116470983690622) (w 0x36c2188c94905ca 0x252418888bd18b2 0x5c442943118d6a 0x13040d888528983)) (q (w 0xc4442e894905ca 0xd9c13e83268363 0x1e4007431186c2 0xa2c175894089d3) (w 0x7f442c85818e06 0x3bc27445a18362 0x12b409581311aa6 0x14f44db815508e2))) (q (q (w 0x6c40fe82eb0906 0x1c1442944e98b42 0x26c22d0c2eb0622 0xffc1fd848f01b2) (w 0x1b0425f83db1da2 0xc1c17584750d7a 0x3b7c42d84590b42 0x21740d881fd09d2)) (q (w 0x2a9c18387ee8363 0x33ac15a44e9856e 0x164c2cb86830b96 0x13a60c784e88b43) (w 0x183e07b833f1351 0xcfc488867f0de5 0x2132309c68d01ee 0xcdc57c41b18362)))) (q (q (q (w 0x233c23a463f8d1a 0x422422c884b01c6 0x20c406786ff0d46 0x1a8628281b10a0e) (w 0xb9437f84c11535 0x21740d886a11292 0x1f9c150892c8d43 0x1ace18d82b70562)) (q (w 0x250418883151259 0x1afe17586ff02d2 0x3b9a204cc8f0811 0xc4418e8315064e) (w 0x1bfc20443118dfe 0x1afc0fe44098636 0x39aa0d8c1b10d42 0x24b44a78e830d4e))) (q (q (w 0x410c4988271146e 0x6c442e46a18636 0x33d458141b1909a 0x1cce1a08d8e8e4f) (w 0x19e4158873d9326 0x1c9e3518c990e4e 0xfbc2fc8dbd1605 0x248c36986790312)) (q (w 0x1a8c6ce82b1056e 0x26c72c81508e7f 0x341443e409b81ea 0x21ec59080390b96) (w 0xe64a48881106a 0x19fc15089390df1 0x4647e8871e8e9f 0x2dc23abc0cf168e))))) (q (q (q (q (w 0x2e341a6871f01ce 0x1e066c087828ed3 0x1c7c1058b4d1cc1 0x1da45c6834d0696) (w 0xf4c2a18f2d078e 0x116423a85070a16 0x1e7e4e4883e8f1b 0xec424747a58e6a)) (q (w 0x1e3401c8ad301b2 0x5f40c487a50842 0x142c28282b7068e 0x11d400e83690a0e) (w 0x25241a1871708b2 0x150c1a540398a7a 0xd1c01c87a5060e 0x1c5c22c847506d2))) (q (q (w 0xe629e89490686 0x33c6b982f5091d 0xf1c00e8459106a 0xbd6285850707a6) (w 0x21123c0cbe50f01 0xbd43b487810eae 0xf4c2a18f2d0f7e 0x11d400e85070a16)) (q (w 0x17042d042f588b2 0x1cd43d28845031e 0x11d41b482db05ea 0x1c5c01c894908b2) (w 0x392a01cc3430a7a 0x1cec14d42f593ae 0x274a2d0c01d1e5a 0xd1c1b585a115f6)))) (q (q (q (w 0x11d41b480031092 0xd0c29e871708b2 0xd1e0d88039021e 0x1d5e6d788eb1fbd) (w 0x254443787698b42 0x116423a801d05d2 0xd1c0018781821e 0x217a01cc1b10072)) (q (w 0x21bc4a486130ed2 0x742828003011e 0x23e01c845908ea 0x4643948035091d) (w 0x11640ad80cf1ae6 0xd1c2d08834868f 0x74283850b078e 0x20fa309c45908ea))) (q (q (w 0xf4c39a884509d2 0x35e23b4c36906ee 0x1da4309829f13ea 0x6c422c84750a0a) (w 0x412a01cc08f0072 0x43c22c84750b42 0x13a443d40398072 0xdac01c408f9102)) (q (w 0x20d201cc45908ea 0xf4c39a88450eae 0x7400187810c26 0xe40d8845908ea) (w 0xb7416d89488c27 0xd1c1e983c68eaf 0x116423a801d0e6a 0xddc27488be8e6b))))))) (q (q (q (q (q (q (w 0x11d41b487810b42 0x232c423887108b2 0x1cd400186131106 0x13a60d8850b0a0e) (w 0x13a43ab803910b9 0x123c6d7884a8073 0x11d400e8ed107fe 0x21f2274c4590072)) (q (w 0x12ec0b1870115fa 0x21e441a808f136a 0x63c22c847506d2 0x1af418382b70312) (w 0x3fec24741639292 0x2dac42a45a188b2 0x20c406782c3007a 0x63c0b18daf091e))) (q (q (w 0x3f0435e8307056e 0x11d400e80390a0a 0x12fc1e2894908b2 0x274a0b1c85b09d2) (w 0xc42f808f0aee 0x23e22c847506d2 0xb0a1e2c3ff1ce5 0x184e76d84e9807a)) (q (w 0x23c6d7848f171a 0x43c22c8475003a 0x40ea0b1c163011f 0xf45b5476988b2) (w 0xadc0c782c3117e 0xffc7689039060e 0x211c0678d8301c6 0x21c44658883011e)))) (q (q (q (w 0xe4001876902c6 0x23e22c8475003a 0x116423a801d0789 0x17741d8864082c7) (w 0x30d43fc823516d6 0xd14161803d0e3e 0x2e3430985a10232 0x40e47728daf091e)) (q (w 0x58c76884bf1f82 0x11d400e80391096 0xdac0d88be508b2 0x37e20b1c45908ea) (w 0xe5446183c58b7a 0xda435a88bd031e 0xba44228d8308ea 0x2204047800310de))) (q (q (w 0xafa047c45902c6 0x38e43cf41638912 0x123c08983bc8b43 0xe476883ff07f6) (w 0x18ec45d461388b2 0x35e479987010bfe 0x1a3418382b70312 0x22fc45786c10d2a)) (q (w 0xddc1e983db1fbe 0x252471c85a10c26 0x116423a80390a0a 0xe60478757053e) (w 0xc2d0cafb10e1 0x2bec45f4613811e 0x23c3098e390d6a 0x40400740398072))))) (q (q (q (q (w 0x1da618382b08c27 0x12fc14f87570d7a 0xd3201cc08f0072 0xe442d408f84aa) (w 0x142c28387348073 0x1cd60ab8818897f 0x215a3c0c5ef079d 0x21540c78395078a)) (q (w 0xda442584591b06 0x1ad4418845908ea 0x27d40ea478d9292 0x756351868d1c6e) (w 0x1d5c14f8949108e 0x217437e8d788f3f 0x1e7c25f89f510a6 0x14143c6829f0eae))) (q (q (w 0x1c9a0d8c0390362 0x252c24744bf8df6 0x116423a801d1b5e 0x2cda3c6c5071096) (w 0xacc4c986790682 0x1e960c78d9d0f3f 0x1bd43d3c24b02a1 0x2c0c10286890672)) (q (w 0x1f9e1a08d928f9b 0x264c3e685f10da1 0x1bf4351816b0fce 0x2a9c36485948fdf) (w 0xba40c78d9d0f4a 0x1a2454b88b88f4b 0xd043f38a4901b2 0x1bf439f899302d6)))) (q (q (q (w 0xba435187a5115e 0x49c2108a208f4b 0xe540b580d90ace 0x16f436488c5152e) (w 0x2a9c2c9907d0b2a 0x22dc45f818f1b3a 0x11640fe82e90f4a 0x1ad423a83690a0a)) (q (w 0x6c401c84590f1a 0x6dc19d8e568d6b 0xc15889930b42 0x6c435a8757053e) (w 0xd0409b40398072 0x272442a41378d12 0x18ec12a86148363 0x1f9c3e645a18c86))) (q (q (w 0x1e360b588528d6b 0x31da3d2c1671031 0x38c06881191fa2 0x1fe644088450f9b) (w 0x1f3643987cd106d 0x20c41a3c0d1068d 0x135c3fc89070f9a 0x137c2a084e1096e)) (q (w 0x1f3601c850b197a 0x21623fcc9071099 0xba43d2843d097e 0x12fe3fc86a31092) (w 0x3bc07a8011001d 0x212c4248edd0536 0x1f34087885b097e 0x1414001848308e2)))))) (q (q (q (q (q (w 0x1d04270853d09ae 0x12fe2858039197a 0x1cf637d873d1209 0x252442d829f03a9) (w 0x1d5c01c84e10a0a 0x75625f82b92096 0x20c225fc4591b05 0x1c7a3e6c84b1b06)) (q (w 0x1f8406880cf201e 0x20c425f83ff0a2e 0x212c01c84b708b2 0x1fe442d44bf83aa) (w 0x1ce47f2829a8ff3 0x145c1ea83d90fbe 0x43c01c84b71da2 0xa6e25f81d51096))) (q (q (w 0x26aa39ccedd10cd 0x2124174812700a6 0x1e340018e4301b2 0x12fc0ea829b07fe) (w 0x108438085668537 0xf160c783c4897f 0x390a3fec1d510a5 0x3b4448883ff01b2)) (q (w 0x13943ab829f096e 0xcdc68948cf8072 0x24c63b3907491d7 0x75614d81d5119d) (w 0x216c37e8ac11249 0x135c3fe81d50eae 0x2b201cc29b0072 0x3ec4a341d58126)))) (q (q (q (w 0x224416f800e8537 0x1afc42642df90de 0x21bc805885e8ffb 0x21cc1888880919f) (w 0x24ce0c78f288623 0x217249cce4d1189 0xb9443940398072 0x2b7448a493f8eae)) (q (w 0xec7e18d20922b 0x11d42458549003a 0x251e22c88d30176 0x251c27084d70ff1) (w 0x152c1fc8cbc8ff3 0x122c418815b068e 0xe422c89470ff2 0x1fe67df8830868f))) (q (q (w 0x41821a3c039068e 0x55472d4947821e 0x14f424184710a92 0x252617588d301b2) (w 0x252427086bf10b5 0x252601c834703fa 0x264c681861f0cbd 0x1b3c36883e3062e)) (q (w 0x21324a5c6a30bd2 0x177c24549499292 0x26402845df88b2 0x3bac39e49a98372) (w 0x3b724a5c6fb1296 0x252c42c843d0f4a 0x11c442d86a31092 0x36429e80030906))))) (q (q (q (q (w 0x177c27084d711a6 0xd1e01c83471292 0x22ba2efc9bb066d 0xa7c48a49499c72) (w 0x36456e883701b2 0x252e4c986d2922b 0x364425829f1221 0x212a4d5c03911a6)) (q (w 0x1fe44d589b18eae 0x14ac25f47f98072 0x49c0298859077e 0x16cc00744bf81b2) (w 0x1cc03d8079104e 0x12fc5398a751357 0x43c2398f2b0036 0x49c02984d70076))) (q (q (w 0x12fe3c681fd01b2 0x12fc4e9c2e91091 0x1164245800310a6 0x164a25fc94711a6) (w 0x178c3f749478b7a 0x264c49189c910d2 0x1bf4295816b0fce 0x251c46147e790de)) (q (w 0x1bdc0c78395154e 0xc7c35a47ef86d2 0x1bf4295816b0e7e 0x1bf4295872705d2) (w 0x1f9c17487ef0e4f 0x234c06c84750916 0x12fc001845910a6 0x1cfe01c83470ff2)))) (q (q (q (w 0x14ac0b5873d0d69 0x1f9e43786fd1216 0x26a2393c2e90e4d 0x1c9c42d486f80e6) (w 0x214c46980d90fce 0xd1c3fc84bf0006 0xe639f84d70072 0x21721a3c1751031)) (q (w 0x181432040398072 0x1c9e14f8e28897f 0x1cfe71486830fed 0x3c046b983f9078d) (w 0x444068854b1736 0x14341bd47e78a1a 0x5544e3884286f7 0x1c41ae8709102e))) (q (q (w 0xd7c04c81b900a2 0x24b4102800f11fa 0xa841518189031a 0x211418d82b1056e) (w 0x1f9c41b891f06f6 0x234c06c81fd0006 0xe44ce838d0a1a 0x11cc551409988b2)) (q (w 0x17345368a0f060e 0x38e4108883f1086 0xdee41e88351b2e 0x215c19581bf1c81) (w 0x166c80c884b053e 0xdec06880cf08b2 0xe404c81fd0d2e 0x1fde6b9859a86f7))))))))) (q (q (q (q (q (q (q (q (w 0x1ca21bdc37b1099 0x360c06780d109d2 0x116441884e981c6 0xdee01c837b0b36) (w 0xc22c84e9123d 0xdec49f80390b36 0x291442d437b83fa 0x13a642684c110a6)) (q (w 0x2114350c70b0d41 0x316c45a47f9907a 0x40416f493f90f2 0x2914440829f20a6) (w 0xadc4948189031a 0x40458482de928f 0x22040db829f15ee 0xb7e4a3831b13da))) (q (q (w 0xdee04c837b09d1 0x6dc19d8d690599 0x13a65858e371326 0x7f41bd82e51099) (w 0x251e468803886f7 0x24fc17284c105bd 0x365c3fc42df8006 0x2644a382df1f7e)) (q (w 0x2660fe82e506f6 0xb7e18d8a7f1239 0x255a1bdc3050409 0x21323fcc993194e) (w 0x3dc82940998132 0xa7c15b89290312 0x21542e6901c927f 0x24fc18386bb10a6)))) (q (q (q (w 0x1a5c28681691c72 0x1ce647c8738927f 0x37840f288f912d1 0x25a615b818d0312) (w 0x3bec6f487c9156d 0x84442c85cd0baa 0x27b435d822d10a6 0x5a422c8969060e)) (q (w 0x144434b8fdf0f7e 0x143449f884b0a26 0x1a8442d493f8072 0x11c415b818d0e72) (w 0x14340b480030906 0x24fc62c893f0072 0xc04c88fb03fa 0x24fe0398d908e73))) (q (q (w 0x23f239cc7391099 0x25a6737836704fa 0x396a4d4c1690131 0x11c429e88d301b2) (w 0x7941ae49c78906 0x1ce44a34a21856e 0x49c47e8a20928f 0x234c15b818901b2)) (q (w 0x20b43f78a749443 0x3a042458053118e 0x234c06c81270422 0x288418d88b508b2) (w 0x1ce44d489c7128e 0x7f404c800311f6 0x6e403981ea8133 0x26604c884c8423))))) (q (q (q (q (w 0x184423a826118dd 0x1dec406859b06f2 0x1dc43bc87990e3a 0x8d414b803d0366) (w 0x3be415f82c30b3a 0x14442868459091e 0xc01c8b8d0a26 0xdcc00983ba8e73)) (q (w 0x20b61b98f348fdf 0xde4308842f1fc9 0x1de43cc871d101a 0x167411a81b30ee2) (w 0x1b8c4c3869d0802 0xec00186e101ca 0xe446984590916 0x27d46b487f886f3))) (q (q (w 0x1ca23fccb0b1c6e 0x20c44a3c0cf01a2 0x1164247859b072e 0x6c68b49a98072) (w 0x21042b785830afe 0x1fe442249c7907e 0x1c9c42b47f9853e 0x83c104834e9443)) (q (w 0x31d41df8185022e 0x11d41e3876307aa 0x1fac42a89470e32 0x116406780d1072e) (w 0x38e428985110006 0x7f401c87570ff2 0x123c4d4884b0132 0x1db44e347eb88b2)))) (q (q (q (w 0x1fde06887f69353 0x20fc2cd83711351 0xe43fb80390006 0x1fac06c87271c72) (w 0x1fde0fe884b0eae 0x19c41a582f10f29 0x23fc2b787710db6 0x44442a88571f46)) (q (w 0x374244800308b2 0x38e439387f70ff2 0x1fac06c884b0eae 0xe01c81fd0132) (w 0x122415c84590f99 0xe04c80030e72 0x1c9a3abc6090dbd 0x2a5c425885701ee))) (q (q (w 0x4069479585d2 0x11643ca80bb01d2 0x166c3a6874103fa 0x166e01c8003021e) (w 0x14c09380f71095 0x1f6c1ea82e9077e 0x144428684730f1a 0xc0fe80390a26)) (q (w 0x3a4c250474d8b36 0x123c33883b10db6 0x1cdc06980bb017a 0x1efc3c98fff0f92) (w 0x144c288836b06e2 0xc08781fd05d2 0x11d400e83690b36 0xe22c80390e9a)))))) (q (q (q (q (q (w 0x36ba01ccca71cad 0xc39c84890fde 0xf541df40038132 0x2f64a488788133) (w 0x3644d88a211095 0x116424588d3072a 0xc1bc800303fa 0x1b7c31a83488007)) (q (w 0x3cbc1a441fd8d76 0x11042b343798dbe 0x1c1c44843b18e0e 0x182431e44a18e1a) (w 0x1ce62df873e8b37 0x34b42e085e3202d 0x1d3629483ce8e7f 0xd8a3c6c3d5076d))) (q (q (w 0x294c2d8479599ae 0x4c00e8b248f93 0x234c3f3848a8f9b 0x264c10f445988b2) (w 0x3cdc0f947e78562 0x1fbe0c589f88fd7 0x27923fbc61b0b61 0x14a41d847f982ba)) (q (w 0x25261f2856691a7 0x1bf429588010d9e 0x188432f49a98d46 0x271e1eb83b69363) (w 0x8124f2c7071a59 0xfa41c349f993f2 0x38f455289f89443 0x7c40fa82391326)))) (q (q (q (w 0x1e7e3cf82b693f3 0x3ada524c9eb141d 0x39e42c84a7580f2 0xf946f74a838b26) (w 0x16c21f2c8010d9e 0x27e2551c6df0bfe 0x2f042cd49f9831e 0x2bde33c82b295a7)) (q (w 0x249a590c22d0409 0x249e15882b70542 0x18f2593c5d31e89 0x1be25a6c64307fa) (w 0x55c6ea4b5b8c52 0x2dae6638b0296d3 0x16cc2e08a7513f1 0x2e460c78f7494eb))) (q (q (w 0x238420a8d030fd5 0x6fc7148739054a 0x166e12a859a8e73 0x11523f5cb390b61) (w 0xe544ba48e18bfe 0x54412586f89673 0x3c2c37382cc973b 0x293c00746e7837e)) (q (w 0x2f4611c81cc978f 0x302e27284dd126d 0xb5a4bfc15712fd 0x111c2b54c1f8676) (w 0x30d607882d29853 0x3b3261ec7731e59 0xe344704c4d873a 0x62c13f81ea91c3))))) (q (q (q (q (w 0x1cb201cc07b0072 0x10841db47658eca 0xc5447e8ee698df 0x31de0b48969063a) (w 0xef2647c5f11245 0x10bc3ed4c9f8872 0x331e21c8aae9967 0x1bcc675cdbb064d)) (q (w 0x1bc420c8b3699eb 0x2e4c4a74d058d46 0x2d0c13b82830d4e 0x344e1998b9386c6) (w 0xd044c98c8f1605 0x8840594c8f966e 0x1b445f1835e9a2f 0x31de1758c7697c7))) (q (q (w 0x3d526a4c92d03e5 0x18942d84d6f8c4a 0x364e38488589b23 0x35ba3e4c7c90b69) (w 0x35be577831d064e 0x3c4a6d7c5e9079d 0x335a6d8cd0507de 0x277c6c84dbd9976)) (q (w 0x3a6c8c689040a 0x17ac1024de3838e 0x19ec3538c970dae 0x9ec51c4def8da6) (w 0x196e11c865a9473 0x196a32cc6210cb1 0x674470465b848a 0x243619c890c91c3)))) (q (q (q (w 0x19ec3538c970409 0x35962dd8d649bf3 0x30ca097c0f7025d 0xf5c5be4e139dd6) (w 0x390e02a81189c7b 0x423a60fc1c3183d 0x189452c4e4b86d2 0x3dc3d38a109cb3)) (q (w 0x1a4460f47a7867e 0x32c268846e983f 0xa944d383050197 0xc1602c81da854b) (w 0x2eea268c3a50b69 0x129c51149a78052 0x2eee14f8f309447 0x1c9a14dc2e30535))) (q (q (w 0x1bf4646472785b6 0x396e3808e9e991b 0x1022359c2e50d65 0x1a4464b440985ca) (w 0x398629b8cb6992f 0x183a670c68f19c1 0xb9414e460f85c6 0x1a8617286a0853b)) (q (w 0x428253ac2e914e9 0x19e43a74e6b8e0a 0x26e006809a8e9f 0x29e2170c2e11ab1) (w 0x1b6448a4a7985b2 0x25a60b48968922b 0x3ad201cc2e30071 0x16fc39c4d59835a))))))) (q (q (q (q (q (q (w 0x39be2548f868e73 0x26a274c2db09d1 0x5a4170409b879a 0x25a6175896885c3) (w 0x32fa738c2651459 0x14ac6474e738672 0x2bb60aa8aec9cf3 0x16ba740c19d14ad)) (q (w 0x18c4c64e89881a 0x38f671e86409d3f 0xf925f9cbf30309 0xb5a1f2c6a509de) (w 0x3f2a752c6730cfe 0x3c2c7268739082a 0x3ac6295873c9c9b 0x18525d1cba31245))) (q (q (w 0x56c4184eb5939e 0x3b2621b88589d7f 0x2d02766c1a71181 0xd045ad4edd862e) (w 0x3cb42a44b5b8a72 0x1d40944edf8e3e 0x55c6cc88189dcf 0x8ec37a4f0b82aa)) (q (w 0x98412a87849e27 0x249e4c989269e33 0x1b8a794c50d08b1 0x2674798c98711c2) (w 0xf841c34f338a1a 0x3d1633987f69e6b 0xb427a8c6fb10b9 0x36427aac6750d06)))) (q (q (q (w 0x13527abcd031372 0x17fc37144d58272 0x14344ce838d08aa 0x1ce617187389ecb) (w 0x3ccc4ce8efd0919 0x388442e4efd8a1a 0x3dc1718f549edf 0x93c4e586629eab)) (q (w 0x32341e749cb869e 0x812646c4ef09ee 0x3c7256bc99315ae 0x80c30d8dff1e6e) (w 0x3c7633d86d29bff 0x6d27c3cdf7079d 0x13e41e74f898066 0x35bc4804fa389e2))) (q (q (w 0x3efe30d86609f4f 0x253e1b18277129d 0xd327e1c1c30409 0x1bec45b4fdf84a2) (w 0x402c42e4fe58e0e 0xc4274fef90a6 0x401e04a81509fff 0x103c05a50118a52)) (q (w 0x165280bc09502a2 0x190a80ec5ef06fe 0x81280fc2130412 0x644504423b8476) (w 0x235c7b250258ae6 0x13d44274f658a1a 0x117c76987c2a04f 0x307a4a6c48d129a))))) (q (q (q (q (w 0xd1470c4ed3820e 0x235c2464e19860e 0x17fc7a48f5ea053 0x38c6ee80e31df2) (w 0x40c61998d04a05f 0xf84206844908a1 0x19ec34a8aa2a06b 0x3c2c1a54aa38ce6)) (q (w 0x40ee20683ce9e17 0x3662820c6950dc1 0xdfc1e74d9982de 0x411669f8858a087) (w 0xd2a823c1bf1ec9 0x16fc823504b82b6 0x413e1c2800ea09b 0xdf282bc1550231))) (q (q (w 0x384721505d8f56 0x212c82388529c87 0x270618389c0a08f 0x410a7f7cfef1095) (w 0x17fc50850618c46 0xa401280aea0c7 0x2df283ac38920df 0x117c24650778426)) (q (w 0x35283ec51120f3 0x3f1a06ac7190e6e 0x10bc32186410bae 0x3d4a2ebc7c320e6) (w 0xf441e7473788c2 0x172c21090aa9ea7 0x2a27e3c6cf0ad6 0x106c2b1507385c6)))) (q (q (q (w 0xa422483cf1436 0x11ec23384810702 0x9a440d441b8956 0x1074028426984ca) (w 0x2ba028c3a50b72 0x38641a4481b8122 0x2f2e0738bca9437 0x2fea49fc2eb127d)) (q (w 0x13d42b5853b11d2 0x5ac840c7070956 0x2ec63c28bb0a107 0x2402525c5cb1495) (w 0x187457783cf09e2 0x3bac37a49018c3e 0x240667983331202 0xd7a52bc1a714ad))) (q (q (w 0x419a842c28b05ca 0x3b0c78e8ad70ce6 0x21b2833c31b123a 0x15dc59882e51e7e) (w 0x422e34488c10636 0x38c35a81691061 0x21b40d38f1501b2 0x22ec6dd82051d06)) (q (w 0x17fc31488c12116 0x341443f86f50d12 0x13e41e78e130a72 0xccc480890709e2) (w 0xb940c482ae9b77 0x42145f188fd0cfe 0x2f8e18d828b05ca 0x36e2709cdbb10b9)))))) (q (q (q (q (q (w 0xce665f83cf0672 0x24ee18e83271275 0x2a52741c4670d0d 0x1a948214f158cf6) (w 0x327a39fcd2d0e7e 0xfac2404c9f80ce 0x200635188f11002 0xec4478c4190cbd)) (q (w 0x335c4d850858882 0x367a845c31515de 0x14e4399508d8a3a 0xf3c0b888d2a123) (w 0x11fa84ac91d0d4a 0x247433e8bdd1a9a 0xc6c58a89a09a9b 0x425284bc91d0cfa))) (q (q (w 0x13d418d8d7f0bd2 0x34ac01582b2a12b 0x12ac14f82dd1eba 0x217427a8eb09ebb) (w 0x27c29481529d63 0x15b469c8d26a133 0x186c34885b90cf6 0xe541c6888d0386)) (q (w 0x13d423f8369139a 0xe3404f841ea137 0x4276246848f0a0a 0x427406c8ca72131) (w 0x17a41e784410c42 0x115c2338f211a4e 0x426610184f50cfa 0x1a142f48b3d0565)))) (q (q (q (w 0x13d457488ef1a56 0x31860c18c60967b 0x36e284ec45f1199 0x382410250a18666) (w 0x19ec35387ef1a06 0x368a704c5c10bc6 0x3aec42043318662 0x23a46d788eea147)) (q (w 0xb026d7c4f50956 0x3aec44650a59e0a 0x42a63b98804a14f 0x34ac3428b090711) (w 0x13d42558d9505d2 0x1cfe704873e9613 0x2e426dbc5ff1b6d 0x241a5c8c31b05ca))) (q (q (w 0x12ac4004e0989ea 0x119c6ca480189ea 0xe547a750ad89ea 0xf947c350af834e) (w 0x13d425581770ad6 0x12ac0bb853a87cb 0xcc631483309f0f 0x158420888e71b29)) (q (w 0x4ea858c5270956 0x3160a8814f018a 0x189c0e283a50b71 0xb7e17282de838b) (w 0x42b685690b1079d 0xf9627a8f8707c9 0x2b3e567898b03b9 0x1e0671385270f01))))) (q (q (q (q (w 0x2b5a7c3c5eb0cbd 0x13c419c50b19d86 0x1a8c775873d0e66 0x235c466433999e6) (w 0x224c3188e128e67 0x425c6ad8a9a8e7b 0x9ec0104cf385ce 0x33cc4264d5b83fe)) (q (w 0x197c2f5802099e7 0x205c30c828f012a 0x55442b8f59079e 0x151c2a484210872) (w 0x143484b84d709f2 0x27ec6eb428f91d2 0x12c4147883700d6 0x212479f848319e6))) (q (q (w 0xa3e19c873d0a1a 0x15240aa8b751535 0xa3c426909709ae 0x214c19c873d0a1a) (w 0x8d463089d0851f 0x235c37189870cca 0x217428686e10e6e 0x15e2474c6311092)) (q (w 0x4468349d182ce 0x374617848111de 0x20c4035811901c2 0x212c40c89d10962) (w 0x152c2a4843909ae 0x38628680030906 0x56c41885791095 0x212442e80e102aa)))) (q (q (q (w 0x38619c828f11d2 0x1c743bd80631f41 0x3c9c11a86111006 0x39c46b86e3130e) (w 0x31cc79f8cab0e6e 0x21540708852851f 0x15e619c873c81c3 0x217439ecc331095)) (q (w 0x23a67d1885d0a72 0x1a8c6dc90911ce5 0x3b825bac85d1f46 0x410469649019202) (w 0x3e8a630c5790a1a 0x36f432f4cf3a116 0x2a5434a86dd0bfe 0x33ce28685e319e6))) (q (q (w 0x36e605982250041 0x151c2108cf31099 0x15e42868c6109ae 0x1434370457981c2) (w 0x34b434a8ba918c3 0x36e25bacb751753 0x264c04f844504f6 0x5540ae8fa31032)) (q (w 0x27e27c84d71d2a 0x2540ca8d5b0409 0x3e8c40c82b5088a 0x19fc74a815502ba) (w 0x2dd404f8a951976 0x15e45d484d709f2 0x9ec102409f81c2 0x27e04f885281c3)))))))) (q (q (q (q (q (q (w 0x15e60ee8f8903ad 0x293656486011499 0x56442e8d131031 0x55454d82e71062) (w 0xad25bac4d70a92 0x17e41118bcf0cf2 0x141419984f91246 0x213442e8bdf16ea)) (q (w 0x17e4755847e96eb 0x1b4c34a8c609753 0x2f3e04f8be116ea 0x2f7e41881591031) (w 0x8a405980951f45 0x23f437086950da2 0xb9c5ef8b9306a6 0x151c0aa84211536))) (q (q (w 0x14345e784d70a92 0x213404f8be116ea 0x172c21b90aa96eb 0x2f3e7de88589727) (w 0x27c5ba8bdf9092 0x9941a64c61860e 0x2124689c85919e7 0x2542108e509ab7)) (q (w 0x20647d190ab0bf2 0x248c36985cb07de 0x57442c885d0d46 0x356e4248d5b02aa) (w 0x2e4e7f38b930dad 0x31844248d5b10b2 0x21625bac09f16ea 0x2540a74c61813e)))) (q (q (q (w 0x93c6db863c9ab7 0x172c7d18ceb06c6 0x55435186d31246 0x27c6dd888e9b6f) (w 0x1b4c26b89b69b77 0x375e5f08dbb0d46 0x2dd45f08db71b75 0x366c47c4db79bae)) (q (w 0x3bac64786b50cf2 0x5546db89fb1062 0x248c2f885ef1bae 0x21745f08b75013e) (w 0x28ec33388cc991f 0x36ee47e8e7e9b6f 0x2d8e2868b631f09 0x21626ebc1a71fd9))) (q (q (w 0x2f84647809f16c6 0x323e4fd883696c7 0x994709c3070691 0x2d8c63088491ca3) (w 0xa4411f8f129ce7 0x42ac21080209cff 0x14e42e585f11cfe 0x206442e80951246)) (q (w 0x2eac1a184f91f46 0x2124679815502ba 0x39cc5b18b75013e 0x2e4c4244b7598c2) (w 0x2d8c7398c6116ea 0x180478b4b6390a6 0x2e4e384884c96eb 0x3cea5d5c53d16c6))))) (q (q (q (q (w 0x32446264c6185ce 0x69c2d1909f1daa 0x11fa626c56f1f52 0x3e1426b86d5168a) (w 0xb9c33f8685056e 0x216442e8be111b2 0xdd45924b458dfe 0x2d144264c9180c6)) (q (w 0x2d165d5853d16c6 0x39ce2868b771099 0x39fe301839b11fd 0x2dde29e8b7716c5) (w 0x60c6368a9d0b09 0x35d66ba8a9d86ea 0x3e1274acbab10b1 0x3a5400186b1177a))) (q (q (w 0x1c8c3ea4ed596ee 0x13ac129825d0d3e 0x181c2a386410dba 0xc3588ed50852) (w 0x3b5674a8b771092 0x3ee25bbcb4f16ed 0x3b54219854707b2 0x2d1474a883116ee)) (q (w 0x2d8c739884d1092 0x27444254b458a7a 0x217414789d19032 0x1ac45de854902ba) (w 0x18c44248b450006 0xa3e29e8b630df6 0x2d8c1478b4f1ea1 0x1e2c2bf428f8a7a)))) (q (q (q (w 0x2dde1ee83d90f17 0x151c1eb83d30f15 0x2d8c1478f5116ee 0xe3c75e428f8a7a) (w 0xa3c2a38b7789ae 0xff448d899c9d2b 0xa3c42e8e9507f2 0xa3e29e8b630df6)) (q (w 0x1a8c42c82651435 0x3b242a384d70a96 0x14f45b183430e2a 0xa3e4248b45051e) (w 0xc3a48dc50d1ea1 0x313430a834903f6 0x200c3c9879d078e 0x42ac2e889d10f32))) (q (q (w 0x57442c82651c0e 0xc3588bbd0a9a 0x246c283850b0a1a 0x2d1429e8b63051e) (w 0x173c85541fb9092 0x246c0fd8859061f 0x2d8c5a28849051e 0x2b3431e41fb8a7a)) (q (w 0x2d8c48d8ec88f3b 0x7ee14781fb0a7a 0xa3e1e38d7316cd 0x20c24cec461091d) (w 0x7ec42486b11aea 0x12e463c49d18c62 0x1bec4e88549159b 0x211a626c53d16c6)))))) (q (q (q (q (q (w 0x2744626815b169e 0x2d8c37d81fb168a 0x3a6442e49d18a7a 0x14f45b186fb0a96) (w 0x7ec5a28ebf13a2 0x274475f8f0093a3 0xa3a4e8c1fb168a 0x143442e428f953a)) (q (w 0x2d8c37d89d1153b 0x313642c89d18a7a 0x7ec6268ebf1a7d 0x10cc1874c4d968a) (w 0x210c0ad828e861f 0x10ce2e88cc2851f 0x7ec1478bbd136d 0x21245a289d10a16))) (q (q (w 0x1ac40018c4d0a0e 0x7ee5a281fb1d7e 0x27440fd830f10b1 0x7ee42a8b451092) (w 0x27841db806306f9 0x7dc5be428f886e 0xa3c1ca8d870c2a 0x1e4c3cc87ab1006)) (q (w 0x4112147c4371d26 0x14f45b18e731756 0x1c7c3ad815e861f 0x423c5928a7700c6) (w 0x117c2308bbd07b2 0x165c2b985c682bf 0xda42e5817d0b2a 0x1a4557864303ba)))) (q (q (q (w 0x261c83d49d184ce 0x190c59281d300c6 0xe5c5de83dd07b2 0x102c0af848d0916) (w 0xc08784370a8e 0x364c42e8b4f0d62 0x2d8c37f8849061e 0x2d8c37f8a9d0a7a)) (q (w 0xeea0afc84d0a7a 0x23341ca84571aee 0x14f46c98b62968b 0xf645a78bbc9757) (w 0x217420588311f72 0x10dc00186b10a8e 0x14f45b186ff1092 0x2d8c37f8bab153a))) (q (q (w 0x57c647853d02be 0x5f46b2415f861e 0x19ac17a8490861f 0x2d8a17ac8cd072a) (w 0x3c1a19ec53d067a 0xc3588423159a 0xcf42a585491e02 0x34fc19ec33d153a)) (q (w 0xf748558848959b 0x1ac421b854d177a 0x2b3428585070006 0x1c6219ec15f067a) (w 0xef400b846100b2 0xe3c78887d50916 0x3d92566cbbd09d6 0x212c1c280b91bc6))))) (q (q (q (q (w 0x121c799858f1dfa 0x215c81485bb0ae6 0xefc031839510ba 0x151c56683d9076e) (w 0xcf40ad80030d62 0x7ec2f1884902be 0x121e29e8b630df6 0xed442b830f03b9)) (q (w 0x235c245430f872a 0x21746398c95061e 0x121c211842d0f7e 0x7ec2f1884902be) (w 0xc3e29e8b630df6 0xc3c42e869d18f1 0x216429e8b630df6 0x151c26b8a1a861f))) (q (q (w 0x1c543518265086e 0x2d8c424830f0c62 0x57c19e83430a7a 0x1a246ee85b8861f) (w 0x12241ca88570ae6 0x28441db884b071a 0x42ac14785ff07b6 0x15dc42488591c0e)) (q (w 0x141c285850d0a0a 0x1c5435180030d62 0xcf418785431236 0x2d8c0af834303f6) (w 0xb744d2415f8a7a 0x57c3848c7683f7 0x57c29e8122851f 0x21ec82688b8861f)))) (w 0x121e0b38e90867b 0x217248dc2e9124d 0x2ef250dcf510672 0x2b3600186b112ca))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,712789),(3,220453289377796),(12,12282265753),(16,62871669684270893737582734),(27,1026874047126118425),(28,8449433037410657312913),(36,126457663250575),(40,609136323133350497794323972231),(50,216195324652494865),(65,10805051408),(71,62126769430560),(76,51132458631176),(77,999912927468396679),(79,77380587593328234008477783),(80,549707644132965457773498335366),(84,1013428675763691673),(85,10773348921551653765124),(94,1008899231975211062),(96,155037179535383),(98,8191336257911895883918),(101,117661972979867),(106,378315564046663684),(112,1085469776657350801),(118,247720521641435143),(145,1008923427472744601),(151,7969822202790015082632),(155,1148555359436914863),(161,7674638251220450508936),(164,9408708756992618053774),(166,67102983767830900373586054),(175,1139527814988177495),(177,427889798121185330),(208,1026944422380896409),(216,125350500278354),(226,9076838540037728886919),(234,6494042131851214160008),(239,77077544414117043620905126),(241,833265998501306502),(243,128105722560681),(252,1157494381789184064),(253,135252212392086),(254,4686036011753440550972),(264,55617081744409742328144007),(271,1135012672032932018),(281,30239925592079),(285,105015844151468),(291,57430765657755208846180360),(293,131957436235919),(301,499956188252135446),(303,292766964148076561),(308,756683909819277361),(327,76473450380641657074491479),(333,855784545856987271),(334,1153061705292783776),(338,5071174397523272421231499501068471),(358,855785096552431766),(362,1107989974287310998),(367,1153060607593291945),(368,999905232430629017),(378,10847149437785720930344),(382,119859586490514),(384,1108009767241474203),(385,192970331111500),(386,26391030841351),(391,9335011874130803564631),(392,631405037338622252277144485942),(401,106115691372716),(403,140200686117036),(408,9445881507353221144751),(411,140200551833772),(412,1153061709319905493),(414,4888625266219768516711590501474358),(419,123705863905296),(444,906210496653181138926179983420),(445,75564874335436931207626906),(472,76473450434700800018735264),(473,87046201079882417162092560),(482,127008962543785),(483,224306412503116),(495,43985163067417),(498,633901773527669425848630911129),(505,138554573168781),(513,38387453479846891496267846),(515,9445881521098123042988),(516,1148557009375207593),(517,69826572378191),(525,68010194880070015108915333),(537,508962287793840169),(542,9335178463332792803345),(548,123709689569425),(553,131956429430928),(554,1071984270166769830),(556,4685909895568966721561),(561,14757823148216879308818),(579,7674633757516964700296),(589,999917878962077846),(592,1157557610485874752),(605,828731058497036380),(607,508963388110798895),(608,12953329760),(616,74357498236005668105797767),(618,9224371956933029675195),(628,16980041897),(638,138553499295956),(640,5192920848324896149784143857320140),(641,33853944789819433645621292),(652,12913288357382778961998),(669,9445746396616225054880),(696,1085491218207924384),(700,88859811120687052333850660),(704,1148550409084018841),(717,572019282331312175),(720,906210194089666827543739220033),(729,125905424031891),(731,125358822826131),(747,119688342123799251673104425),(751,633902378027517761154866208951),(752,13429788191944442880044),(766,633901471333153050184327233708),(775,1148518521837527193),(777,100615448477828),(799,9445881516150320717996),(812,77380144848956864553672879),(813,9445818463007429484711),(848,1139534413736255648),(854,9076816018191838306482),(857,140204712665257),(858,77380661375799826956157078),(863,1148557006153785497),(883,636378257737113081443870122134),(890,1153061708313116862),(891,1135032458745126981),(908,213856219611140),(909,9408965512754617868478),(910,216055242866692),(911,218254266122244),(912,9445602263833211363488),(913,213858904293420),(914,222652312633348),(915,127005875314838),(916,224851335888900),(917,115459056910483),(919,3252489),(920,106115489890457),(921,69825901346903),(922,79169199546393),(923,51682885427219),(924,72846303991414398502772886),(925,3252501),(926,1153061709319749686),(927,633901773933556344464890044585),(928,3350805),(929,1004420927289540672),(931,3252503),(933,1153060608666992819),(934,123710025187532),(935,9408924967160610447532),(936,3219739),(938,3350811),(939,69827176570927),(942,1085497268072390852),(943,3318049),(944,3350817),(946,2400521),(947,3252517),(948,12349489213),(950,3350821),(951,3186983),(953,3252519),(954,1134995625105686592),(956,3350823),(957,216057927548972),(958,1787960941527588882),(959,217707194990636),(960,77078356084381931613667541),(961,222105241501740),(962,224854020571180),(965,572016533082718276),(966,51132458647620),(968,3350833),(969,213861052039244),(970,77380144655278989490208928),(971,563017030409134125),(972,216060075294796),(973,220458121805900),(974,631424986976067842365536960560),(975,9445881522747390492836),(977,2751774725),(978,10805780496),(979,631424986754742959874925396121),(980,1040432681274671254),(982,3252549),(983,2662693),(985,572024229395554336),(987,3252551),(988,3285319),(989,3318087),(991,222657145061452),(992,218259904036963),(993,217709342736460),(994,224307217989731),(995,216060880781411),(996,628947897750361596845895303334),(998,7584096261),(999,1035923583082487951),(1000,26391030718471),(1001,3187055),(1003,3219805),(1005,4575224926977527496780),(1006,68726255132717),(1010,3318111),(1011,864796144165077166),(1013,609136625549358410579149946928),(1014,3285359),(1015,9335097462319832473769),(1016,1026921882056982665),(1017,8560329705973257527462),(1019,74357830281905344559308966),(1020,53332488495121),(1021,56631627014151),(1022,1148557004543041600),(1024,633902378470248623925267964057),(1027,77380587588826834210062549),(1028,140204578439352),(1031,12349374611),(1032,125906430795923),(1033,9408668240540568223894),(1034,563012082606809105),(1037,7674566190327542120583),(1046,3320796782121629925382),(1079,7305698876042773708935),(1126,56631157776466),(1127,9408852879875328360488),(1128,8523849822),(1129,9335137992517053178016),(1130,563009333223923780),(1131,8523595859),(1132,106115490005145),(1133,9408812373322977894598),(1134,463909248217432086),(1135,56631157776406),(1136,1044962114592628775),(1137,69827176570983),(1138,8855504624503970300073),(1139,1153061708313116883),(1140,9445872497955345252406),(1141,631423775762676315618001911977),(1142,51682885427225),(1143,9445872506202152960213),(1144,77380144848951916751347888),(1145,9408852906269715611798),(1146,140202162692249),(1147,69827377725500),(1148,10268893316),(1149,101715093749800),(1150,12953575596),(1151,60480052568134),(1152,633902378470253124225553924150),(1153,4649007398023202455628),(1154,1148557009375428796),(1155,140204712886465),(1156,1153061709319733421),(1157,1148557008301686957),(1158,17114325164),(1159,55531042136100),(1160,1148519072331612310),(1161,833250047998476328),(1162,77075810226494035534020631),(1163,69827377872990),(1164,1108009217821393049),(1165,139099899240601),(1166,1153060609606779073),(1167,101709120864280),(1168,8523849838),(1169,1153061709319864508),(1170,1148557008301686972),(1171,139100570370217),(1172,16577429688),(1173,3172948079714691497988),(1174,106115355779241),(1175,106115288473640),(1176,1319623416538112078),(1177,125906699346089),(1178,9445872508951536042172),(1179,3320765255823988736044),(1180,76775239046128054444212326),(1181,9408979023553701093565),(1182,12617973907),(1183,869287647553724551),(1184,9445881489759491457177),(1185,120960709206169),(1186,250093509938992619872183500836),(1187,224855832338438),(1188,77379997225459182223335584),(1189,1153060609606779054),(1190,34155881069802362478182404),(1191,633901772789642017670159401105),(1192,101715093667880),(1193,101716168220726),(1194,105015844151461),(1195,7010591510958125162646),(1196,9297843613625530097688),(1197,14429986999),(1198,72846340790327503502999688),(1199,56631627382820),(1200,68725181653069),(1201,1013428677844189334),(1202,8523595867),(1203,1139534415481462938),(1204,1153027620096778393),(1205,77380587521269540660576461),(1206,139105066926284),(1207,1148557008301629628),(1208,9445881507353825247385),(1209,69826572509278),(1210,572019281996062790),(1211,7932928714643804045462),(1212,100615582834820),(1213,88515048603696),(1214,97317584117820),(1215,508942496047505425),(1216,201766424133708),(1217,33854018585810625662386222),(1218,8523595827),(1219,69825297047590),(1220,9445881522749001547998),(1221,83572547723273),(1222,3320765255821304053764),(1223,2140029502323630850052),(1224,76171182117838041390874820),(1225,16980091054),(1226,9482765981703577469092),(1227,117112082825309),(1228,5172623582532897940802930366758982),(1229,4612194984565687156772),(1230,47833453608979),(1231,9335097462319832735908),(1232,9445872497403911512132),(1233,4612194980717128228932),(1234,135252279746710),(1235,13221855373),(1236,77078356133923176916418720),(1237,761192458859872272),(1238,69827377856604),(1239,9335160511064878760114),(1240,77380144848943670346776751),(1241,1026926273861558336),(1242,8855464076159572877366),(1243,62128917282848),(1244,633898146676441616215547707565),(1245,9445818464106941382829),(1246,140204578291884),(1247,563017031214440493),(1248,633898146676441610717317570592),(1249,508942494772543496),(1250,83015275585544),(1251,59928551669828),(1252,55531511914578),(1253,5192893616968946265236065999093792),(1254,38487470710809),(1255,201764276387884),(1256,72543998542330374631268369),(1257,12416393256),(1258,563017029805252677),(1259,56631425687559),(1260,74355948497810652302508182),(1261,62128917061649),(1262,103366442541220),(1263,1040433780048076967),(1264,62128917102600),(1265,508960088904769561),(1266,9335178533710396661980),(1267,62128917102660),(1268,60480052191270),(1269,67627213692996),(1270,12953559214),(1271,68725651431484),(1272,563000536661000252),(1273,55531042111558),(1274,12349489325),(1275,12617809971),(1276,9335097462317013868680),(1277,105559626096665),(1278,436895898602676292),(1279,1148553160883396798),(1280,122606351818844),(1281,247715573369208839),(1282,9408979023553499766974),(1283,45633423851542),(1284,8560320698775009263749),(1285,47833453846550),(1286,138004615659709),(1287,563017031214735452),(1288,1148555359906676919),(1289,9224480046622218576019),(1290,1148553160883421371),(1291,8523260544995784310824),(1292,131945757810729),(1293,139104395894910),(1294,594278926303732231058777817224),(1295,72845455238512379174199438),(1296,121510263562372),(1297,999917329071923353),(1298,292766963879641105),(1299,118761685950660),(1300,10805059644),(1301,9445818464106941358256),(1302,26391030841369),(1303,60480052420678),(1304,495452589698629654),(1305,9445602264933326913681),(1306,77380661164111953577377937),(1307,1153060605177241773),(1308,8892267488468502978696),(1309,572024230469492830),(1310,563003286044188752),(1311,5192891141994123632034088530215056),(1312,74357239914028594649227462),(1313,972895730301067411),(1314,1139534413736378528),(1315,9408965501208202059959),(1316,4612194984565687418948),(1317,1031448570488528965),(1318,4685981960860659916841),(1319,9076694401758298259591),(1320,12617973797),(1321,1144046262788087982),(1322,38387490413869084560539692),(1323,463922444504588329),(1324,8781695141208258961583),(1325,121508518387858),(1326,572019281996062758),(1327,7969822200041236013189),(1328,1148550409084141728),(1329,67627347927110),(1330,9445818439364976771232),(1331,77380144799411771631329440),(1332,9445746394417134698656),(1333,77380144799408473029337248),(1334,563017031214735420),(1335,9076870067985173766183),(1336,9076838540034976899143),(1337,563012082606833700),(1338,1139543212245196953),(1339,62126970707985),(1340,77380661330747888502112416),(1341,140750441873553),(1342,563003284902903825),(1343,16845865144),(1344,1153060607593251000),(1345,8560320698774942154884),(1346,1153054008711504032),(1347,8523251547150365376687),(1348,56631627538470),(1349,463918595072901142),(1350,109408319979558),(1351,9408708773487305965734),(1352,9076811516241478590614),(1353,103366442164357),(1354,9445872513900143747260),(1355,56630687973398),(1356,9076843046387410083975),(1357,1153060605781278880),(1358,139644487065687),(1359,14966317181),(1360,636364051456599911014700556424),(1361,1130531065322324095),(1362,124807187726500),(1363,15235219620),(1364,77380587521266241387331744),(1365,130303671771268),(1366,8892371100950437871782),(1367,43985028849681),(1368,132504104706225),(1369,62129655119889),(1370,8523224525002509566087),(1371,563003834994483255),(1372,60480052453414),(1373,1135012671898640556),(1374,125906430869637),(1375,9076874545743393079471),(1376,9445881522745175900343),(1377,1107986675685253270),(1378,864760401983094808),(1379,1040435979876753558),(1380,572019282331623472),(1381,12348530725),(1382,76469243987009515628904524),(1383,8855121781693144703012),(1384,9076816013242291151026),(1385,572024230469533743),(1386,56631627399206),(1387,1153060607593136300),(1388,1139540462862303355),(1389,4868293345967381810634574317846664),(1390,140200686051478),(1391,103912238178389),(1392,1148550411634352305),(1393,8855391997672062066729),(1394,9445746381770670342316),(1395,1080947483116970008),(1396,1139534415280120018),(1397,1148541614467588280),(1398,9445746396616224137249),(1399,139101174472878),(1400,9076870068535266418886),(1401,1148550411634647238),(1402,972894631594369157),(1403,16577396900),(1404,77380661402831873436532908),(1405,17114259609),(1406,9445881516150925017260),(1407,9445818439364708245664),(1408,1130533264211607716),(1409,9445881518899099713708),(1410,125355601207437),(1411,118211795779737),(1412,76472970819349934694015129),(1413,12282306693),(1414,77380144799411771899838671),(1415,117112149426308),(1416,990910679572594820),(1417,508929300297359377),(1418,120960574963781),(1419,633901773564598933445542281343),(1420,103365099315222),(1421,508960090381361177),(1422,6493974569610130817105),(1423,7047444454062500708488),(1424,12483657775),(1425,3136320334185749331972),(1426,62128917086216),(1427,37783101318059662709833774),(1428,508960090381459488),(1429,846777891794157653),(1430,1080994217999302821),(1431,1080994217999442085),(1432,77380587620358628872519864),(1433,9076766473646993752159),(1434,31131979875570177766735876),(1435,9445881522749001416894),(1436,572019281996062807),(1437,80274080784516),(1438,633901773564562913996251504824),(1439,558479892791279660),(1440,12617998520),(1441,106115355779217),(1442,66498890031567798922829832),(1443,1787959290313760772),(1444,69822679752751),(1445,4685981958111746252841),(1446,62129655373872),(1447,8523620443),(1448,1837530776884428881),(1449,6936223496085327585305),(1450,9261373529272213880982),(1451,288263915149049900),(1452,4612172457768974139436),(1453,1148555360443424943),(1454,3173083187703512612868),(1455,120960709206212),(1456,33853944789827131569438764),(1458,118207634522244),(1459,22542136057878),(1460,35735805804561),(1461,9445881518900375175340),(1462,972895730905170070),(1463,508942496047636512),(1464,30239858483222),(1465,14429642884),(1466,4685981958108659130390),(1467,7858736364898371633231),(1468,30239925477401),(1469,33853944789827131569438781),(1470,37480722248671019093557292),(1471,27808430148951558582222852),(1472,15089819488501457166344),(1473,33853944789827131770781740),(1474,15089819488502061203481),(1475,1080994217999442092),(1476,68725651152941),(1477,1148557009375387838),(1478,5838921747),(1479,3691192339),(1480,1139546510780276905),(1481,141304224686144),(1482,106115490046130),(1483,12953551031),(1484,53332421550148),(1485,572010485097603104),(1486,5172633493308612027649046307143830),(1487,1153061709319692478),(1488,633902378470248625024578281678),(1489,9445881522749269713084),(1490,5570486294),(1491,106115690905654),(1492,42540427909029887930039989955387162796),(1494,106115490046116),(1495,1148540514956067020),(1496,33854018585804027250196524),(1497,463924642386993193),(1498,140204712845505),(1499,463926291654434857),(1500,1026918033095172228),(1501,125906363555973),(1502,4575211414528975290444),(1503,4169419068205819101221),(1504,69827176046639),(1505,8254840870),(1506,15089684372816524361732),(1507,74356280539203979342659716),(1508,454910296977645593),(1509,391843407506776071),(1510,1148550411030372535),(1511,131945757900841),(1512,1035927981732978822),(1513,9408924951217557602464),(1514,869298094457880736),(1515,1107991623957405846),(1516,14429986870),(1517,69827176439887),(1518,1153060607593291940),(1519,131952670154812),(1520,16980090944),(1521,1153060609002578089),(1522,68725651284027),(1523,14905216937577322717223),(1524,968374535333232772),(1525,563012082607079492),(1526,563003285440167968),(1527,572025879736918076),(1528,53330676416537),(1529,1623493642813708484612),(1530,1148518521837396118),(1531,4612194980717128228900),(1532,9408965508355497582782),(1533,1085491219885859022),(1534,1148557009039663292),(1535,801732003204415542),(1536,864794493823778968),(1537,631425591586592153365460287678),(1538,33853465129440271045066768),(1539,101166076141600),(1540,9076766462650871070886),(1541,37782363340203724858834988),(1542,9408974517205159870566),(1543,37480832969667857997201445),(1544,1157564208629153856),(1545,1247550429136035916),(1546,563009883046682656),(1547,59380406648917),(1548,9445602263833278513312),(1549,563009333827764284),(1550,167679415926828),(1551,1040432131183337622),(1552,59380406231045),(1553,7084297404314439647286),(1554,59380540940324),(1555,56629546901545),(1556,77380144799410672119685280),(1557,3959873574),(1558,68726255427661),(1559,46180696375300),(1560,9408979023553701462238),(1561,1153061709319749815),(1562,74355727132375418844422291),(1563,968378385771675814),(1564,68726725025851),(1565,12616884261),(1566,1328615222764298316),(1567,118209782145156),(1568,9445881516150925017278),(1569,84030527453301166380867602),(1570,9408979020803647135934),(1571,139104261480615),(1572,12684107808),(1573,563003286044188704),(1575,53331616120840),(1576,62129655373895),(1577,68726255394893),(1578,56631426277455),(1579,7084351460706658254912),(1580,12953559164),(1581,16980123831),(1582,1153061709319692471),(1583,77379185420048368298098742),(1584,7969952812678646071449),(1585,46181031919620),(1586,108312969494662),(1587,4612140933121606918180),(1588,77380661380308928101482672),(1589,59380540940356),(1590,454889953395154949),(1591,14026326084),(1592,90716957876292),(1593,8523595835),(1594,55531578957860),(1597,53330877554705),(1598,68725651497020),(1599,968380035508920470),(1600,74357461157846294518218887),(1601,9076798002144061317270),(1602,55531042119757),(1603,8523726907),(1604,1135030266232520901),(1605,9298167939327409692882),(1606,9408979023553701355741),(1608,508962289739964421),(1609,68723839295520),(1610,1819489987478298665),(1611,8892375605650314944687),(1612,140204713058477),(1613,9445602263833748308143),(1614,609134207365628273693404889238),(1615,53331011772433),(1616,1148557009375445175),(1617,9076798001594171441302),(1618,50583642480708),(1619,12819292332),(1620,1139540462862303419),(1621,69825297047574),(1622,9408947495606255362220),(1623,55530034888709),(1624,463901000940683272),(1625,37480869804610860333277262),(1626,1026939476592181380),(1627,1148557009375445207),(1628,138553499295951),(1629,9445872508951535780027),(1630,1837521980522930254),(1631,9445872513900143394990),(1632,13221568582),(1634,633902378211985201893505482950),(1635,53330877685777),(1636,1824027674583752780),(1637,1783495277937418316),(1638,122610177990860),(1639,14967038156),(1640,140202162454711),(1641,563012082606932016),(1642,77078245480477032680317118),(1643,132504104681649),(1644,53332622442513),(1645,16845832356),(1646,9076798001593969721415),(1647,9076798001593969074199),(1648,70126220933327874010955926),(1649,828731057691656277),(1650,9445687834975513772048),(1651,562985690770808864),(1652,609136625549358428175966994566),(1653,1148557008569901247),(1654,633902378359595187678180262094),(1655,8191327264457340936230),(1656,8523395679932774531204),(1657,62126769381408),(1658,633902378470293669817414828225),(1659,6493974569610130817159),(1660,15053002578593220976646),(1661,53331616104480),(1662,292764215503224854),(1663,463926291318824992),(1664,68726255534157),(1665,132503634845865),(1666,9445881522749001294014),(1667,130307430326404),(1668,463924644199129120),(1669,463901001544548359),(1670,56631426162767),(1671,14462814868921438027822),(1672,7674638256168252850309),(1673,131945757745184),(1674,1148538315999994054),(1675,62870636653088118829883534),(1676,5172623582532897679568312717508646),(1677,131407076188294),(1678,1013431426489106636),(1679,123709890928846),(1680,1992356458997280194564),(1681,53332622385169),(1682,9445881522748464226476),(1683,9335178533710866424028),(1684,122601385640006),(1685,1139534415280120004),(1686,9445872513900143747292),(1687,563012082606833724),(1688,563012082606972988),(1689,55531042029576),(1690,8892375604549394137252),(1691,74356907728502485467472007),(1692,130298906689604),(1693,74357129233564152391721113),(1694,9408979023553701093560),(1695,62128917299232),(1696,7969822190145161535621),(1697,972878684850626695),(1698,84122774061188),(1699,8855513613009849483408),(1700,70124818818631641123307656),(1701,131406002446470),(1702,633901773269378973421266108584),(1703,56630687957060),(1704,108308808261712),(1705,972878685320454279),(1706,1044961020786180260),(1707,1026921882056982660),(1708,56628540219439),(1709,8191286718314249928849),(1710,120960977641668),(1711,103912372674652),(1712,1085495068914892973),(1713,62128917299292),(1714,1085497268072390820),(1715,100615448576132),(1716,12282159236),(1717,9076770979996407218326),(1718,609136019573626447386241253544),(1719,1148557008704118973),(1720,572019281391935567),(1721,1842020078028251140),(1724,77380661294714143680905388),(1725,7121298999747664085137),(1726,62126970576913),(1727,9445872506202488479932),(1728,563000535318634528),(1729,391858252256043033),(1730,9224480049372071608498),(1731,906210194089666827543739220009),(1732,108314513309830),(1733,8117526774614171517062),(1734,9445746397716005191833),(1735,9445881516150320775343),(1736,77077581330138582339649705),(1738,1013430876733325465),(1739,106113677393944),(1740,9335137992517187502225),(1741,125906699305093),(1742,125906699231385),(1743,9445881521099398504670),(1744,441397847553171511),(1745,9445881514501254799550),(1746,9445881516150522241214),(1747,9194487876),(1748,8523368657784919343254),(1749,972883634733392022),(1750,972883633726759062),(1751,77380587593328783764603033),(1752,633902378470275650470700359870),(1753,8744788136213570273445),(1754,1153061708313141438),(1755,572019281996005463),(1756,62871669742819887916654734),(1757,9445602263833009979441),(1758,77380587593330981445533873),(1759,77379554490087314904318097),(1760,9076770979996205965462),(1761,828755250437603473),(1762,118761551708365),(1763,9408879927867479834831),(1764,35736879628305),(1765,1013428677710028996),(1766,9076798002144061571207),(1767,999917878962151559),(1768,9076838537839242788999),(1769,9335137996365948010660),(1770,17593863946257),(1771,4685981958111276490793),(1772,69827377766487),(1773,9408852905719624155286),(1775,74357129229057803783684231),(1776,7121289990348714901657),(1778,9445872500154369015961),(1779,1130525566757953671),(1780,69827377897575),(1781,9445881507354093682848),(1782,9445872502353862238396),(1783,5192923330552536312854939442839735),(1784,118207836004499),(1785,77380661308244735987212496),(1786,77380144857966262831538351),(1787,9445872495206566863053),(1788,626473529050466816413817823404),(1789,1139548159779504321),(1790,972865490711134217),(1791,4888635188481643205669913334481065),(1792,62129789476881),(1793,1135039063399170237),(1794,9076798003793396162695),(1795,508967236401635369),(1796,1148557008301629633),(1797,128108541542441),(1798,972895727750684808),(1799,609136020754362200886062203014),(1800,62127776063527),(1801,12684107824),(1802,9076798003793396162710),(1803,1108005919353659542),(1804,626473225859204676597299257377),(1805,1148518522240155798),(1806,9335137994716412084412),(1807,7932955736241568268438),(1808,1148557009375502556),(1809,13503584177088541343783),(1810,9335065929974743187652),(1811,1148557009039925461),(1812,8523224525002509721750),(1813,7969880750134456926341),(1814,8302025743848535490655),(1815,12349530276),(1816,30829748465705265861550086),(1817,77078356079876674463203382),(1818,9224227824150620029075),(1819,12617965737),(1820,15369429161),(1821,103366643876004),(1822,2515298598551167508531403343396908),(1823,968379483134885942),(1824,8523251547150365376678),(1825,391835709717291015),(1826,9408911461862038323398),(1827,125905155539078),(1828,9408924972660920205478),(1829,108307734142983),(1830,72846304058985436350439593),(1831,563003285440069692),(1832,103911432658985),(1833,117108324352147),(1834,9445872513898734149806),(1835,855784545857093785),(1836,9408884439714383716527),(1837,9408924968811555397777),(1838,8302034750497363517593),(1839,8449626711987856973988),(1840,140204713058519),(1841,72846562344937562689806512),(1842,631424986976139899957829845014),(1843,1139534415213011097),(1844,14161477796),(1845,1148541612991152281),(1846,1139538264443338925),(1847,123709488038041),(1848,508942494772543513),(1850,59928753053766),(1851,27204004159657838140555282),(1852,9445881522749001474273),(1853,631423777755100336306609701014),(1854,140200686117053),(1855,508963389520404559),(1856,91816133902423),(1857,9224480046622621474994),(1858,1157564200911634496),(1859,6789163015433339715719),(1860,74357719601440902302277839),(1861,4169428084752130580505),(1862,138003474981060),(1863,945858738031607955),(1864,7674633757517434462344),(1865,307043285955912527111399260236),(1867,12839492372788973043793),(1869,7969862727490080022661),(1870,121510263562405),(1871,27203708975700767997501446),(1872,139103322169557),(1873,9445881518899099844731),(1874,1130507972356915350),(1875,463893304023654407),(1876,9408979023553500029150),(1877,1153060606586691772),(1878,47833453633555),(1879,56630687506451),(1880,1139543211977121918),(1881,33539064520742),(1882,38085258954455229361668140),(1883,761192459464155268),(1884,60480052543575),(1885,60480052568151),(1886,8117526710835718258758),(1887,83569393803297),(1888,9408979012556504359090),(1889,1153060609002799277),(1890,139103322218702),(1891,10846928735012546469897),(1893,423386199231766547),(1894,8855473044871222468647),(1895,572025878461669447),(1896,4649011904371877331020),(1897,1040432131183337607),(1899,563017029335531597),(1900,13503584176538181550119),(1901,13195347542020),(1902,16980074680),(1903,240188176125290669791984533508),(1904,77380661434346623453364278),(1905,8301994206005149507720),(1906,563017029805154349),(1907,7969714099905612619909),(1908,10256777044790389964818),(1910,72240106916522971331068040),(1911,972894629849800851),(1912,999917878961823879),(1913,999917878961578119),(1914,69826371084375),(1915,8302034716959037333646),(1916,69826370789398),(1917,38386900045993434027507756),(1919,124809335447748),(1920,53332622811168),(1921,1080990362929848399),(1922,30829305680793252013326340),(1924,255045268767824442580340498436),(1925,626470505961068953743949004825),(1926,17531416839961858464342022),(1927,62129789739056),(1928,53332153065540),(1930,9445872508951536099516),(1931,495452587550908438),(1932,1842034374364053553),(1933,8560118009301034123397),(1934,1153060608063275196),(1935,1107986125392388246),(1936,14161494171),(1937,3542193746401240399948),(1938,572024230469533775),(1939,69824827506767),(1940,572010484829167641),(1941,13195683086340),(1942,1783478785128718412),(1943,13503521126143398363185),(1944,8560329651540451713079),(1946,116562259910788),(1947,117661570228361),(1948,1148550411634647206),(1949,7969952809929598566553),(1950,9076870068535266394247),(1951,463926292795285545),(1952,499956190131183666),(1953,463901001410486280),(1954,75868987556423631027691686),(1955,9445881521099197178046),(1956,1071984270166507591),(1957,391859352639684612),(1958,3210048751038498021398),(1959,391851654179504153),(1961,14631419981),(1962,1022421581300048025),(1963,348491517758056674844917771386238482727081),(1965,572010484828921881),(1966,76472970819349933284720793),(1967,47833453879321),(1968,1107989974287311014),(1969,27204041026120537960660996),(1971,160531650773029),(1972,55531914371117),(1973,968375085693083784),(1974,25993934493259411985842180),(1975,1139543212245614718),(1976,161082346160172),(1977,68726725238869),(1978,135802304004260),(1979,122604069773350),(1980,26391030824985),(1981,572013783363805225),(1982,38085295888475773427105836),(1983,126457663250599),(1984,69827377856572),(1985,255045269358156281734655688708),(1987,77380587593335930254393517),(1988,10847144912193109417993),(1989,17531453733450004876681220),(1990,563003286044237904),(1991,828731057691697237),(1992,10773353456489376055300),(1993,14647174208971610841094),(1994,277317913642401565425711497232),(1995,572024229798355023),(1996,46184119066630),(1997,30226244885681618611650564),(1998,68725584339012),(1999,68726255476821),(2000,454899299512557576),(2001,139103053717710),(2002,454917444138770437),(2003,1148557008704340161),(2004,463926292795170823),(2005,53331481591816),(2006,454917444944371744),(2007,2271751207637107473953484406128649),(2008,572025879736983633),(2009,29017540436006924584230928),(2010,563017030879060045),(2011,572019280452378672),(2012,43985028849689),(2013,143617668984422448746939432964),(2014,62126769537065),(2015,77380144830941916288123055),(2016,68726725271643),(2017,1040433780786299047),(2018,15053106176229332729888),(2019,42540427933785061643122802844414517289),(2020,1107989974220087446),(2021,117661570228375),(2022,68727060570157),(2023,436895898468458528),(2024,391843405828792327),(2025,30829748429675369062522886),(2026,391858252256043027),(2027,6375989316),(2028,13221224527),(2029,1013431976379195575),(2030,69826572509254),(2031,35737282355232),(2032,69826572509243),(2033,8523409194030192042134),(2034,1157564208629399648),(2036,68915560921586091460599958),(2037,67627347927078),(2039,139096677417014),(2040,3505273231157425004594),(2041,240189082819664412155060797484),(2042,14647106637931078631428),(2043,56630687752199),(2044,508950742452011053),(2045,414377900465774601),(2046,53330676359185),(2047,1736791),(2048,62128782958640),(2049,39034273587204),(2050,9445881521099398504638),(2051,8191286718314249896081),(2052,38085775490320789081276492),(2053,140204712927415),(2054,37936372719621),(2055,47834259185671),(2056,8301967182756507205777),(2057,14499388562457818710020),(2058,9408979023552627589310),(2059,62568921720526574835605640),(2060,123616465476733266517180420),(2061,52232909922372),(2062,9335083949870810767524),(2063,62127776047141),(2064,15053115169133661093947),(2065,572025877991931983),(2066,8560329707623531487365),(2067,139103322218580),(2069,9408924975959052632247),(2070,1148550411634614455),(2071,8560329651539981819929),(2072,9445881522749001294017),(2073,8523726947),(2074,8855450585157537947845),(2075,82471828324406),(2076,68725584339004),(2077,119860794851527),(2078,1315111021287088132),(2079,88859811120683203371794438),(2081,1031444175731146949),(2082,131947905663008),(2083,70126220942309779732881462),(2084,7969822190145161445508),(2085,53330676514841),(2087,1031441425877844102),(2088,74357498236005667501957255),(2089,74356059178275094828253334),(2090,3221561349),(2091,88512363937800),(2092,1135008819244875800),(2093,139103321989273),(2094,14315123807345938309124),(2095,67707742059752017695547542),(2096,77077839584557265688633541),(2097,1148555358832615535),(2098,132506252427473),(2099,633901773564576422045146423462),(2100,9335083949869669654692),(2101,7305658333200229924999),(2102,3763586205431351590988),(2103,7674732831760427630725),(2104,1000293939306824141793743487026),(2105,1013428675696468121),(2106,68916446482411162749247630),(2107,37480722248671019093557285),(2108,51683154124822),(2110,69825095983126),(2111,563000536124137532),(2112,9335137992516583030937),(2113,1139543211977121945),(2114,5192923329041194539364670300881056),(2115,68726725247027),(2116,9445881521098123124919),(2118,77380661420846272550281435),(2121,495452588557656105),(2122,9445872508951267549377),(2123,9445872497405589987429),(2124,5132046384832744787209585734025303),(2125,23112682186380850518198153030280727688404793630745),(2126,56631157809239),(2128,1153061708514320577),(2129,8486186881529672294424),(2130,2068941968090061800866585428148228),(2131,8486367025514767114304),(2132,3006759),(2133,508966136890007593),(2134,633902378470181065532005515417),(2135,463918594066292761),(2136,1153060609002799278)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2749055 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3c9c0d990a90c21 0x235c0738235119a 0x73c65589870dc6 0x39e50d863102be) (w 0x117c3b887d71d2d 0x212a3ebc8cd05ea 0x1bec47489090c1e 0x23a6073815f10ba)) (q (w 0x117c3b98f970f85 0xbd646682f50cce 0x122c01d80bb01d1 0x1e6c3a488d7091a) (w 0xc469040e992ca 0x12441de837508c2 0x108c1c78f111e4e 0x73c17a833d01d2))) (q (q (w 0xe543c5833c81d3 0x151c1ee83d9076e 0x23a408780e9085a 0x4114074c0e702be) (w 0xcf607b8dc285eb 0x3523a4c38f1299 0xc75e83970f9a 0x151c26b8737021e)) (q (w 0x3560748859086e 0x2062074c95302bd 0x57419ec84b067a 0x354426815f01d2) (w 0x18ba06ac2f5061e 0x1ec50f8e91012a 0x2172074c65d02ce 0x3547808e21159a)))) (q (q (q (w 0x152426b854b0846 0x213217acd3f10b2 0x1bec330428f851e 0x2174222861d051a) (w 0x17047b78fa31032 0x3545f08d9c861f 0x16f44fc473782be 0x206442b807b05d2)) (q (w 0x3af43e6c3950f17 0x216421b854709ae 0xbd4073873702ba 0x2312073c0d502be) (w 0x1b8417ac8830e72 0x117c25c848d01b2 0x1f5c26b8e21177a 0x152c2a48f010846))) (q (q (w 0x73c00184830d62 0xe474088568e73 0x14f44258819208e 0xa3c0ae830f0b82) (w 0x39c06a815f0e72 0x35649c88828073 0xa3e0e789510679 0x411439b830f82ba)) (q (w 0xe60af80e70072 0x3fd2073c28d01d1 0x8d468740e581ca 0x3a675d8a890f32) (w 0x286a19cc6fb0671 0x3fc239bc0390a1a 0x2ef47d6836d0cda 0x141c28580030d62))))) (q (q (q (q (w 0x1cdc42c84370a9a 0x198a39bc8550072 0xc1c4e54739849e 0x1bec474ca9509ae) (w 0x24262f186a31c42 0xef41db801706f9 0xea447c886e9273 0x4dc5ad8385001e)) (q (w 0x1e7c4938679132a 0x63c2d986a30566 0xea60e788fb1126 0x1e7c4608d511329) (w 0x246c0c782e9026e 0x1f341db486f8d46 0xc3588bbd07b2 0x29d4437843d0a9a))) (q (q (w 0x1cdc29e81230752 0x141c24185050a1a 0x1a8c0af80390a16 0x20ac4d584868f9b) (w 0x108421b84391236 0x121c3e6885c890f 0x57c39b857714ea 0x2402243c0390a1a)) (q (w 0x429a39bc5050df6 0x284472b85ff142e 0x38cc35f8873067e 0x23123e6c1cf0d46) (w 0x395c0ce81bf1512 0x224c44188bf174e 0x1434282815f0f9a 0x1bec39e47cd8072)))) (q (q (q (w 0x3eb461e8ec68e7b 0x2a242b78605077a 0x21be21b83951d76 0x17fc0df8ebb1181) (w 0x22ec19f8a111cae 0x418c425490190fe 0x10dc35185cf0c76 0x141400186b1177a)) (q (w 0x121c01c85070a16 0x1e9a48dc4370a9a 0xcfc0b38e57037e 0x10f448d887b104e) (w 0x14140af873d1202 0x1a8c24387cd0072 0x3a42b78fac8e7b 0x2406241863105ea))) (q (q (w 0x395c0ff867f1ca9 0x135c0df87a91c52 0x10dc437854d118a 0x3dc48088c90e2a) (w 0x1cf444188bf05c6 0x73c29e87cd0686 0x141c285850d02be 0x3cb239ec4870072)) (q (w 0xedc1ec89390f5a 0x1bec4848ee090df 0x284c82749018b82 0x17c414d8f550b2a) (w 0x183c19f868d0316 0xa3a14dc6a310fe 0xa6c35187fd087a 0xe428286bf1202)))))) (q (q (q (q (q (w 0xa3e0af84870e7a 0x20ba14dc86f0a99 0xa6c210843901ce 0x178c72682f5072a) (w 0xb8c2bb80030b82 0x120c286888301ee 0xe341ca80d481cf 0xa6c21b88c881ab)) (q (w 0x3542bb800301ce 0x121c39e828f0a1a 0x267206ac03902be 0xdb4796871f01ca) (w 0xe547fb83b706ea 0x4dc35f888c81cf 0x23ec44580e7124e 0x1a8c2a18505039e))) (q (q (w 0xe406a853d0246 0x542c1428f82be 0x1c7c3368375077e 0x58e5c6839702c6) (w 0xa6e8078033140d 0xef41ba806d01ca 0x58e3978163076e 0x201479685cf0b41)) (q (w 0xce442c80e702c6 0x142c286810f039e 0x5740af80390a86 0x39e42a828f01aa) (w 0x1cb438e84611fa9 0xedc1de801700da 0x1e2c0b1c3951fee 0x39c09183a902ba)))) (q (q (q (w 0x57c0e7853d0906 0x150c2868505021e 0x143442e803901aa 0x3dc37340e78072) (w 0x1cdc18887a71866 0x73c35889130f9a 0x55401c850502be 0xc3c35180e701aa)) (q (w 0x217407380d502be 0x3d7a01cc0390a1a 0x1acc42640d5872a 0xe441840e782be) (w 0x4c5c78c2e851f 0xbd607181191fa2 0x39c75f8003051e 0x1c245f140398072))) (q (q (w 0x2a74476828e81cf 0x23ac4c940398072 0x1a3414f82db063e 0xc4601c884a861f) (w 0xe42a587d70a91 0x1ac4001815f039e 0x4c01a8f4a8673 0xea608c848d0922)) (q (w 0x1026439840910fd 0xb6c14f830f0561 0x412a204c409090f 0x173e71b85a1860e) (w 0x2e9c59b8b911661 0x183e37f831b05ca 0x18c430784e910e5 0x13a444144098812))))) (q (q (q (q (w 0xc42204c5050812 0x220a274c15f090e 0x143420484e90b9e 0xa3c01c815f0672) (w 0x5400b85848073 0x36439388568673 0xe414780030752 0x1c9a1d4c15f0622)) (q (w 0x143424388c51ad2 0x57c1888b0b0752 0x2f8471b40398072 0xa3c01c815b0622) (w 0x23a4710403982be 0x1a1a0afc6a30bc6 0x364418b82a111ca 0x3efa147c6a30d12))) (q (q (w 0x20da188d0b104ea 0x27c84183a9a12a 0x2232204c0391822 0x42544308873215e) (w 0xe4608809f0812 0x121e1ca8c26813f 0xe4458886710f2 0x37940aa89c089d3)) (q (w 0x36bc84084410c42 0x3cfc41f45cf8e0e 0x183e41988351082 0x1afe43580d510bd) (w 0x1afc4258f7b10ad 0x13a42e7860f1d62 0x13a427a87072162 0x1c1c1d445cf813e)))) (q (q (q (w 0x1c1c84a88728753 0x173e2e285ce8d7f 0xd2c12781552109 0x2732373c7070692) (w 0x1b9c8214727872a 0x19f4352809f08fe 0x1c1c6bf8d27060e 0x173c2f184e909ea)) (q (w 0x13a601c8852813f 0x34ac59e858d11dd 0x13d416e84ab0566 0x21322e7c29f0e0e) (w 0x20c2373c09f18b6 0x173e274809f0b9e 0x343459a87292041 0x3ea45448fa106ea))) (q (q (w 0x2154396c3d30ade 0x1ac757872707be 0x3ac442b872f872a 0x13a437388490b9e) (w 0x188411c865e8b9f 0x35a48588ca71d4a 0xe1482184411d86 0x279433e86a508fe)) (q (w 0x13d404f85cf0bc6 0x21c204fc4e90e0e 0x21b44348e091672 0x1ac47af88ce8b9f) (w 0x389c2f790ac8dcf 0x14146c6473789ea 0x12ac39b88931b6e 0x293443d473d89ea))))))) (q (q (q (q (q (q (w 0x173c857888310fe 0x241c54082d90c1e 0x365418d8d7f0b96 0x13a427a8dfb0cfa) (w 0x13d418d8ded013e 0x425c45c45cf89d2 0x173c6f684e909ea 0x173e27484f50636)) (q (w 0x17fc3c5c90b1a49 0x3cfc75d889310e6 0x14743c047a79672 0x13d4351890b080e) (w 0x1e060b78566880f 0x101c4498db70a0a 0x21cc210843b103e 0x1cf441b90af07be))) (q (q (w 0x223c1ca87a71116 0x27c2e78861111a 0x3ae2203c4e909ea 0x223c2e7c6012066) (w 0x101c3858e85111a 0x101e274809f0072 0x34944198f5f10bd 0x21c42ff890b1002)) (q (w 0x21a41ca8b391d76 0x201a39ec4f510da 0x1e2c42347a78956 0x183c8518b390bfe) (w 0x3fba307c83f1086 0x183c397c72f215e 0x27c01c873d0f4e 0x183e20384e909ea)))) (q (q (q (w 0x15ac7e38df712d9 0x21c22b5c4f50a76 0x21b4373873d8b9e 0x3bdc13446e7872a) (w 0x2b2404e850501b2 0x233454b813b2086 0x264c2e58385001e 0x11a42338871062e)) (q (w 0x37944778d2b08ae 0x20cc2558d950e6e 0x21fa04ec4f510da 0x3dec2c682b305ba) (w 0x23bc4648d2b0d0a 0x210c39b84ab1b2a 0x25ec2b5426989ea 0x9942558de5060e))) (q (q (w 0x211c70989248ad7 0x15ae13284f50ad6 0x2df42b3821512f5 0x3bd428283d70842) (w 0x102c6db8ac91c0e 0x9a4132856b0c02 0x15dc27a86b1013a 0x9a66b987b0813b)) (q (w 0x2b240ee8ef520ed 0x3fbc13284250c02 0x1c9c1ef83d310b2 0x27437390af00d6) (w 0x15dc01c86b1072a 0x101c274809f0c1e 0x21a44ba8870813b 0x1cb41ef456b90da))))) (q (q (q (q (w 0x210c757806b0e4e 0x232479f887f0342 0x6861ca856b1176 0x220c7ae872f108d) (w 0x101c01c88bf1e7e 0x27437e83950ad6 0x20fa307c09f09d2 0x2df47ae82131ef2)) (q (w 0x381c77a887b07ae 0x180459c840b1592 0x684132860f1ef6 0x27c35883950ad6) (w 0x13a404e86fd080e 0x15ae39e886c8343 0x10840ba8e2d1199 0x3ae4703882f0cd6))) (q (q (w 0x1a04712460f9c02 0xedc2e583690b1e 0x275c74f46e7a156 0x2d14335845f08c2) (w 0x158c28288cd11be 0x10bc21d882f02ea 0x183c30186e70842 0x183e1ca84f50956)) (q (w 0x10bc0d4801f1f35 0x1c9c1ef8a2d03ba 0x1b9e1ca8eaf00d6 0x994373860f108d) (w 0x183e2bb80031192 0x2df43b082150765 0x3bd470383d7078e 0x180456486e71c02)))) (q (q (q (w 0x183c42c82650816 0xe400186b10ad6 0x2740d085770dfa 0x101c274809f0b8e) (w 0x1bf4400409d90ae 0x210c38583e4813f 0x1c2c42641a1911e 0xf9608382d68767)) (q (w 0x21fa203c6012145 0x13d416f440b9672 0x213404e84e90e16 0x1b6c242867085bf) (w 0x15ae2b78ebb0e66 0x15aa307cba5152d 0x15ae544860f0576 0x4b236dc4891df1))) (q (q (w 0xba469580d91982 0x1b9e25583950c1e 0x18044ba86db12e5 0x13a4373809c8db7) (w 0x1994244859e8dcf 0x180477c86df0dc6 0x20fc2b58eb08913 0x82400f8bf28ad7)) (q (w 0xc1c6128c6b0692 0x13d471389250b96 0x1cb436d88468e5b 0x20fc2b58843171a) (w 0x2740e78ff70dce 0x20c22b5c2df09d2 0x2a236dc4e92106 0x27c44182e30956)))))) (q (q (q (q (q (w 0x1b6c2b584e9013a 0x211c1878924813f 0x13d404e809f106a 0x102a04fc56b09d2) (w 0x21ea187c4ab20e6 0xc3e255830f20e6 0xc3c41f84071085 0x2742b586db013e)) (q (w 0x3ac4274409f89d2 0x19c7848118861f 0x184657440782ae 0x15ae00e83ba8817) (w 0x366440c8067080e 0x1ccc544860d0a0a 0x15bc27a83951d76 0x13a418780d5039e))) (q (q (w 0x215404e809f05be 0x101e2308eca85bf 0x1b6e1ca8eaf1f05 0x3fba04fc0d5013d) (w 0x216204fc09f0072 0xb7c04f88551672 0x13d439f89e4813f 0x8fc10842df8e0e)) (q (w 0x14c41c286f9001e 0x2d6c7d183cf08fe 0x122445b42118682 0x19e433f86850422) (w 0x407405e82b3124e 0x63c17488b3154e 0x15dc41e85b314ea 0x2f601c809d013e)))) (q (q (q (w 0x2ba40c782e91cd1 0x27404f80bd0956 0x10843c08ae68423 0x14ac37a85ff0c76) (w 0x172c56b88430682 0x211c71386fd1216 0x8fe421848909ea 0x84411f8e391069)) (q (w 0x27c04e80bd05be 0xdbc03083ba817b 0x95471e859a8423 0x84438e41f783ee) (w 0x101428b8ed10fbe 0x360c518849108be 0x3abc1ca80e31fee 0x8fe01c8fef0423))) (q (q (w 0xb7c11f85cf10b1 0x2f404e809f09d2 0xad204fc857013b 0x172c342836918e2) (w 0x2f636a847b0902 0x4a211fc7490921 0x106c58888f91532 0x172453b881f02d6)) (q (w 0x43c04f84090342 0x34ac1b486810cee 0x19f46fd88610956 0x68627484f51b2a) (w 0x2f2204d08309d1 0x232405ec2651c26 0x365433e8871117e 0x1bf40d084ab09ea))))) (q (q (q (q (w 0x106e27484090f4e 0x104c1838a290ac5 0x33a41e782b5206a 0x12ac00483810056) (w 0x119c34086850cee 0x122a244c5c91b2a 0x5542b185051e62 0x1b541f083070696)) (q (w 0x106c2448d070712 0x12ac6958f5d013e 0x13d46ca84570cfa 0x10242e481a109d2) (w 0x217c05e887a87c3 0x3d7420483e110fe 0x12ac27a8d950cfa 0xad205ec1a109d2))) (q (q (w 0xc3a0d0c6d5165a 0x2f41d4809f205e 0x3534426430f89d2 0x13d43838ec3061e) (w 0x426484d430f89d2 0x1afc62d88611116 0x1c1c76190b1061e 0x13a405e83a909ea)) (q (w 0x23b42828f0a861f 0xbb454083071062 0x1c1c05e84f50572 0xea6187834309d2) (w 0x159a1f0c0bd1061 0x1104209866112fa 0xc1c68380090756 0x37bc22a8d271dfe)))) (q (q (q (w 0x13d42418df9192e 0x70c30d86910e0e 0xcec0a3824c8813 0x28a42b381c3183e) (w 0x1b4c3278651060e 0x51e30d87071a4e 0xe341b489cd1091 0x19ec33e85b908fe)) (q (w 0x70c1f08409028e 0x1a4476190b10c36 0xea4425829f013e 0x13a427a8707061e) (w 0xc3e6b48c1e828f 0x1b5c111867d1751 0x1c2c18d8bdd1bf6 0x13a41d4c84d09ea))) (q (q (w 0x19f458a43e1828e 0x102672886d31342 0x2b3c0ee805315b5 0x3944600817d160a) (w 0x994204855d0abe 0x13d4419883f1086 0xd0c0a384e9017a 0xc1c5e7440987c2)) (q (w 0x1ac50c81dc8837 0x106c600817d0913 0x51c05e84091092 0x1b5205ec3e10686) (w 0x1a1420d81a107d6 0x2ba469588490cfa 0xf840a380bd09ea 0x71c1f240bd89d2)))))))) (q (q (q (q (q (q (q (w 0x3c0b58d52828f 0x2c242db8d2b0702 0x73c48f84e90956 0x365c35041a1817a) (w 0x13a401c81a1106e 0x80c8584039817a 0x3c6c021807c8343 0xa2c6a4906702f2)) (q (w 0x277c42682e50d42 0x16fc3838ec30342 0x2f427484f5013e 0x13a41d48039021e) (w 0x3cdc15681ee8073 0x186c22084551bfe 0x1b4c85883111a06 0x3b0c0d089df0b7e))) (q (q (w 0x2b5a03ec70709ea 0x1f4339867b0fee 0x3b0c0d089df0b7e 0x27c241870709ea) (w 0x28a203ec0bd09d2 0x3c1588d53060e 0x16dc69586850702 0x12ac1748d951612)) (q (w 0x2f401c883109ea 0x26a442e42e989d2 0xc46183834b02aa 0x13d4188892510b9) (w 0x1f601c807d09d2 0x1dec40682610c21 0xc1c3b887790692 0xa5c11a81e70366)))) (q (q (q (w 0x3be4289803d052a 0x32ac7af82c3057e 0x1664071807d205e 0xe405e81cf013e) (w 0x1a447b0403985d2 0x212c653807d85b6 0x79e18f831713be 0xe40f38e371095)) (q (w 0x1f201cc0bd013e 0x36cc36a407d837e 0xad205ec67f0d0a 0xba636a81e78b1a) (w 0x2f660080bd0561 0x13d45f083b31bd9 0x1652188c03909d2 0x7144c943a9870a))) (q (q (w 0xe1482182e9001e 0x19f4342846908ce 0x12ac6ca8d2b0cee 0x3d120e2c4f50ae6) (w 0x27942dd85e30cb6 0x2f7c18842e98ae6 0xecc38382e88767 0xe404f83071326)) (q (w 0x2f4174c4e909ea 0x71427a82b905da 0xe427483110686 0x6641d440bd813e) (w 0x217c14f830e8753 0xece769800e861f 0x35a45098c81001d 0xa7c10286a7066a))))) (q (q (q (q (w 0x15cc42f830f0d22 0xeca187c09f0072 0x3e243b8871d0172 0xece41a8599045a) (w 0x1b542e585890fd5 0x6741d982050d4e 0x7740eb806300b2 0x20d41328691053e)) (q (w 0x387404f85731086 0x664187817d09ea 0xc3c2448039032a 0x30040be81950332) (w 0x13d405e82e91c3a 0x13a41888343038a 0x134205ec09f0072 0x119c00790430382))) (q (q (w 0x2ba4695867708d2 0x12ac2de90250ae6 0x20c4817885c838b 0x71471c884b0b7a) (w 0x13a416f8591051e 0x16f43f7818f078a 0x27c01c8573017a 0x27e60e826c8073)) (q (w 0x77205ec15d19b1 0x99459290ab0afa 0x57440c41c5886e 0x16b420a862a851f) (w 0x19f475284a3048a 0xb7e34686f30dea 0x812174c3711345 0x1aac64b85af1372)))) (q (q (q (w 0x2b847a3867b0d52 0xc3e19687030c2e 0x1af2188c3710b05 0x129424c43b389c2) (w 0x186457843c588ca 0xf9622b84a287c3 0x3eea204c01503ad 0xf6c2ee441b833e)) (q (w 0xfec335848a8913 0x173431e44d19a1a 0x16bc02781c889d3 0x2ac457245838b62) (w 0x2e822c6caff14ca 0xe442745b38dfa 0x812328c0030c9f 0x126c3478f7f049a))) (q (q (w 0x191c42883cd1c2a 0x50409f84510ca6 0xf2c1e68139027a 0x15842b2816f0ca2) (w 0x13bc36786d3044e 0x259c42841398d4a 0x221a09cc6510272 0xef209ec8850072)) (q (w 0x214209fc11919be 0x129442741418c9e 0x21420a0c1390282 0x42c428464f8006) (w 0x13c16b46538006 0xc7618e86d68cb7 0x208228ec51d2111 0x147c0a046bf80ce)))))) (q (q (q (q (q (w 0x1b9e75088508283 0x1b7a396c37118d5 0x105432f472f9fd6 0x1cf629285668e6f) (w 0x1cfe2b98fc30b71 0x12643a4c6810b71 0x1a2c75447818d1e 0x1e9e2908dbe8f17)) (q (w 0x2d5209cc51b0271 0x181c37147cd8ce6 0x12541d747d78a1e 0x188c1d08e448fbf) (w 0x1fbe00981188fd7 0xe760d7839d1e9d 0x1ff618583091df5 0x20066c08be50efd))) (q (q (w 0x201634585232029 0x1b5c36a86a30e29 0x1a9c18a8e34900f 0x8041018292862b) (w 0x2bcc0278f3890bf 0x6645538a0890cf 0x21ae2e586c090d3 0xafa437c1350641)) (q (w 0x1e0c14b8ab7090a 0x1efc3ab8de90f82 0x234428984b70f86 0x1f062ea83dd0d2e) (w 0x168a466c4db078d 0x1fec08c8033006a 0xa9c08280cc8ff7 0xcc4c740cd88da)))) (q (q (q (w 0xb0c3f78119052e 0xce5c78cfd057e 0x19e633c86850931 0x233e43b800310e9) (w 0x4f446fc003110d 0x23a621d89d091cb 0x23ae34d8699164d 0x2692477c1571449)) (q (w 0x225a47dc11901b2 0x3592480c0030072 0xf643c649098bc6 0x242e1ee8f228f1b) (w 0x1e2a181c3030a29 0x994274478b8a46 0x120426b86c09227 0xeda2bec3690afa))) (q (q (w 0x165248dcd0d0722 0x1bec54a491f8bde 0x107473d49258d46 0x10760a8868b082e) (w 0x16960d783990b49 0x126c0a684170295 0x25361d684a2924f 0x1bcc37a867d0c3a)) (q (w 0x10341d649538d16 0x259e1c7849092cb 0x23524b6cc1d04d5 0x2a424bac36b0ba6) (w 0x5c4534497b8a46 0x263e1f1856492fb 0x146c4cac4ed0ac9 0x26862e589ac933b))))) (q (q (q (q (w 0x30ba4d4c10b1c35 0x115c230847f1c96 0x7f634b81fc9357 0x270638281711bd5) (w 0x258e25480f912c5 0x3b024e5c5370945 0x13944ba49df853e 0x33c068872492eb)) (q (w 0x27e6252847c93cb 0x1f8a503c697141d 0x3f042454a178fda 0x141c2a34a1988be) (w 0x5ac04d4a1b886e 0x3d5c7224a1f8a52 0x16fc33d86a90d56 0x28963808d9f0c2e))) (q (q (w 0xf3a514c667091d 0x15cc1d0868709a6 0x164c2dd8e029463 0x6641d482d91802) (w 0x38e414f8abd070a 0x28342ca4a658ae6 0x11a41804a0d855a 0x1aa47414a759ca6)) (q (w 0x400430389169503 0x2b740258a8e9513 0x232a547c29f05b2 0x243c23a4a9d89c2) (w 0x18402b86da921f 0x2ac6271854c8db7 0xe841f04ac9885a 0x2b36015848087c3)))) (q (q (q (w 0x2b3e04a8445015d 0x75a56bc5e50b1d 0x13cc81d4adb84ca 0x2b862b2856909da) (w 0x127c26184132085 0x2b96347846519e2 0x2ba620a84190935 0x4fa578c06b1961)) (q (w 0x2c262828aff80d6 0x290634783a11481 0x3df2588cd1f1599 0x15bc2d188ff046a) (w 0x2cc62798c28965b 0x29ac598899d079d 0x280e02b8a02933b 0xdf259accd70e1d))) (q (q (w 0x109465943d387a6 0x2ce628d8e14966f 0x11ea297c52f2085 0xc6c7014b3d88d2) (w 0x2d563808c68968b 0x2d8e27089610a99 0x127a4a9c02f12a5 0xdfc6e5449f81e6)) (q (w 0x28fe51f86f09723 0x26725b9cb7319e1 0x2e860b8899d894a 0x106a5d2c9811b0d) (w 0x99c0324ba9852e 0x2eae12e864280cb 0x16bc2d8804f03c5 0x9e45778dbc809f))))))) (q (q (q (q (q (q (w 0x2b94063868695df 0x119423d847d098e 0xf82063c5730d1e 0x17943ae43e18d1e) (w 0x31e00580c695cb 0x2f3e68a8e050759 0x2f7e08586930945 0x2f8e03080570e3d)) (q (w 0x2fce23284a70931 0xeaa600c6931a75 0x367a608caf310ce 0x239c46d4c1d8e06) (w 0x24e246dc411081a 0x275c68547ad8f5a 0x1b5432286d29273 0x2bbe3848aee93af))) (q (q (w 0x30963458ceb1a09 0x9dc0b680931b71 0x1bfc3458cf49853 0x30f637f8c249867) (w 0x16ca626c26517e1 0xa5c17b45b38a46 0x31c67d1847a98d3 0x14cc618c68b1861)) (q (w 0xdac4fe4c778c3a 0xf862dd83e093fb 0x108c36e8401076d 0x1bc40d4c798a1e) (w 0xefc01a839e9037 0x108c2a34c81876e 0x2da655c50f191f 0x3445bf4caf8caa)))) (q (q (q (w 0x12f405f8e7696ff 0x198c381862e9963 0x1a2c656462f8cba 0x330e1d38da89967) (w 0x1a4c153810505a5 0x33d6347849c99b3 0xd3267ec20f0b09 0xcc8258d038416)) (q (w 0x5646ea4d0582b6 0x33b63548cec9a0f 0x3102685c38516bd 0x82c0194c418e06) (w 0x395412489889a1b 0x1bec687c6a30de6 0x347e0848dde9a2b 0x2002690cbe30f85))) (q (q (w 0x1cba400ccff0e3e 0x924316472f8c02 0x349e175905e9a4b 0xa601483ed070d) (w 0x8ea268c3f909a1 0x210a11dc2f90432 0x1982695c83311d2 0x67420681db049e)) (q (w 0x3ce430b87010756 0x34ee2dd8af310ce 0x172c4d68a191e45 0x10c421383690eba) (w 0x2482213c3bd0776 0x67422a84318bfe 0x10c43304d49871a 0x164c1b483bf0842))))) (q (q (q (q (w 0x1c346a481d902fa 0x15cc1278263106e 0x1352218c83f0b76 0x245c10290430a0a) (w 0x186c30c85e708ee 0x164c33986770bfe 0x5f42da84551aca 0x10c40ed81dd033a)) (q (w 0x34ec4238427071a 0x11c429e85730b76 0x205c41f8d2b1316 0x20ec01c88451066) (w 0x2342213c4ab094a 0x104c66a44318a22 0x89c15a44778756 0x15cc26ac1950b22))) (q (q (w 0xb243954cd5853e 0x2a0a164c29f0562 0xb5a395c573032a 0x70c52c8d2b8492) (w 0x352c3f94d3b8d22 0x3526236800d0ae6 0xa7c17c82c50561 0x2b1c1568a8285f3)) (q (w 0x19f40058573054a 0x326064846d08d2 0x32417c8d490b61 0xeaa064c5730d22) (w 0x16c416b8415020a 0x1a1c17f800d0fe6 0x1a442b9829f0192 0x1a1c18082fb0592)))) (q (q (q (w 0xa7c2b986910192 0x8140808d3a8193 0xa7c2b980c909aa 0x8142378ad08193) (w 0xeac2f383cd056a 0xa9600481990b22 0x37e44eb8a210b1d 0x34ec31689930bc6)) (q (w 0x1fcc2d8804d074a 0x39b414f8691038e 0xb26064800f0ae6 0x228217cc003112d) (w 0x24841d2c8ad0006 0x189c1d587f293af 0xad44c981c314b2 0x15cc16480090332))) (q (q (w 0x116482c42c9853e 0x41c3d444598a1a 0x116455e872b001e 0x232c44f88ab116a) (w 0xa7c15c89d70592 0xc5c10244598192 0xe0c26a82b50bf6 0x66415285930b22)) (q (w 0x16bc52c81c7001e 0xa7c2b986910b62 0x264c1bd42a58192 0x1a8c31283370196) (w 0x15cc73682c91d82 0xe1a065c2a5053e 0x26442c882c98332 0x1a1c23783cb0bf6)))))) (q (q (q (q (q (w 0xa7c2b98691137a 0xa9430b80cb0192 0x1914323856086f7 0x13141e583870b1e) (w 0xbfc343846f0996 0xb7416b84af08b2 0x1fcc527804d14a6 0xa7c2b98691038e)) (q (w 0x3c15285ff0192 0x33541bd82050192 0x132c262856088df 0x19143238687079e) (w 0x12bc2fd82fb0c32 0x16441c182b508b2 0x11bc5dd81990b26 0x15cc348820506f6))) (q (q (w 0x32c15285ff053e 0x3f2c3f940cb99aa 0x32c0e186271a76 0x32e152829f0ae6) (w 0x119c8218ad7079d 0x13416b82ff0d0e 0x81414f85ad0756 0x32c2b98c971ac2)) (q (w 0x391a152c6190d22 0x2824007437b838e 0xdee0e3837b08b3 0x15cc06482a50b6a) (w 0x1162152c6910196 0x16c222cc00f0332 0x32c064857306f6 0x135419b437b8d22)))) (q (q (q (w 0x13469d82d714a6 0x15cc22c81c70fe6 0x1a4406580c9053e 0x32e1bd82a506f6) (w 0xa9634883a720a1 0xf3c18b86190bf5 0x31941c182b50b22 0x164a1bdc573001e)) (q (w 0x814356837b1c8e 0x16d42d781c319aa 0xa94064829f0d22 0x17ea1bdc5730196) (w 0x1a1c0e187f70d8e 0xf3c356846b040a 0x164c2c88383056a 0x1a4466a800f0332))) (q (q (w 0x15cc15280c9053e 0x326065837b0742 0x32e06485bb10b1 0x17cc2f783370d5d) (w 0x329a152c3cb05fe 0x26ba1bdc595032a 0xe0c48f446f88d6 0x20c2257c199079e)) (q (w 0x406c3e144c5939a 0x20cc4388be30dc2 0xeec1db8425098a 0x205a262c0b906d2) (w 0xdea265c83311d2 0xf442f78695098a 0xb7470f86871d82 0x3364082846d079e))))) (q (q (q (q (w 0x1a4423784af001e 0xe342de829f0ae6 0xe841d380c90b56 0x283415a437b8196) (w 0x3c34381990706 0xb5c16c8105092e 0xa7c2b98691059e 0x125e1d380c90b56)) (q (w 0x131624b85f3194d 0x16b60cc83830b29 0x336414f82c71c35 0x11b434382ff0d5e) (w 0x1a4426285ad001e 0x3242d5829f0ae6 0x125c1bd83cb074e 0x336455e8bc6892f))) (q (q (w 0x3242d5829f0d22 0x16b66be881e898b 0x5540b7834b106e 0x17bc63785668bdf) (w 0x12742598711060e 0x133460482d9058e 0x1a1c15a86a9098e 0xf3c2ca846b06d2)) (q (w 0xa7c2b986910332 0x3242d5838d0b76 0x125c26280cb0742 0x28c406642c786f6) (w 0x1a44163800f08da 0xb1e24b83a7053e 0xb1c2c48e030569 0x3242dd829f092e)))) (q (q (q (w 0x336400742c786f6 0xf4a1bdcbbb05ba 0x7c10781870f5e 0x27341a48f7907be) (w 0x336416c888504ca 0x83c7c0889e892f 0x3b6425a8187095e 0x1ec43e987930eda)) (q (w 0xf4c21784250f56 0x28b47bc83df0c7a 0x27341b485950b96 0x15cc2cc857704ca) (w 0x131224ec1990022 0x3c24e888505b2 0xb1c4318839092e 0xe9c1d080cb06f6))) (q (q (w 0x16ac1c685bd0aee 0xcac72042c78192 0x123a195c29f05b2 0x1ec43c98d7308be) (w 0xf4c21784250f56 0x27347bc83df003e 0xcac442437b84ca 0x22541c6883906f6)) (q (w 0xb744bc82d2892f 0x15dc43184971776 0x16ac2de829f0d22 0x2f1a24bc2c70192) (w 0xa7c5dd82dd186a 0x125c163864e893b 0x21944e6883a892f 0x227400188a8898b))))))))) (q (q (q (q (q (q (q (q (w 0x3242dd82c7092e 0xb5c0268612858f 0xa7c0cc8195194e 0x21241bd8830892f) (w 0x12741c685bd0aee 0x11c434880c90b56 0x35a1bdc0cb058e 0x18f411a81b5000a)) (q (w 0x1ec42e5876f0e82 0x7c1e985950f56 0x28b47bc83df02fa 0x20ec262826506d2) (w 0x15dc15c837b10ca 0xe342de85730b32 0x1a4424e82c708e2 0x1606580c90b56))) (q (q (w 0xdf4000801f207d 0x1e643c987710f56 0x125e24b859486f7 0x10941bd8a190b96) (w 0x27341b483df085e 0x4f4443889100d6 0x32c002883710c2 0x16642bb82b90656)) (q (w 0x12741c685bd0ae6 0x11c434880c90b56 0xfbc1e74005858e 0x4f668583a9098e) (w 0x28c41bf82a5092d 0x3c0828e531c3e 0xe842328687027a 0x16ac1638005074e)))) (q (q (q (w 0x32414f85730d22 0x13e429b86ae800b 0x134c232837f08fe 0x29d425184d3199a) (w 0x1a1c00281051ca6 0x1a442b9829f08ca 0x1b141f78e02827b 0x342c0cc83a9056a)) (q (w 0x10643748d24854b 0x71c25185b91c3e 0x3a163c691021a 0x1a1c16382a5027a) (w 0xa7c2b9869108ca 0x4f600280c90b76 0xa960ca831f0569 0x81439f81c31a55))) (q (q (w 0xb1e002829f0d22 0xcae265897f1031 0x231a1bdc6bd1121 0x2dc1bd832b0d7a) (w 0x1c5c26b85590ab6 0x223c477882a86f7 0xcac2d6441990da 0x157c05b84270832)) (q (w 0x1c5c1bd8b3d0aba 0xcfc31185390dea 0x2042ca83692086 0xc1c1138219044a) (w 0xad416c82dd0d5e 0xb1c0ca89f5054a 0x15dc7298a7509a6 0x3242de85bb053e))))) (q (q (q (q (w 0x284c34a800d0016 0x1cfa195c5730d22 0xc4c4f6837b957e 0x1a4416c8b9713ea) (w 0x81220cc005053e 0xcaa1bdc2fb06f6 0x1aac0ef432b8202 0x1abc1e6862c884f)) (q (w 0x125c3549060892f 0xea400781c70b72 0x65415a8227141a 0x15cc34881ff0402) (w 0x1406485bb053e 0x29946b344978656 0xcac16386af0796 0x1a442b9829f0d0e))) (q (q (w 0x13160cc8d66893b 0xbec17f82b505ae 0xcac0028427093a 0x1a442b9829f0d0e) (w 0x109e72382b485ff 0x16a40e3873f05f6 0x14064849705fe 0x15cc14f86870656)) (q (w 0x11fa17fc2dd0d22 0x189c82183cf09f2 0x1a9c152873f040a 0x1a1c00282ff0d4a) (w 0xbfe3488573053e 0xbfc4fa837b0561 0xa7c2b986910d0e 0x40741e742ff800a)))) (q (q (q (w 0xab623382ad0642 0x189c15684c50569 0x1cfc1638205157e 0x1414f85730d22) (w 0x42aa156c2ff0656 0x212442c8f23084a 0x216c36086bb0972 0xfbc24084b10a7a)) (q (w 0xad42ca83070b96 0xdfc1e884710ae6 0x1a440a342ff8072 0x21944e188a8828f) (w 0x125e20c884c86f7 0x51a24ec1951cbd 0x71c2dc862d066e 0x3242dd829f0d22))) (q (q (w 0xab410183c9000a 0x10642b9837f093a 0x125c17f88508973 0x12e40078bbb0332) (w 0x3242dd85bd053e 0x349217fc32b027a 0x6545d644b9866e 0xf3a262c32313da)) (q (w 0x224c31186eb1d06 0x17fc47288911242 0xf3c5408d24898f 0x2174490885a8997) (w 0x1dcc0da837a899b 0x22a42eb806b03ee 0x1a74266803910ca 0x21744908c870dbe)))))) (q (q (q (q (q (w 0x131c26583f70c46 0x15dc15c8249098a 0x16ec2de829f0b32 0x16e42ff802f05fe) (w 0x142b98691038e 0xa7c0a380c9027a 0x188c54083ce828f 0xe44908844836b)) (q (w 0x4f40a3883b108e 0x71c2dc81b50bfe 0x15cc14f82ff000a 0x3ec55a413d8d22) (w 0x4f614f813d05ba 0xad42f883170559 0x6641d48a650832 0xbfc09e800f1776))) (q (q (w 0x4f6195829f0ae6 0xc042698ddb0d5d 0x290c06686870966 0xa7c348885108da) (w 0x2692066c1010006 0x33416e814781e2 0x4f400285730d22 0xa7c70982b4819b)) (q (w 0x12e416b41b584ca 0x14c0ce80510b72 0x6540ee81d7001e 0x15cc348817d0332) (w 0x1406485bb053e 0x9940668653036a 0x16f442440518196 0x213c02880c90197)))) (q (q (q (w 0x20ea028c497027a 0x213a066c8390006 0x4f408581b58c9e 0x7dc34881fa83ef) (w 0xc7c755849c855b 0x154429082c7079e 0x1a1c25184b30d4e 0x6d4237846d1486)) (q (w 0x1409e81f7055a 0x1a442b9829f00a2 0x16e469282d6858f 0x11bc257800f038e) (w 0x1409e81f7036a 0xa7c02880c90b76 0xbfe16386910ae6 0x1b52180c19520d1))) (q (q (w 0x329a195c6d10aaa 0xb5c4c9832b0be2 0x19f414f85a90c4e 0x148424d86910946) (w 0x1440fb81b505fe 0xcae0648005027a 0x70c0e38993084d 0x144002832b0b72)) (q (w 0xb1c3488573053e 0x70c27d894a8657 0x12cc3e68ae90b72 0xbfc1e4832b0e2a) (w 0x7dc15681b508de 0x16ec002813d0832 0x15cc14f80510192 0x1bb416b40c98d22))))) (q (q (q (q (w 0x12bc00781c70b72 0x7dc0da846f0a66 0xa7c0288005027a 0x32416386910ae6) (w 0x201415283368387 0x3240e1849b0966 0x1440fb82ad036a 0x1614f8005027a)) (q (w 0x135c028c8f710b9 0x4f60bc87a68193 0x3120e1c1711489 0x31642f8293047a) (w 0xd720e3c5f50639 0x24220fbc16905ce 0xab62f1875d1d3a 0x1aec1bc83dd1301))) (q (q (w 0x1af425b869711ee 0x248446884050d2e 0xb5e337900e858f 0x22244478a2510c1) (w 0x2b5471188fe85ff 0xcae345897a863b 0xde602b89e50ed5 0x273a1bdcb390891)) (q (w 0x271a1d4cf2f1692 0x1e3439289ad06de 0xdbe3068a550f06 0xc2c1a4820d0d75) (w 0xa5c7a08ab68833 0x183c288836f090a 0x3fdc1ca88d1171a 0x26b41eb8e7486df)))) (q (q (q (w 0x1c0c85044278f1a 0xcc63828330890b 0x1f7a04ec5990139 0x14947ed4497809a) (w 0x131e0b790108973 0x1472265c169127d 0xc9418a44cd8d52 0xc96236849e862b)) (q (w 0x236a24fc46513f1 0xca426244f98a66 0xc3e346830e898b 0x163220ec5390839) (w 0xdc4487451d8e1a 0x157e03586da8aab 0x26aa2c6c1cf11d1 0x8e42c145a988e2))) (q (q (w 0x42322c1c65d0b62 0x3e022d6c7010d52 0x16c22dec3070b96 0x1a2433d89bd0472) (w 0x184e83686708bdf 0x1f5459384e71359 0x7fc55d44e78f26 0x1a6425b86bc8c4f)) (q (w 0x191e00188988c5b 0x251a329c42d1f9d 0x2532357cb8100ae 0x1b16349800d020a) (w 0x1b1e16c8323059d 0x2e005800d0101 0x3a36dc8df1109 0xbc415f46e981fa))))))) (q (q (q (q (q (q (w 0x1a2c2918dcc85e3 0x63c79a85828dd7 0x35942b9868f0332 0x29a22c1c5bb0eba) (w 0x226a376c525131e 0x1cae45380030072 0x245a39fc3ff1d9d 0x216a1fec3fd07f6)) (q (w 0xeea04ec84f013a 0x26521e9c3bd07a6 0xf8c2b4451f8a3e 0x18944de45658aca) (w 0x1e9e0d3872e8edf 0x1bca3d4c1a711b9 0x2ca3d5c6a90a62 0x1a1452f47d587e2))) (q (q (w 0xc414d47df95ea 0x119c2768d948537 0x1fce1c68cee88cf 0x8c7344833984e) (w 0x1434399485f95ea 0x218e14f897690c3 0x23ca432c52516e5 0x21b625480f308da)) (q (w 0x3cbc5a8878d0a99 0x1e643dd880d073e 0x6cc3b887770ef2 0xbcc7598c8717b6) (w 0x82c5a78f5b167e 0xd345a48d0501be 0x1dc62cc815b2096 0x24dc59384e30d71)))) (q (q (q (w 0x24841848bdb0752 0x2d242cc87710d2e 0x56c1a6820b169e 0xf3a1d4c8572096) (w 0x33e229dc53b1552 0x390c76f4771928e 0x1de612c8ce68eef 0x141c1e38b511561)) (q (w 0x3e023ddcfc50a16 0x3102438c5db1ed2 0x56c5f648db8666 0x237e50c898c91bb) (w 0x23961b68c53077d 0xafa474c38f189d 0xa1c07048ef9416 0x23ce4f2878281c3))) (q (q (w 0x3b6a47fcc0b0d71 0x152a487c45d00b2 0x26f437c454b8846 0x17747b9462b8c56) (w 0x10fa48fc7ff078e 0x4640ed8543014e 0x1b841cf803b007a 0x1f0c3c987b70f96)) (q (w 0x2f247cf89cd07f2 0x30b434b837100d6 0x115c69486f8887f 0x1c1426647b78cfa) (w 0xb7e08582de899b 0x8aa3e5c6a30e2d 0x135c4d0493f8052 0x345463b8fa29297))))) (q (q (q (q (w 0x25de3468998929b 0x247a3cac7090f29 0xdac7dc497b8f0a 0x16540c885c692ff) (w 0x10b44bf458f8b1e 0xb0466f85a292ff 0x260633784570cd6 0x2eaa4c6c69f18d1)) (q (w 0x1214608498f8baa 0x26663d583ce932b 0x19724d5c66713f9 0x142c2a349af8bca) (w 0x14c47444298852 0xe3c24880d9024e 0x8a61148aaa8923 0x270e07c83330839))) (q (q (w 0x732419c1a71065 0x3e7c48f49c78082 0x275e03083be939f 0x19bc14d80612149) (w 0x3ab41ef83bd16e2 0x38c1c79001091e 0x27e61e68cec8537 0x25b23c0c19d0f01)) (q (w 0x83631d8641041a 0x27b2024c4170091 0x103c04d496d9542 0x2d405683e7089e) (w 0x335a04dc09100de 0x299a207c31b1682 0xb9c53049fd8a4e 0x104c2dc85c49417)))) (q (q (q (w 0x92422083b10cc2 0x9e43908795079e 0x6842f486730d4a 0x37ec49a8f1d2162) (w 0x1a8418d84f51afe 0x9e61ec89d48343 0xf660d38bc30dbd 0xada4eac03910b5)) (q (w 0xcbc47e89ed032a 0x175e38f85d6941b 0x358250cc7a3185d 0xd8a510c5730b76) (w 0x2f2a141c3190506 0x185c81542d785ae 0x25ae383896a944b 0x191a518c67703f5))) (q (q (w 0xbec10246478072 0x28f621b8a3c85f7 0x290e1db8a710c81 0x1f7a522c0fd1985) (w 0x2ea208dc1210236 0x103c1b347df8532 0x14b44fc440f8636 0x293e5a38cca93f3)) (q (w 0x8da0e6c2410399 0x8cc30681ad1ab2 0x349c2658d448467 0xada11bc731031a) (w 0xc6c5fe8907165e 0x296629a8bde94a7 0x15c252fc5230c7d 0x2b340074a6182e2)))))) (q (q (q (q (q (w 0x64c3984a65967a 0x29c6270884e94cf 0xbe44514a7591ee 0x2a0648088a285f3) (w 0x2142323c6471149 0x10442274a838ca2 0x2a861c183ce889f 0x1e121f3c3e7089d)) (q (w 0xca4543444f8616 0x266e2e6899a8653 0xad24b0c961126d 0x141c83c4a878546) (w 0x29262e68a489553 0xb0a555c53716e5 0x368a558c2bf0fbe 0xe7c1dc4abb8c46))) (q (q (w 0x1ba63748cf08773 0x1ba637480f319e1 0x2db23a4c0410e91 0x39f45194ac781f2) (w 0x15f44cd4a33946a 0x206a2bec5cd1836 0x3504824481b82ce 0x393a51ac1671a86)) (q (w 0xd040a74ad1860e 0x2b34734414f8126 0x86c0464ad588f6 0xc0a56bc0b5015e) (w 0x2b2c5394ae98d3a 0x42c2565c3711a62 0x2bd630c861b1d8a 0x262631185331311)))) (q (q (q (w 0x3e32415c4391055 0x17548434b2f8a0e 0x2c9a59ec2bf1562 0x3e8c7d34b478c0e) (w 0x1afe35f811896db 0x41725b8c19d1c91 0xf242804b978f26 0x69c56d4501879a)) (q (w 0x2ea60708d1095b7 0xaba23cd04308f1 0x36aa5d5c1950632 0x14e48034bad81f2) (w 0x6b40d788f29787 0x2d468880809797 0xecc5bd89ac97db 0x142434b84e1084e))) (q (q (w 0x111c4b54b7b8a1e 0x187c6fa86f092d7 0x2dae29b8b6a9813 0x152a61aceaf1a41) (w 0x59c773454b8a16 0xf342968bce989f 0x2f3e26d8548879b 0x1902629c33f0f55)) (q (w 0xefa632c6091782 0xf32637c279085e 0x99c0ee4c978952 0x2cc1108a869987) (w 0x3bdc1a988fd05fa 0xc0a110c4c7012a 0x1a5c36f88d1080a 0xff439f83bc999b))))) (q (q (q (q (w 0x22a4559882299ab 0x339e318858c99bf 0x33b60ed8a6f0779 0x1bd229dc70b0a75) (w 0x1f2e34486f90f96 0x1a1e35582a10d0d 0x2922355c3071335 0x3dcc605893706ee)) (q (w 0x119423c43778b9a 0x30a44f64479894a 0x11fc1f785949853 0xaae1bf86850556) (w 0x113a1bfc68b1945 0xc14392444f8612 0x3dc481e45958836 0x1772651c5cd0baa))) (q (q (w 0x3f043fa87250816 0x109c52a87230f06 0xafc2ce81af052e 0x2e3c490860d0586) (w 0x18b448541af91a2 0x2252316c8f71f02 0x5a4207490b9ffe 0x1bbc1aa86f894ab)) (q (w 0x1aa429686ee86ab 0x19fc15a46ef8d16 0x33be18d8709152a 0x22d445584b91101) (w 0x1401b4cf1913e 0x300407f8a3099f3 0xb0449c892a9803 0x1552495c66f08ba)))) (q (q (q (w 0x128a49cc37118ce 0xc0c3704c6781f2 0x345602a81dc9a0b 0xaca690c97915b9) (w 0x135c5764d25852a 0x349e2348cb495db 0x28fe66d8af7147d 0xb0c01d829901d5)) (q (w 0x1d1c0d38c27057a 0x1472694c77f1762 0x69c42b451d82e2 0x34ee01c88509a57) (w 0x196a25fc253097d 0x6542cb404d809a 0x21ac2cb465b8bce 0x350611480b090d7))) (q (q (w 0x196636586591325 0x30a413b80930fa9 0x31fa13bc16d13da 0x28bc24546cb987e) (w 0x122e28586030736 0x15f23eac7011b49 0xd43944a2f860e 0x97e227825e9853)) (q (w 0xd225e7c509179d 0x350e130863d042a 0x302e49b8c0b18f9 0x98448686950f39) (w 0x1e7610389bf0baa 0x18ea63ec3fb123d 0x109431d4d49886e 0xdac21683b69a97)))))))) (q (q (q (q (q (q (q (w 0x340e681834a9a9b 0x2d842818405190d 0x2f041178fea9aa3 0x359e3068920845f) (w 0x6ac5ab4d738f06 0x6ae06f82f10586 0x30e42cd8f2506ed 0x35d62e68697137e)) (q (w 0x2cda6bbc38d1a65 0x3f5c6474b37886e 0x199469c86d4991f 0x85467e4d398d2a) (w 0x541cf8d3299fb 0x1db43da8f910002 0xc4422d83c70f32 0xfe469943118cd6))) (q (q (w 0x2c04368439f877e 0xc6c47e85f1032a 0xfe618d8aef06c6 0x1e6634783a10945) (w 0x1b5a373c0390dcd 0x20823dac4f71292 0x5f4221889d1626 0xf3c5ee856711a6)) (q (w 0x1c2c0a0831b0f6a 0x4640aa8525204e 0x234e41c884900d6 0x1a840aa81790d7d) (w 0x242c82d883911a6 0x33bc16483f88d7f 0x2bd47c388fc8593 0x2bc4127889b06c6)))) (q (q (q (w 0x110435088491ef2 0x5c429287b5079e 0x416c41c81410636 0x17121fcc90b0e16) (w 0x17ac331865f15ea 0x70c38588fd06a6 0x76a2e2c1710d42 0x1e5412782ef0836)) (q (w 0x60c0c085c506c6 0x1104164889907f2 0x1ac0a083cf01b6 0x14943da86a11092) (w 0x20e435f81710636 0xb26385890b20b6 0x10ec5898bbf1131 0x2084571858d14ee))) (q (q (w 0x112411043f9913a 0x21241e782c907f2 0x14940a086a10f6a 0x1afc06c81710386) (w 0xc6c38588391216 0x10447444141a0b6 0x14a452685670e56 0x17241e788a9115a)) (q (w 0x17c40e38039114a 0x35fc2e58f1d12de 0x129435088490ce6 0x1a9418d81710a76) (w 0x71e38584f5123a 0x253c127803919bd 0x12940e388fd06c6 0xc6c6bf85cb0a76))))) (q (q (q (q (w 0x1c2c27a891d0d4a 0x1c2c0b881a102e2 0x5c429d41418282 0x68638581390636) (w 0x71e172818d056d 0x4e40b88a6b079d 0xb260d084f70e16 0xad45e4819910a9)) (q (w 0x16341b8883e87f3 0x210c40b853b877e 0x40c007898b07f2 0x103442486790936) (w 0x25f46e786a10842 0x416c0a0831b02e2 0xb241e7813d0a42 0x1c2c0d084f70272))) (q (q (w 0x205c573853a827b 0x1a820d0c98b1086 0x17fc20f42c982e2 0x8404b820487f3) (w 0x24fc18040218792 0x1a9c5a18021032a 0x25e18d86d10cf6 0x2c01f813b1ded)) (q (w 0x215a29dc0b517da 0xaf406c81a70f32 0x6c43378457057e 0x16362ca87828363) (w 0x50416481b11091 0x6c609e854f09ae 0x36424a83f91df1 0xd4c06280950442)))) (q (q (q (w 0x154c2a784ef15de 0x309442e82070592 0x4f42ab8a9b0362 0x155c60c870b0636) (w 0x81c385831b027a 0x8860d28304818b 0xc6c09e85571b75 0x20c21a9c2070e16)) (q (w 0x2d0c0104495819e 0x106c04b82ef0be2 0x860ee81d71316 0x61c3b182210e31) (w 0x11c438580c50042 0x15dc09e85530aae 0xb2442484950362 0x262a010d05b0282))) (q (q (w 0x7640468053016e 0xad4152817d0332 0x19c204bc2bd052a 0xe8434787c507ca) (w 0x1f7c42b87290d3e 0x25c0d381a50836 0x2ac406c857710ba 0x13dc010824f06a6)) (q (w 0x4f42a9854f0aae 0x1c2c18d81b1184a 0x5041648849092a 0x3444184021a0b6) (w 0xf3c0a0905b0042 0x1ed2010c4f709de 0xc6c1e7852502e2 0x1c2c010891d0d4a)))))) (q (q (q (q (q (w 0x17e40b883b0812f 0x31611185210792 0x16bc09ecaf110ad 0x110c208840d0342) (w 0x178c2c481710ace 0x416c5ee817d018a 0x19cc18d8f1d0dae 0x5043858021123a)) (q (w 0x25c29082c91092 0x28c2010c1410c9e 0x646ca8acd12f2 0x3160b3809a812f) (w 0x5063688b870da5 0x100a0b3c1cf13a1 0x6861fe860b0a26 0x21220d8cc3911fd))) (q (q (w 0x4c61442219266 0x3b6a111c3bf076e 0xefc1db8013006a 0x36c06f87188027) (w 0xb26175895c81b7 0x30da175ca7110b5 0x148c17f42ef994e 0x2a8469a42ff9112)) (q (w 0xec5ae4353879e 0x8462d88768763 0x113c5e0834c87cb 0x29f45e783c70696) (w 0x2eb21fec69702ba 0x13fa201c2e7094e 0x35ac26189290636 0x4b40bb80431de6)))) (q (q (q (w 0x129c17380fd1aa6 0x12564a18b0707d2 0x212227fcd3d14a5 0x335c1b241f583ea) (w 0x214c2548bac8a9f 0xac22a9c85105ce 0x3b5c4bd45578636 0x241c1f78bfc8b13)) (q (w 0x1a0c15845958636 0x17ae0c788488b8b 0x1422fcc2e71759 0xb9c549830714e2) (w 0x1e1c3e986108d3f 0x18c40ec826f034e 0xadc387817d0dbe 0x23dc655830706ce))) (q (q (w 0x1ac429e83431712 0x29c45a48697049e 0xb9c03f80a310ba 0x17e4253869f00a6) (w 0x1a14158426f9092 0xc1c28289290946 0xb9c17588f711a2 0x9bc021885d0d62)) (q (w 0x5a42fc84a70242 0x3cc2368b3284df 0x27840078547071a 0x282c42c45f9886e) (w 0x1bc03a85f90d43 0x20622fcc68b00a6 0x5a42fc86a104ce 0x135c4a182ea8bf3))))) (q (q (q (q (w 0x212413786b10bf2 0x106a137c55310a2 0x1b0434d821320aa 0x1cc41838a710d7a) (w 0x2e60be80b90806 0x282c29b81371739 0x27b458388fd0d3e 0x9457b8cdb0632)) (q (w 0x3e40b482e71526 0xc1c29b80508427 0x2bdc73487310946 0x10c53880f905ce) (w 0x100e109807f092a 0x100c03780b9001d 0x7740ed817d0426 0x14c2a9885104de))) (q (q (w 0x2e64288bd91092 0x20aa109c31914cd 0x5a47b5426f886e 0x214417380b90807) (w 0xdc466388188173 0x106e2a9884910aa 0x212440c816710b1 0x106e2a9826f0836)) (q (w 0x330a2fcc32318fd 0x1a7e40c885900d2 0xb9c20d870914a9 0x103a20dc0b910b6) (w 0xa8c2ab440f8e12 0x664398455785ce 0x1afe0b9809a8d4f 0x1cc40138b1f0409)))) (q (q (q (w 0x1afc0078a930426 0x14f476e8b4306ba 0x103c2ab831b0aa6 0x2e442d841b02e6) (w 0x2a4c201441b85ce 0x106c24a884e8807 0x100c007441b90a2 0xc6c42882e70836)) (q (w 0x2e605c885b0aae 0x27b41ac8eed0df1 0x71c1938cdb0926 0x84c0c680791d36) (w 0xb9c07980fd001e 0xeb2079c29d0d16 0x1be425186250c52 0x270c1e744038d16))) (q (q (w 0xfd429b840309a6 0x27b41a8808b0bee 0x11b429e84530632 0xd72045c00f1be2) (w 0xadc0c481e5064e 0x3c408838b0116 0x49c039807900f6 0x1acc27e82e701e6)) (q (w 0x22e29e8123053a 0x5cc0aa826f0a99 0x216c538808b01e7 0x160429e81230d66) (w 0x22e42880b90aa6 0x27bc45f89c91141 0x338c42a417391ee 0x5cc18382b684df))))))) (q (w 0x22c17382c90b82 0x14f405c812314e2 0xc1c6f042c98aa6 0x5ce53882e702e6) (w 0xa2c1648189031e 0x2e4045853d0246 0x18f8aa6 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,712789),(2,15504023735),(3,220453289377796),(5,92369178484873),(9,43985028710418),(12,12282265753),(16,139103321989175),(20,14228693133),(25,2398324451753150586902),(27,1026874047126118425),(28,16980287575),(36,15436669071),(38,9076694405056833142919),(39,609138438975003871658649239729),(40,139646366089276),(50,508929300431577105),(62,127006345191593),(65,10805051408),(69,140200685805654),(71,62126769430560),(75,8302025743848871223449),(76,51132458631176),(77,72543814110944277977768071),(78,68176633847892),(79,33852062992223840661471248),(80,549707644132965457773498335366),(84,1013428675763691673),(85,10773348921551653765124),(92,106114147622998),(94,53332622712849),(96,155037179535383),(98,8855446058464407855239),(99,69823915677937673894011027),(100,139652808810556),(101,128108608659496),(102,117661972496408),(106,56630687752217),(109,1751930493294796804),(112,132503634845841),(114,1787976884513071108),(115,139104395731113),(116,311994743623349231121865490508),(118,247720521641435143),(121,8855306438629621768284),(141,7859141721854479245445),(145,1008923427472744601),(151,7969822202790015082632),(155,1148555359436914863),(156,9445872500154771898583),(158,1035858153616736281),(159,609133602644441458769033109512),(160,77380587633869427754631340),(161,7674638251220450508936),(163,1107986675685073043),(164,9408708756992618053774),(166,67102983767830900373586054),(167,9408839372927153684625),(175,5192928284428313638700532328046624),(177,31133049948863736154619920),(179,8855468541823028633617),(185,5152296604065628096603856659521633),(199,8892199922377853739094),(208,4686036001306335371334),(213,2361457991251614965767),(215,314474553042884120498168602646),(216,309521886043722883689515171884),(218,1753300),(225,139103321989304),(226,4169419077551399444488),(227,106115489931397),(230,1035932929870848134),(234,6494042131851214160008),(239,77077544414117043620905126),(241,833265998501306502),(243,1067479018990174386),(250,8560118009300698333224),(251,869299194305052825),(252,1157494381789184064),(253,135252212392086),(254,572025879736623164),(262,279807697290302658488111005712),(264,4649043430118823223321),(265,106114483167365),(271,1135012672032932018),(272,125906699345960),(273,224855497146386),(276,15905955972),(279,572017632728195119),(281,572013781216280623),(283,67707742059752017964114073),(285,12819341489),(287,4169419075903608242180),(291,57430765657755208846180360),(293,131957436235919),(301,499956188252135446),(303,123617277034373528068292625),(308,1463717709329129476),(311,1026921878499590229),(315,995409879811727505),(316,68727664648261),(321,9445602264932588716177),(327,79171347292193),(333,279805279992169346329320284185),(334,1153061705292783776),(338,139103590301869),(341,8449626716386507595955),(342,9335137995816192155860),(355,4686036006255144214588),(358,855785096552431766),(362,1107989974287310998),(363,47832447131655),(367,77380661375799829842084023),(368,999905232430629017),(372,563012082607071317),(373,138552692973661),(375,968374537145385126),(376,33539064520726),(378,391859350760849433),(380,123159665344608),(381,138001394286764),(382,119859586490514),(383,631419243434591389436049096744),(384,1139536614974324909),(385,3542202753600629358668),(386,26391030841351),(391,9408924972660920164535),(392,2069055869455447472106862260289576),(394,1139516821147631763),(398,110621361578704934185582662),(401,106115691372716),(402,9076770979995400216723),(403,140200686117036),(404,8523265057949247488175),(405,1148541614467752086),(408,1148541613930717359),(411,140200551833772),(412,59380405968901),(414,828755250436816912),(419,123705863905296),(425,72846340952475784269037701),(426,77078245480485829779923105),(439,38388006958739093010702380),(443,309519165702374333741468598316),(444,161084157927433),(445,74357239914028594581651601),(447,9408839394920943370390),(462,463918594066161671),(463,454910296910757896),(466,139652339761278),(468,38387158345440414719606809),(472,3173159765939943784452),(473,563017030140862524),(476,807167736395668423811933470726),(482,9076811516241478590662),(483,224306412503116),(486,9408947489558740271319),(489,11953940565910712549380),(492,572017632728244265),(495,43985163067417),(496,1085494519158989007),(498,1139534415145738326),(499,1080995317242536077),(505,138554573168781),(508,8191291231262276173935),(510,4686035998007196393489),(515,51682885181459),(516,216195324652363781),(517,55530035027973),(519,1139543209829400736),(524,68727664549933),(526,9408807865323961450646),(531,69827377602630),(532,508960090381541455),(536,69827377717335),(537,508962287793840169),(542,9335178463332792803345),(543,2576175538527270028821526403686425),(548,123709689569425),(551,1842040971433844782),(553,131956429430928),(554,1071984270166769830),(556,8560320698775009116294),(561,14757823148216879308818),(563,123709756711065),(567,9335160511064878801074),(571,77078245480472634096861318),(572,69219305198682468769243342),(578,140203907473601),(579,56630687752233),(580,13429734148748914237484),(581,508963389251969103),(584,55616491349480604703580239),(587,126458401448087),(589,999917878962077846),(590,1031448573240705197),(591,123709488275652),(592,1157557610485874752),(599,9335083949871146320005),(604,123709488275639),(605,828731058497036380),(607,508963388110790697),(608,12953329760),(610,125907034955959),(611,1013423728363749521),(613,106114214731911),(614,1148541614736023735),(616,56630687965263),(618,1044961022799397037),(627,21104030014089462360109902238228889646),(628,563012083211083824),(636,9445881502405955821775),(639,9408979023552828678328),(640,633901470742785173434417152207),(641,33853944789819433645621292),(652,12913288357382778961998),(654,132506252222648),(655,9445746396066469290144),(663,8449613206687674122437),(669,306291020727807981406461720636283902107790),(677,53332153065504),(679,77380144655278989355974816),(681,106113140523094),(682,55531511914532),(683,139101174177939),(687,3800470679780029833225),(690,9445746397715736666272),(693,4697686021),(696,1085491218207924384),(700,88859811120687052333850660),(702,7969952775290217078844),(705,596759038729724023150615363766),(708,20771662165439751099645084773223088172),(710,143617669058218433890434039812),(711,72544257076034364935536773),(714,140204712763585),(717,572019282331312175),(720,103910358917145),(722,60480052191239),(724,8117526706987158806532),(726,1148550411634614491),(729,77078356133924276428005582),(731,125358822826131),(734,130304812507261),(738,15235252408),(743,69826572509271),(747,2576145821316349534419402820206596),(751,633902378027517761154866208951),(752,13429788191944442880044),(757,15369281576),(759,77078282337941882249027756),(764,968380035039068310),(766,633901471333153050184327233708),(775,56630687752214),(777,302088200883787143912926838834),(787,138551351550127),(789,5172623587974540044265836049186988),(790,38388006891180700352495676),(791,4888645092304779248445423617441966),(799,9445881516150320717996),(803,139103523487844),(807,1753173),(808,2072663),(809,53332018831392),(812,626470506366942359921186431165),(813,1085495068914647213),(828,999917878962077875),(835,1148553160078016699),(847,131951059345444),(848,1148524018590228592),(851,1031430430157643909),(853,851249056633888804),(854,9076816018191838306482),(855,1842018980529963033),(858,77380661375799826956157078),(866,69521425950599287018021011),(867,9076667379610442629286),(869,968380035508920452),(877,117661972824128),(883,16980386005),(884,8523395679932774555780),(885,9408852906269715611783),(886,9445746394417134674080),(887,1153061708313092311),(890,1153061708313116862),(891,1135032458745126981),(909,9408965512754617868478),(910,216055242866692),(911,218254266122244),(912,9445602263833211363488),(913,213858904293420),(914,222652312633348),(915,463918594938707993),(916,224851335888900),(917,139103657705574),(918,59380540940373),(919,69826572509222),(920,106115489890457),(921,69825901346903),(922,79169199546393),(923,77380144848943670346965168),(924,9445818463007429754929),(925,3252501),(926,9445746396616157954208),(927,69827377619015),(928,3350805),(929,1004420927289540672),(931,3252503),(932,74357719596926305678991495),(933,1153060608666992819),(934,123710025187532),(935,9408924967160610447532),(936,3219739),(938,3350811),(939,69827176570927),(942,1085497268072390852),(943,3318049),(944,3350817),(946,2400521),(947,3252517),(948,12349489213),(950,3350821),(951,1148555909729673388),(952,30830781623002576042795014),(953,3252519),(954,1134995625105686592),(955,1967621538818381207476031801409540),(956,562985690569449504),(957,216057927548972),(958,1787960941527588882),(959,217707194990636),(960,71939609662750368669941799),(961,222105241501740),(962,224854020571180),(965,1148557009174143191),(966,6241755206),(968,3350833),(969,213861052039244),(971,563017030409134125),(973,220458121805900),(974,77078097798384719323734061),(975,9445881522747390492836),(977,2751774725),(978,10805780496),(979,572019281995685929),(980,463909248217456662),(981,1153061708849963198),(982,14647165200672978731078),(983,2662693),(985,572024229395554336),(987,77078097870489597529219142),(988,3285319),(989,15053106176229332672544),(991,222657145061452),(992,314474553079804654985652396087),(993,217709342736460),(994,224307217989731),(995,216060880781411),(996,628947897750361596845895303334),(997,631421964366411451708906930366),(998,1130522268155822230),(999,1035923583082487951),(1000,26391030718471),(1002,1148550411231813822),(1003,69826572460111),(1005,4575224926977527496780),(1006,68726255132717),(1007,2029371555881054167044),(1010,3318111),(1011,864796144165077166),(1013,9408884439714182652111),(1014,3285359),(1015,17593863946245),(1016,1026921882056982665),(1017,8191327264448818110502),(1019,74357830281905344559308966),(1020,53332488495121),(1021,3800484196624749502471),(1022,314474552415622775944287592494),(1024,2535556246633323030260554022305796),(1026,1148557008301646014),(1027,76473413590753348012212412),(1028,140204578439352),(1031,12349374611),(1032,125906430795923),(1033,9408668240540568223894),(1034,563012082606809105),(1037,936832844864520327),(1046,3320796782121629925382),(1049,8191327264450965594153),(1071,972894629849538693),(1072,69825901371479),(1073,968375087236694166),(1074,1040455223477985412),(1075,1148550411634647175),(1076,1044961021927030917),(1077,70126147029229946415054908),(1078,1148541614467260563),(1079,9298023808193461969043),(1080,572025878931587117),(1126,15053106167432971141196),(1127,117661972742198),(1128,8523849822),(1130,563009333223923780),(1131,8523595859),(1132,106115490005145),(1133,1148550411634589889),(1134,4612122914325856264217),(1135,2535568621801959056138523656634372),(1136,1044962114592628775),(1137,69827176570983),(1138,68726255362056),(1139,1153061708313116883),(1140,53332153065480),(1141,4612240023311276949550),(1142,51682885427225),(1143,47833453879318),(1144,77380144848951916751347888),(1145,3136207726600731697158),(1146,140202162692249),(1147,69827377725500),(1148,10268893316),(1149,9076626847203997196296),(1150,12953575596),(1152,139103254085719),(1153,4649007398023202455628),(1154,1148557009375428796),(1155,140204712886465),(1156,1139543212379906212),(1158,17114325164),(1159,3136320313841294581764),(1160,1148519072331612310),(1161,4612194985665198825513),(1162,77075810226494035534020631),(1163,69827377872990),(1164,1108009217821393049),(1165,56631426146372),(1167,1010196855121254340687550840876),(1168,8523849838),(1169,1153061709319864508),(1170,1148557009375502524),(1171,549710667369788644338594611334),(1172,16577429688),(1173,2089330851418863430236513182613508),(1174,106115355779241),(1175,106115288473640),(1176,1319623416538112078),(1178,9445872508951536042172),(1179,3320765255823988736044),(1180,563005484463267876),(1181,9408979023553701093565),(1182,12617973907),(1183,71334445664062866655125668),(1184,9445881489759491457177),(1185,120960709206169),(1186,250093509938992619872183500836),(1187,224855832338438),(1189,130306959990909),(1190,77078356160951921304854741),(1192,101715093667880),(1193,5192928280801130306443336580513799),(1194,105015844151461),(1195,7010591510958125162646),(1196,9297843613625530097688),(1197,14429986999),(1199,56631627382820),(1200,309512213788597724866498904108),(1201,123709488152729),(1202,126457864577158),(1203,51682885623830),(1204,1153027620096778393),(1205,9335137992517187469517),(1206,77681158625073230318280840),(1207,1148557008301629628),(1208,9445881507353825247385),(1209,69826572509278),(1210,68727060734029),(1211,631416522429119541329473060934),(1212,100615582834820),(1215,436895898266837017),(1216,74357129228998971589320742),(1217,33854018585810625662386222),(1218,8523595827),(1219,69825297047590),(1220,77380661434359820211380431),(1222,571990141984759834),(1223,563012081197359145),(1224,76171182117838041390874820),(1225,16980091054),(1226,9408924972111030304961),(1227,117112082825309),(1228,9445881518898026217662),(1229,563012082606768164),(1230,9445818456958974992544),(1231,9335097462319832735908),(1232,130300651741276),(1233,4612194980717128228932),(1234,135252279746710),(1235,13221855373),(1236,1148536114761842854),(1237,67626475364429),(1238,69827377856604),(1239,72846562326921515114274992),(1240,77380144848943670346776751),(1241,1026926273861558336),(1242,8855464076159572877366),(1243,62128917282848),(1244,633898146676441616215547707565),(1245,9445818464106941382829),(1246,140204578291884),(1247,563017031214440493),(1248,1148541614803255489),(1250,83015275585544),(1251,1035927981531652233),(1252,55531511914578),(1253,9408947481311798935702),(1254,38487470710809),(1255,1010196855121213808290904506412),(1257,12416393256),(1258,14295203927),(1259,43985028718597),(1260,74355948497810652302508182),(1261,62128917061649),(1262,103366442541220),(1263,1148557008368713911),(1264,62128917102600),(1265,508960088904769561),(1266,222656809082886),(1267,62128917102660),(1268,60480052191270),(1269,67627213692996),(1270,12953559214),(1271,68725651431484),(1272,563000536661000252),(1273,55531042111558),(1274,12349489325),(1275,12617809971),(1276,77380661402831324217827543),(1277,105559626096665),(1278,77380661380305078804144288),(1279,1148553160883396798),(1280,122606351818844),(1281,30238717452295),(1282,9408979023553499766974),(1283,572025879736918108),(1284,8560320698775009263749),(1285,1148550409083945113),(1286,125907034955960),(1287,563017031214735452),(1288,1148555359906676919),(1289,9224480046622218576019),(1290,1148553160883421371),(1291,3006815),(1292,378324911237775366),(1293,508960090381574231),(1294,594278926303732231058777817224),(1295,123708950913159),(1296,132506655170733),(1297,999917329071923353),(1298,9408924972110761935031),(1299,118761685950660),(1300,67625804152854),(1301,9445818464106941358256),(1302,26391030841369),(1303,7969952810475394572389),(1305,9445881489759491326097),(1306,118759605084305),(1307,1153060605177241773),(1308,8892267488468502978696),(1309,572024230469492830),(1310,563012082338611285),(1311,42540468473835795647250372998357844112),(1312,8523409190731657134287),(1313,609136323133165821067845468208),(1314,8523368657784918974599),(1315,9408965501208202059959),(1316,563012082607030340),(1317,1031448570488528965),(1319,314466089934835922396606816260),(1320,12617973797),(1321,9408979020254293795000),(1323,463922444504588329),(1324,968389382498730167),(1325,121508518387858),(1326,572019281996062758),(1327,77380661380305078736838828),(1328,132506252222647),(1329,67627347927110),(1330,990910679572848774),(1332,9445746394417134698656),(1334,563017031214735420),(1335,9076870067985173766183),(1336,116556621946973),(1337,563012082606833700),(1338,954832948380311612),(1340,77380661330747888502112416),(1341,140750441873553),(1342,563003284902903825),(1343,16845865144),(1344,139103255052384),(1345,2072790),(1346,1153054008711504032),(1347,12617810067),(1348,572025879736737840),(1349,463918595072901142),(1350,109408319979558),(1351,140200686051463),(1352,9076811516241478590614),(1353,103366442164357),(1354,9445872513900143747260),(1355,56630687973398),(1356,9076843046387410083975),(1358,9372080965826292457557),(1359,14966317181),(1361,1130531065322324095),(1362,124807187726500),(1363,15235219620),(1364,53332421566486),(1365,1148544913069760644),(1366,8892371100950437871782),(1367,43985028849681),(1368,247722171512832004),(1369,62129655119889),(1370,8523224525002509566087),(1371,563003834994483255),(1372,60480052453414),(1373,9445881510652964102334),(1374,125906430869637),(1375,9076874545743393079471),(1376,9445881522745175900343),(1377,1107986675685253270),(1378,864760401983094808),(1379,972895730905170073),(1380,68725986926624),(1381,828731058497036373),(1383,8892262976621531725960),(1384,851249055560015940),(1385,572024230469533743),(1386,990910679573004421),(1387,62871669612198455084646532),(1388,1139540462862303355),(1389,4169428067157797052452),(1390,140200686051478),(1391,103912238178389),(1392,77379554490087315307290784),(1394,1085494519158907076),(1395,1080947483116970008),(1396,38387933104204405648506956),(1397,1148541614467588280),(1398,9445746394409080692769),(1399,1139543212245393585),(1400,463901000940683289),(1401,1148550411634647238),(1403,16577396900),(1404,77380661402831873436532908),(1405,17114259609),(1406,9445881516150925017260),(1407,609133602644441458769637146649),(1408,1130533264211607716),(1409,9445881518899099713708),(1410,125355601207437),(1411,118211795779737),(1412,609131486839271778474338287641),(1413,12282306693),(1414,77380144799411771899838671),(1415,117112149426308),(1416,8302007727800624390277),(1418,120960574963781),(1419,633901773564598933445542281343),(1420,103365099315222),(1421,508960090381361177),(1422,6493974569610130817105),(1424,12483657775),(1425,3136320334185749331972),(1426,62128917086216),(1427,37783101318059662709833774),(1428,508960090381459488),(1429,846777891794157653),(1430,311994743623349224523654709292),(1431,563003285842878544),(1432,77380144799408472895103136),(1434,77682855991259633280303281),(1435,558508482442772561),(1436,9076811514592278274198),(1437,80274080784516),(1438,37783101241479225107726340),(1439,558479892791279660),(1440,12617998520),(1441,106115355779217),(1442,1080994216388599997),(1443,314474553079813667132507897902),(1444,69822679752751),(1445,4685981958111746252841),(1446,62129655373872),(1447,8523620443),(1448,1837530776884428881),(1449,6936223496085327585305),(1450,77077913376038260135559344),(1451,288263915149049900),(1452,4612172457768974139436),(1453,1148555360443424943),(1454,3173083187703512612868),(1455,120960709206212),(1456,33853944789827131569438764),(1457,563003285440143392),(1458,118207634522244),(1459,22542136057878),(1460,35735805804561),(1461,9445881518900375117996),(1462,9408979015305484943553),(1463,508942496047636512),(1464,9408924972660920205351),(1465,1040453574210543748),(1466,4685981958108659130390),(1467,7858736364898371633231),(1468,30239925477401),(1469,314474553042870632792453718086),(1470,37480722248671019093557292),(1471,27808430148951558582378502),(1472,15089819488501457166344),(1473,33853944789827131770781740),(1474,15089819488502061203481),(1476,68725651152941),(1477,1148557009375387838),(1478,5838921747),(1479,3691192339),(1480,1031448024223228109),(1481,141304224686144),(1482,106115490046130),(1483,30226466282644251840389124),(1484,53332421550148),(1485,572010485097603104),(1486,5172633493308612027649046307143830),(1487,1153061709319692478),(1488,9445818456958974992577),(1489,9445881522749269713084),(1490,2555863417153749640113457493278761),(1491,106115690905654),(1492,72845455315073572302602373),(1493,1031430429889413293),(1495,1148540514956067020),(1496,33854018585804027250196524),(1497,463924642386993193),(1498,140204712845505),(1499,463926291654434857),(1500,1026918033095172228),(1501,125906363555973),(1502,4575211414528975290444),(1504,69827176046639),(1505,9408771827179080302737),(1506,15089684372816524361732),(1507,74356280539203979342659716),(1508,454910296977645593),(1509,31132976062808249782820889),(1510,1148550411030372535),(1512,1035927981732978822),(1513,9408924951217557602464),(1514,869298094457880736),(1515,1107991623957405846),(1516,14429986870),(1517,69827176439887),(1519,999917328870719671),(1520,16980090944),(1521,218254735982601),(1522,68725651284027),(1523,14905216937577322717223),(1524,968374535333232772),(1525,563012082607079492),(1527,572025879736918076),(1528,53330676416537),(1529,9076798001594171441305),(1530,1148518521837396118),(1531,4612194980717128228900),(1532,9408965508355497582782),(1533,1085491219885859022),(1535,801732003204415542),(1536,999917878961954969),(1537,631425591586592153365460287678),(1538,33853465129440271045066768),(1539,101166076141600),(1540,633902378359595188228338614447),(1541,309510702373046261654355296300),(1542,9408974517205159870566),(1543,37480832969667857997201445),(1544,9408924972111030304974),(1545,1247550429136035916),(1546,563009883046682656),(1547,59380406648917),(1549,563009333827764284),(1550,9408965510005369061569),(1551,1040432131183337622),(1552,59380406231045),(1553,7084297404314439647286),(1555,56629546901545),(1557,3959873574),(1558,68726255427661),(1559,46180696375300),(1560,9408979020804720935127),(1561,77078356178959722744570049),(1562,31133160660866022603169801),(1564,68726725025851),(1565,12616884261),(1566,9408979014206107541697),(1567,118209782145156),(1568,9408924972110560370878),(1569,84030527453301166380867602),(1570,9408979020803647135934),(1571,139104261480615),(1572,12684107808),(1573,563003286044188704),(1574,508960088569225241),(1575,972861642219069573),(1576,62129655373895),(1577,1153061708849963191),(1578,56631426277455),(1579,7084351460706658254912),(1580,12953559164),(1581,16980123831),(1582,1153061709319692471),(1583,77379185420048368298098742),(1584,7969952812678646071449),(1585,46181031919620),(1586,572024230469304367),(1587,9076798001593970114713),(1588,549472143847907354),(1589,59380540940356),(1590,454889953395154949),(1591,563017031214538760),(1592,1139529467276443854),(1593,8523595835),(1594,55531578957860),(1595,1148557009375387855),(1596,572024229395554372),(1597,53330877554705),(1598,8275532637153315603952261388664876),(1600,12027736550504988786756),(1601,9076798002144061317270),(1602,55531042119757),(1603,8523726907),(1604,1135030266232520901),(1605,9298167939327409692882),(1606,9408979023553701355741),(1607,53332488609860),(1608,508962289739964421),(1609,68723839295520),(1610,1819489987478298665),(1611,77078097834468499038855321),(1612,140204713058477),(1613,9445602263833748308143),(1614,609134207365628273693404889238),(1615,53331011772433),(1616,1148557009375445175),(1617,37783101318042068376133636),(1618,50583642480708),(1619,12819292332),(1620,1139540462862303419),(1621,69825498677327),(1622,9408947495606255362220),(1623,636374026570292702559656312968),(1624,3505268729757827711052),(1625,9408924967162288283820),(1626,1026939476592181380),(1627,1148557009375445207),(1628,138553499295951),(1629,9445872508951535780027),(1630,1837521980522930254),(1631,9445872513900143394990),(1632,13221568582),(1634,633902378211985201893505482950),(1636,1824027674583752780),(1637,1783495277937418316),(1638,4686035997458246058060),(1639,14967038156),(1640,140202162454711),(1641,563012082606932016),(1642,69827377618952),(1643,132504104681649),(1644,968375087236694163),(1645,16845832356),(1646,9076798001593969721415),(1648,70126220933327874010955926),(1650,9445687834975513772048),(1651,125901665017873),(1652,609136625549358428175966994566),(1653,1148557008569901247),(1654,609138438938087785239549386760),(1655,1139543212245393572),(1656,9297717512285738139702),(1657,62126769381408),(1658,8523395679932775022742),(1659,6493974569610130817159),(1660,8523219974117707292697),(1661,53331616104480),(1662,55529901105197),(1663,463926291318824992),(1664,68726255534157),(1665,4362444832),(1666,38387896210713509450334284),(1667,53327991848977),(1668,463924644199129120),(1669,1031445275377049733),(1670,19647295319239636342218774),(1671,9445881522749001416924),(1672,7674638256168252850309),(1673,131945757745184),(1674,216195324518277127),(1675,62870636653088118829883534),(1676,5172623582532897679568312717508646),(1677,131407076188294),(1678,1013431426489106636),(1679,9076798001593970188423),(1680,1148524020133732484),(1681,53332622385169),(1682,12349374515),(1683,1026939476591665284),(1684,18611443501404090506708285361907638296),(1685,126447528517671),(1686,9445872513900143747292),(1687,563012082606833724),(1688,563012082606972988),(1689,55531042029576),(1691,74356907728502485467472007),(1692,9335043396577402855492),(1693,16980295893),(1695,62128917299232),(1696,71636529450414700315607172),(1697,62129789476909),(1698,84122774061188),(1699,8855513613009849483408),(1700,62129789829217),(1701,62129789829199),(1702,53332018831430),(1703,56630687957060),(1704,2576143351179480430227712962314284),(1705,972878685320454279),(1706,1044961020786180260),(1707,1026921882056982660),(1708,56628540219439),(1709,8191286718314249928849),(1710,120960977641668),(1711,103912372674652),(1712,1085495068914892973),(1713,62128917299292),(1714,1085497268072390820),(1715,69827377815599),(1716,12282159236),(1718,609136019573626447386241253544),(1719,1148557008704118973),(1720,572019281391935567),(1721,14905541237436383182892),(1722,4686036006804833083457),(1723,109408185655304),(1724,77380661294714143680905388),(1725,7121298999747664085137),(1726,62126970576913),(1728,563000535318634528),(1730,9224480049372071608498),(1732,108314513309830),(1733,8117526774614171517062),(1735,9445881516150320775343),(1740,9335137992517187502225),(1741,125906699305093),(1743,9445881521099398504670),(1744,441397847553171511),(1747,9194487876),(1750,972883633726759062),(1752,633902378470275650470700359870),(1754,1153061708313141438),(1760,9076770979996205965462),(1762,118761551708365),(1763,9408879927867479834831),(1764,35736879628305),(1766,9076798002144061571207),(1768,9076838537839242788999),(1769,9335137996365948010660),(1771,4685981958111276490793),(1772,69827377766487),(1773,9408852905719624155286),(1776,7121289990348714901657),(1779,1130525566757953671),(1780,69827377897575),(1785,77380661308244735987212496),(1790,972865490711134217),(1792,62129789476881),(1793,1135039063399170237),(1794,9076798003793396162695),(1795,508967236401635369),(1797,128108541542441),(1798,972895727750684808),(1799,609136020754362200886062203014),(1800,62127776063527),(1803,1108005919353659542),(1804,626473225859204676597299257377),(1805,1148518522240155798),(1806,9335137994716412084412),(1807,7932955736241568268438),(1813,7969880750134456926341),(1815,12349530276),(1816,30829748465705265861550086),(1820,15369429161),(1821,103366643876004),(1823,968379483134885942),(1824,8523251547150365376678),(1825,391835709717291015),(1831,563003285440069692),(1832,103911432658985),(1833,117108324352147),(1836,9408884439714383716527),(1837,9408924968811555397777),(1838,8302034750497363517593),(1840,140204713058519),(1841,72846562344937562689806512),(1842,631424986976139899957829845014),(1843,1139534415213011097),(1844,14161477796),(1845,1148541612991152281),(1846,1139538264443338925),(1847,123709488038041),(1848,508942494772543513),(1852,9445881522749001474273),(1853,631423777755100336306609701014),(1855,508963389520404559),(1859,6789163015433339715719),(1861,4169428084752130580505),(1862,138003474981060),(1863,945858738031607955),(1865,307043285955912527111399260236),(1869,7969862727490080022661),(1872,139103322169557),(1873,9445881518899099844731),(1875,463893304023654407),(1876,9408979023553500029150),(1879,56630687506451),(1881,33539064520742),(1882,38085258954455229361668140),(1883,761192459464155268),(1887,83569393803297),(1890,139103322218702),(1894,8855473044871222468647),(1896,4649011904371877331020),(1899,563017029335531597),(1905,8301994206005149507720),(1906,563017029805154349),(1908,10256777044790389964818),(1911,972894629849800851),(1912,999917878961823879),(1913,999917878961578119),(1916,69826370789398),(1917,38386900045993434027507756),(1919,124809335447748),(1921,1080990362929848399),(1922,30829305680793252013326340),(1926,17531416839961858464342022),(1927,62129789739056),(1928,53332153065540),(1930,9445872508951536099516),(1931,495452587550908438),(1932,1842034374364053553),(1935,1107986125392388246),(1936,14161494171),(1937,3542193746401240399948),(1938,572024230469533775),(1940,572010484829167641),(1941,13195683086340),(1943,13503521126143398363185),(1948,1148550411634647206),(1949,7969952809929598566553),(1950,9076870068535266394247),(1951,463926292795285545),(1953,463901001410486280),(1956,1071984270166507591),(1958,3210048751038498021398),(1961,14631419981),(1965,572010484828921881),(1967,47833453879321),(1969,27204041026120537960660996),(1971,160531650773029),(1972,55531914371117),(1973,968375085693083784),(1974,25993934493259411985842180),(1977,68726725238869),(1978,135802304004260),(1979,122604069773350),(1980,26391030824985),(1981,572013783363805225),(1983,126457663250599),(1984,69827377856572),(1989,17531453733450004876681220),(1991,828731057691697237),(1993,14647174208971610841094),(1994,277317913642401565425711497232),(1995,572024229798355023),(1996,46184119066630),(1998,68725584339012),(1999,68726255476821),(2001,139103053717710),(2002,454917444138770437),(2003,1148557008704340161),(2005,53331481591816),(2006,454917444944371744),(2007,2271751207637107473953484406128649),(2008,572025879736983633),(2009,29017540436006924584230928),(2010,563017030879060045),(2011,572019280452378672),(2012,43985028849689),(2014,62126769537065),(2016,68726725271643),(2020,1107989974220087446),(2022,68727060570157),(2025,30829748429675369062522886),(2027,6375989316),(2028,13221224527),(2030,69826572509254),(2031,35737282355232),(2032,69826572509243),(2033,8523409194030192042134),(2034,1157564208629399648),(2036,68915560921586091460599958),(2041,240189082819664412155060797484),(2044,508950742452011053),(2045,414377900465774601),(2046,53330676359185),(2047,1736791),(2049,39034273587204),(2050,9445881521099398504638),(2051,8191286718314249896081),(2052,38085775490320789081276492),(2053,140204712927415),(2054,37936372719621),(2057,14499388562457818710020),(2059,62568921720526574835605640),(2060,123616465476733266517180420),(2061,52232909922372),(2063,62127776047141),(2065,572025877991931983),(2070,1148550411634614455),(2071,8560329651539981819929),(2072,9445881522749001294017),(2075,82471828324406),(2076,68725584339004),(2077,119860794851527),(2081,1031444175731146949),(2085,53330676514841),(2089,74356059178275094828253334),(2090,3221561349),(2091,88512363937800),(2098,132506252427473),(2101,7305658333200229924999),(2103,7674732831760427630725),(2104,1000293939306824141793743487026),(2106,68916446482411162749247630),(2110,69825095983126),(2111,563000536124137532),(2115,68726725247027),(2121,495452588557656105),(2126,56631157809239),(2133,508966136890007593),(2135,463918594066292761)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2749055 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2e40c780e710b5 0x1cc40c4817281cf 0x204429e81230516 0xc640b9418f85ce) (w 0xa2c1738811031e 0x3c42d853d0246 0x1e403985530116 0x5a420780b901ce)) (q (w 0x3f474340e785ce 0xc6c17381c7001e 0x48c17581738aae 0x3cc0c7c1690a7a) (w 0xc4c4b4417382e6 0x14f40b9870f125a 0xb9c0798366838f 0x3cc183805081e7))) (q (q (w 0x14f4387818f038e 0x22c073817310b6 0x1462a988510172 0x1522045c0ff1e3d) (w 0x354a05cc6531206 0x120c00780e7895a 0x10c2dc88b081e7 0x49c79f85ff033a)) (q (w 0x3c07a8921057a 0x21746ec8879115e 0x171449482950546 0x6541098bd500a2) (w 0x37840c4884902d2 0xe442d873105ce 0x5a45dc80f311b2 0x3ce39882e700a2)))) (q (q (q (w 0x1442418123046d 0x3c01c80e682e7 0xd841508cd70e1e 0x65450682b11bc2) (w 0x120c173816901e6 0x24f40b9873100a2 0x3ffc02840e785ce 0xe45a08b3481e7)) (q (w 0x37840988361095a 0x39c1098a9311fa 0xb9c028848302d2 0x227417584ba81cf) (w 0x282a0c7c8971132 0x33ac50241c782d2 0xbc42c6421394a6 0x1af435c8215136a))) (q (q (w 0x362c333846109ae 0x1a9c001818f1cca 0x36407a800f0022 0x1a14028813b0292) (w 0x84c42d82a3053e 0x212453f89290e36 0xa4c11e822d049e 0x71c7358173042e)) (q (w 0xa8417387311af6 0x3d619981f711b2 0x7dc6bd82171a8d 0x39ac17381730666) (w 0x71c46c82a10e62 0x12ac63040f581ea 0x3a0a4c16901e6 0x5ce6a981310046))))) (q (q (q (q (w 0x39e07a814901cd 0x339207ac2e71469 0x3d425580a30006 0x1fa07ac05105ce) (w 0x3b8c255885f1aa6 0x1fe0da817705ce 0x3d6028848301ea 0x1fe028848300fd)) (q (w 0x15440a8812112d9 0xb9c51a80930aba 0x39c4f6835102ee 0x3ada03fc0f500fe) (w 0x3b8c2558eef10be 0x14424181b505ce 0xb9c4a0407f80fe 0x39c1898cd701eb))) (q (q (w 0x5f434f88488243 0x2d0c0908357147e 0x3d41738313125a 0x3d60738319064e) (w 0x216c0288dd910b9 0x1f0435e41218636 0x21e434b8f810b9a 0xc1c0288121116e)) (q (w 0x1fc07a831b10b6 0x23f42a740f581ce 0xc4c18c82e710b2 0x3d60b480f501ce) (w 0x1fc183812314e9 0x486073831b10b6 0x295c48b84911305 0x136c42589ed045a)))) (q (q (q (w 0x4844248d5f09c6 0x216c173870f0c62 0x3d41ad807f0636 0x14428686d901ce) (w 0x36b474d8d448243 0x132c07380f506b6 0x1442418123095a 0x10a4475412380fe)) (q (w 0x33a20a4c6bd0d82 0x20641c688570136 0xda455783b71a9e 0x212457b8e6908fe) (w 0x11fc2679042831f 0x11a47298bc302a2 0x24c04d845901de 0x5f44cd869f10aa))) (q (q (w 0x265a0c7c849031e 0x71e2c58199161e 0x2d6c38d82ab079d 0x26c0e38cdb0566) (w 0x59c34486251032 0x10dc0c785c90b8e 0x8b4424814909ae 0x161c6ab409b860e)) (q (w 0x1a0c77f8aa70056 0x1c0c0a484d70136 0xc1c173885d0d42 0xd6403f831b10b6) (w 0x48c07a835b06a2 0x27b411680510242 0x1fc42980e701e6 0x36455f8e648057)))))) (q (q (q (q (q (w 0x217434a8add0d1a 0xa7c47b89ef0d7a 0xe543d687c280ff 0x21644cd848b086e) (w 0x1fc27184db10ae 0xc641918471060e 0x216c028801902fa 0x3cc4f683290636)) (q (w 0xac14f82e701ce 0x3d628282e08137 0x2eec6908de9116d 0x5f4183899b115e) (w 0x27b419488b10032 0x22cc015829f05ce 0x39c18d885b0136 0x2a3c08e8a648137))) (q (q (w 0x218442e90371416 0x214c03f84d710ae 0xc1c02883430136 0x6415c831b10b6) (w 0x27b419483190646 0xa7c17380e701e6 0xa7453c407f8056 0x46c771409b8e0a)) (q (w 0x3c407d800f05ce 0xaa078c07f0056 0x255c7f440f381ee 0x5dc14f82e701e6) (w 0xc6403f832313da 0x28ea079c02b01ce 0xac0798e3901ea 0x39c18d885b0d2e)))) (q (q (q (w 0x12ac078812a81e7 0x3c603f817705ce 0x226c44e80f31141 0x15c4194809b01e2) (w 0x1fc0bb800313da 0x144073802b053e 0x1cc424402b85ce 0x1ce0f8884880a3)) (q (w 0x307203fc3b503b5 0x26e29987eb0cf6 0x3d32073c53711b5 0x16bc2d8838d033a) (w 0xe345b840f181c6 0x3ce0718f5f0586 0x8aa07ac0ff17e9 0x10145d840fb850a))) (q (q (w 0x2614090c6df023b 0xf5c57441238cd2 0x166c70886df17e2 0xffc01e8f0d04aa) (w 0x59e2728ccc8293 0x2bec75f417789ba 0xac43138d6c831f 0x2bec41841c7853e)) (q (w 0x7de04987ce83e3 0x14ac19f81511f92 0xa7c15c873517fe 0x7c434686d902aa) (w 0x84e0f8815b10a6 0x92c6888b0b0521 0x2c0c50a87010ab2 0x8ae295868d040a))))) (q (q (q (q (w 0x13b41e7813b1ab5 0x8de10081b509e6 0x53e1018a5b029d 0x14ac0a782370455) (w 0x2a5a0a7c00f067e 0x6d458588490b52 0x21440078011029e 0x215c08581070202)) (q (w 0x84c06c88530e6a 0x5541a181f102b6 0x84e11a8a2c829f 0x30e44898b4d1d6a) (w 0x21642e682650f3a 0x1a3436c885510b6 0x14ac51280050b32 0xcfc03e88492016))) (q (q (w 0x214a03ec831029e 0x2bec03e822b9d7e 0x5f4653824680fb 0x8de14f8e2f13ea) (w 0x2a425584a90369 0x2122054c85305ba 0x57415c833d046e 0x2a40aa812700a6)) (q (w 0x2772054c2dd01ee 0xf3c04480b312aa 0x3417e814b0a52 0x24419a8ca7020e) (w 0x3dd410b8d16846f 0xf2c56b804105a6 0x41c004829f046e 0x52210bc091194e)))) (q (q (q (w 0x1cbc3718c871c0e 0x216430085cf1fba 0x2ca0a4c421089a 0x52410b8219044a) (w 0x1cd442e88570122 0x81c11581550572 0xa7c55a807d194e 0x2a441880a9020e)) (q (w 0x215c3998850842f 0x11c0a8850510ba 0x85c16a82cd0d26 0x55414f8107156a) (w 0x5f47bc410780fa 0xd0c0e781c715ee 0x2c2c00742178d62 0x3a3c19042258202))) (q (q (w 0x2c2c4fa8929001e 0xa7c11282d50cee 0x72c3138928844b 0x85a11bc2d5059a) (w 0x2c142268143049e 0x21640e38af70fe2 0x4040078de9157a 0x212414f8857046e)) (q (w 0x4061a186b1044a 0xac41838bef058d 0x4042cc800510aa 0x41c054822b053e) (w 0x40603e885d0e6a 0x2a0c349810b05a9 0x1f9a080c10110b6 0x40419d8343053e))))))) (q (q (q (q (q (q (w 0x215a080c0a91062 0x215400281079bd2 0x1f442e884f1aea 0x23dc81c81668287) (w 0xf0c28a41678906 0x183430581b10a06 0x35cc36f88d10fca 0x1a5c0b383090616)) (q (w 0x33c3be41678906 0x183422d877f0ce2 0x1a5c18486df199a 0x1b8462a8d048363) (w 0x30b43cb81b12072 0x120c34b81670ade 0x1421f885482cf 0x213c0a1816710ae))) (q (q (w 0x212415c84830972 0x21741158ebf05b6 0x50e054810100fa 0xd143fe82130dbd) (w 0x239446885130c5a 0x21240018ebf00d6 0x215c002885505b6 0x2a4080814310a2)) (q (w 0x59e03e885d0d2e 0x6c62ec827918d5 0x183430587fd0c59 0x109c34b86df11a2) (w 0x21440018167072a 0x1f442e8ebf0286 0x7dc0a841438152 0x329a0b3c10b1c3e)))) (q (q (q (w 0xb6c2928167054a 0x2c05741c7853e 0x14ec0a5821b05fa 0x238a005c525012a) (w 0x366436a88590d2a 0x2c1e784f70bea 0x5240e3857508de 0x329c19a8993040e)) (q (w 0xae42cc81670676 0x1cd416d8155053e 0x2a0c292810b0d26 0x2174115814310b6) (w 0x2be054810100fa 0x366436a85c91545 0x52629284f70bea 0x17240358d7719c1))) (q (q (w 0x2a0c29288491b32 0x110c005416790aa 0x5240b384ef079e 0x42c6538335058a) (w 0x2e54184b9109e 0x3b146cc8e7110b1 0x2c70f84c7033a 0x215c0028c1f1326)) (q (w 0x2a0c0858525015e 0x1cd442e814310b6 0x212403e8155053e 0x2a4080822b05b6) (w 0x26b2005c0a91062 0x10842b384d71f62 0x36c4491407d82aa 0xcdc48286fb1942))))) (q (q (q (q (w 0x1a8c5d140a98d1a 0x21dc01c88ce815f 0x50e5f183bc8203 0x37ca0a4c38d184d) (w 0xc1c15a41678e02 0x3e44e541c79c9e 0xac41841f78d16 0x85e15483148427)) (q (w 0x27210dc68d18a5 0x1a2c4fc409d8006 0x46e08f811a844b 0xf3208fc6891311) (w 0x1a8c61942378d16 0x91e14f86c6847b 0x297a148c46d0d89 0x1a2c64b42938e02))) (q (q (w 0xaa63458b6a853b 0x8ba155c6fd1cf1 0x18245a3422f8462 0xb2633b87b6858b) (w 0x196216ac35b12d9 0xe6c0d042e18d9a 0xb9e2b787fa8343 0x19fc4fa82fb14fd)) (q (w 0x9f613e884885f7 0x212213fc27f1091 0x62442442818502 0x9c613888488313) (w 0x2122144c2891091 0x1704424428b8516 0xc562df88488627 0x2122172c2e51091)))) (q (q (q (w 0x9d4424428d851a 0x9ce139884884eb 0x21220f2c1e51091 0x1e4424407b80f6) (w 0x1de03b884880f3 0x2122038c0711091 0xb8c424418d831a 0xb6e16d884885c7)) (q (w 0x21220dbc1b71091 0x6ec42441b98372 0x7060e088488377 0x21220dfc1bf1091) (w 0x644424418b8316 0x7a60f488488323 0x21220f0c1e11091 0x7b442441bd837a))) (q (q (w 0x7ae0f5884883db 0x21220f9c1f31091 0x73c0e441ef83de 0x72e0e781ca8393) (w 0xbb20cdc1cf0335 0x73c2e442ed839e 0xc9e0e785c68647 0xd2a040c1cf0101)) (q (w 0x34a20e7c34d1a1a 0x13145eb4329852e 0xcee29b837e866b 0x72219ec5eb0b25) (w 0xb7415843518482 0xc4c19e4357853e 0x34c609801286b3 0x3e7c4e48183017e)))))) (q (q (q (q (q (w 0x30b427083710aaa 0x27e5e0809e817f 0xb0c14b82350245 0xb9c40040d3857e) (w 0x117c80c880c8247 0x3abc1ca80e9063a 0x1b7c3cb80d285cf 0x55454240d38d2e)) (q (w 0x1a3416c870311f6 0x9fc03b80b6863b 0x72418a435b810a 0x185c33d85af0b72) (w 0x18943e543679b3e 0xc4c32e438b8682 0xd7e172835e8737 0x143c29f8c65126d))) (q (q (w 0x8121e1c69709c6 0x319a1e5c28104ea 0x2e740a8867d0092 0x180c6a543cd8a6e) (w 0x1bd43b786f287eb 0x14f43ba873c8807 0x211401c8838881f 0x10fe62d88348837)) (q (w 0x11b64578d2f1165 0x72a237cdfd03b5 0x5f435544919de2 0x15602a81da8927) (w 0x87c31381cb059d 0xb7414f83571a6e 0x6224ac02b0d1a 0xa2c4a044c5831a)))) (q (q (q (w 0x2822263c92f0e06 0x64606585730322 0x289a265c32d0d95 0xe1458344cf870a) (w 0x13be11a8fd289a7 0x13ce0d38f771065 0x289a27bc18d056d 0x17ac15944fd804a)) (q (w 0x14364e985b70546 0x1ca299c9011169 0x7d229dc1f517a2 0xf54768453f8502) (w 0x153e2f58e2e87ab 0x7ca2a8c1fd058d 0x12322a9c1bf062a 0x3a2abc48f07fe))) (q (q (w 0x1e40f48559901e 0x195c378455d80a2 0x30ac64a45818c96 0x162e1ee85028b0f) (w 0x5863bd875902c1 0xb7414f876916dd 0xc240b045a98016 0x16de0388cf682c3)) (q (w 0x16fe167823b03d9 0x22dc44480e71161 0x2ed454040e79166 0x171620687368b83) (w 0x24ea2e3c8f10945 0x6dc12345c98d16 0x30222e7c31913da 0x2bc367899307c6))))) (q (q (q (q (w 0x21321f1c6a30bd2 0x303a2e4c9250b92 0x15bc396895f1236 0x17d615c8c5e8bd3) (w 0x104102818903e9 0x1bbc1e740418372 0x180e17282b68bef 0x17142e346278636)) (q (w 0xc540dd87f68b8b 0x18a618d86d08b8f 0x2db2316c68b2061 0x69c4f4464b823e) (w 0x19662908b0c8caf 0x22140108c5b10e9 0x47c7628d0e8cef 0x374a08fc5230d16))) (q (q (w 0xc4c2f582e11e2a 0x178c002858285c3 0x140622085008d3f 0x165e18985eb0b2d) (w 0x1a2c29186eb1c1d 0xef426882e68d43 0xe542af8d010816 0x26ec2f742e78ade)) (q (w 0x159a205c61716aa 0x5e451944d187d2 0x5e60bc82828abf 0x17cc0cb83831601) (w 0xcc417d8354832f 0xf14350841515c2 0x148c3458465094a 0x1bd420a86a085f7)))) (q (q (q (w 0x148c23284a5078a 0x11ec6e28d1c8663 0x3644738dda86ab 0x195c161838d0bfe) (w 0xe0e29181a7184e 0x376a020c04103d9 0x1a241b385b90096 0x367c33d861711ce)) (q (w 0x17b432f43678a46 0xd9c1d083cf088e 0x4340268dda86cf 0x18bc7058197001e) (w 0x19f433f82930bda 0x148c5238d8f0522 0x1f541e784470d1a 0x1d320cbc4cd065a))) (q (q (w 0xf9c05642918a3e 0x92c320824f016a 0x62c2c840ad8bfe 0x1e4007418b8be2) (w 0x6244ee429380a2 0x13363c68bbc87cf 0xb6c0de810d10c5 0xb6c18f83e6821b)) (q (w 0x6dc4c982b087cf 0xf9c19b82cf0be7 0x1a34317c2db053e 0x502353c7171096) (w 0x50656083e70442 0x22a2355cafb1095 0x1ace00184e1136e 0xb7e29b833f05bd)))))))) (q (q (q (q (q (q (q (w 0x50235fc84b0d4e 0xf1a0a0c2db0d46 0xb6c66846c59e32 0xe540ce8a8a8d8f) (w 0x226c44a82cf01b2 0x1a34359833f1222 0x216c36d800b05f2 0xb6c14f81410d7e)) (q (w 0x3fe20a0c6a71096 0x17ac2e142f98416 0x201a353c1eb03e6 0x101431d85cb1892) (w 0x153425b84d71206 0x10dc00186531a7e 0x3c06288188d67 0x243418f84f7127a))) (q (q (w 0x274c07c8537173a 0xa3a35fc6a30d16 0x1afc5ce890d04fe 0x1acc0aa80f90a6e) (w 0x1a8c34586d9087a 0x73221ec85910b6 0x9fc37a86a7018a 0x1ad4147807b015a)) (q (w 0x1534282815501f2 0x13844e98437147a 0x10f4358871710b2 0x213c00188510572) (w 0x2b6429884d0282 0x8ac36c86b310b5 0x1532062c859015a 0x73627084370456)))) (q (q (q (w 0xfec5bf8371123d 0x312c46e86531b02 0x210c0ad86af1406 0x2b406284e1039a) (w 0x1e3448140c58282 0x126c2e5838d07ea 0xcc18380d90daa 0x1b64241904b1a06)) (q (w 0x34fc25b850509ae 0x1332019c6a302b6 0xcc44a83950916 0x56c69f84b7113e) (w 0x240c60a83f48067 0x12dc01984e301aa 0x227458d815b1a7e 0x1b6406288391136))) (q (q (w 0x213405684b30282 0x379c68d84988067 0x1a2c37986f50cfa 0xce0198852815b) (w 0x17ac146807b03e9 0x31643d881d0626 0x2a20a0cb990bd1 0x326473081011582)) (q (w 0x2152054c9d30df6 0x3e3c4e980c50442 0xc1c27089d30ff2 0xcc054885b0696) (w 0x3167c780c48153 0x73637d8c5d1095 0x208c171807b025d 0x5540e684ad0202))))) (q (q (q (q (w 0x63c062412f82ba 0x574097885b13a6 0x2a601980030152 0x31637d831302bd) (w 0x194c097c3710281 0x31473088a7114a 0x50600186310d62 0x1e141a68d5910ad)) (q (w 0x2f941fd8f8f123e 0x2d8c6c0854d0a92 0x5044e9885b09c2 0x2a605480330c62) (w 0x5060198e610369 0x355415b836915a1 0x3daa0afc3130bd6 0x274c0af882700f6))) (q (q (w 0x172c1b4859682bf 0x274c7c7815e831f 0x5740a0885b10a2 0xcc00180a902aa) (w 0x8dc1f183ce8153 0x50637d868b18ee 0x314329812f0c8d 0x50441d88a702b6)) (q (w 0x12cc01986310d62 0x2202062c0a90006 0x63c43d412f8d8e 0x240c7cf8f9d1ee6) (w 0x15241fd8b630006 0x1b6436384e10a9a 0x56c00588348283 0x4be097814102bf)))) (q (q (q (w 0x3e747b9818f107d 0x50600189031f3e 0x50435789cf0171 0x36045b180030c62) (w 0x13842a6854907f6 0x24343228bf88283 0x165c32d867b0552 0x63e1898537067a)) (q (w 0x4bc42d822b0281 0x3e7c452412f8db2 0x233c05c83070442 0x13840a083fb0696) (w 0x216c0ad8c4b11ba 0xc062812f1076 0x213c05480330db2 0x2a6227834a8067))) (q (q (w 0xcc42640b9878e 0x13e44b8403390a6 0x216c25486fd0b66 0x4be0aa8e0c818b) (w 0x8a20a0ca8310b5 0x93c36880b31a22 0xd244c981550e6a 0x92c12484110696)) (q (w 0x1a8c2d988050f16 0x2ce418885b0dfa 0x172c39682ab10a9 0x1a2c37e86a30da2) (w 0x314059830710b6 0x2ce019814110ae 0xcc062c9d31cdd 0xefc1b980068283)))))) (q (q (q (q (q (w 0xafc09981150ea6 0x30e414b82f70c72 0x1e5c790390d36 0x35643bf83910285) (w 0x18d42d24143884a 0x302a003cc39000e 0x3f344ba80070286 0xd2412a8b8f0696)) (q (w 0x215c42c86c71096 0x1b1c42540079062 0x23c50188f28287 0x4445e582c2839b) (w 0xc2c18481cd0443 0x1c42c814310ae 0x6d405981411062 0x343a003c84f109a))) (q (q (w 0x1f544cc40b3991a 0x398442d41418e02 0x9ba124c0070453 0x59c26b83e906b2) (w 0x1a841e78681088e 0x12a414e89d30a02 0xcc29180070e02 0x63a0b3c2490d62)) (q (w 0x62414085e7127e 0x2cb41cc8b7e8497 0x15bc396891b0d6e 0x59c418427f985a) (w 0x4cc34d8c6882cf 0x9b43c487510ef6 0xd2c1a481571ab2 0xaa41038857171e)))) (q (q (q (w 0x1c38086312072 0x59c12481430066 0x21541b8827e8287 0xc24154824b10ae) (w 0x59c0a183070616 0x1c38086310db2 0x1e0da82490066 0x1a2c29187010165)) (q (w 0x2134003884e8067 0xccc07c83cc800f 0x2ce003868b02d2 0x1bfc2ca862d079d) (w 0x12cc003823710b6 0x2b7c15841438166 0xe641c88679105a 0x45c59283bd071a))) (q (q (w 0x28f44db8505019e 0x20c442c84e1086e 0x215c259885305ca 0x2ce00380b30286) (w 0x2b20a1c007098e 0x12cc0b3c3330a6e 0x1c05987030286 0x50e21f88448167)) (q (w 0xc1c35e83331d45 0x2cc1728aea82d3 0x17fc5fc4007800e 0x9f41388f0f137a) (w 0x213a059c35d049e 0x1e427864f000e 0x353c1de82791869 0x9261ca84370916))))) (q (q (q (q (w 0x17d2125c325001d 0x9fe31886d903f2 0x145a140c71705bd 0x1a2c317429d8aae) (w 0x62415b42ab9096 0xd2c6bc82df860e 0xa7c27085490a0a 0x14fa171c00b05b6)) (q (w 0x148c60042f78312 0x2d344b08642864b 0x1a0c15a43cd9ee6 0xfd62e583e98b22) (w 0x10464f8836910d5 0x7aa21ec27503e9 0xf3a11dc2cb0476 0x1bfc61e8225015e))) (q (q (w 0xc1c1fa42258636 0xfd62718b288597 0x47a21fc68103ed 0x1fac5fd411f8dfa) (w 0x148c6cf867b0816 0x20fa205c5ad0e02 0x13ea24cc84305d2 0x8f47d380af0a5a)) (q (w 0x216c057c6ff1ade 0x4c40778292895b 0x26c1e740ef8256 0x26e30b87030dde) (w 0x17ac2c886c9056d 0xaac42d42938ae6 0xfac70182b68557 0x32c2f585910b26)))) (q (q (q (w 0xba444544c78ae6 0x214c42c82e3099b 0x1c5c003884b000a 0x2352155c2ab0d62) (w 0x16442c985cb06d2 0x17da171c5730bd6 0xf8e63b86fb07c6 0x81427cc2a10565)) (q (w 0x15cc51085eb0b8e 0x6342df89dc89f7 0x6fc66c810d001e 0xc54425829f05b6) (w 0x43600386890556 0x1fac4cf8baf0f3d 0x15cc06585eb0526 0x77c18b88068527))) (q (q (w 0x27cc2c2838d0b96 0x135c26c8b3706e2 0x5f40c481e10aaa 0x274c42d829310aa) (w 0xdc452141df800e 0x38ec10241e1886e 0x93c0f042ab9326 0x264c27b41e183d6)) (q (w 0x7840e081bb001e 0x157434481df101e 0x274c42d829310aa 0x169c0fb41df800e) (w 0x1c42c81df0d02 0x6143b2806c83bf 0xe4c20085d11c02 0x109400a89f318a2))))))) (q (q (q (q (q (q (w 0x214a036c371073e 0x24f400741df83be 0x70462381e189ee 0x10fc4e985af0b6a) (w 0x1a2421b89f3071a 0xa4c42a8859000e 0x77c429800713a6 0x56c35941df90b6)) (q (w 0x1aca0fbc8bb107e 0xf1a149c6d91d7e 0x2e6467d86af0ca6 0xa4c421837102b6) (w 0x32c0fbc6d903ee 0xa4e42d8853109a 0x11ac343838b0409 0x1fac4cf83cf0a5a))) (q (q (w 0x1a242b985eb0316 0x214c0fb884c8727 0x4340ef82930726 0xd32086c85b000e) (w 0x10ac1e38b81014a 0xb8a052c43502b6 0x3e3c42a41df8196 0x2c6c24c41f793a6)) (q (w 0xc420fbc4e103ee 0x30b44e48371191e 0x138424181f71176 0x1384003859903be) (w 0xc343b387a083ef 0x1b0434d8f691ece 0x268c2e68a0f0af6 0x223c0ef888b17ee)))) (q (q (q (w 0x43400384e103ee 0x1a24662410d90a6 0x185c1f1885a83ef 0x4da171c6890527) (w 0xc3634485c70cf6 0xbdc03d828f180d 0x285418682050312 0x185c18a89d30a6e)) (q (w 0x108c00943938d12 0x30b44e4845d0622 0xc46270883f06e2 0x172c32e824f17e1) (w 0x10841fd89031ee6 0x56c46e854916c6 0x138418a86170db2 0x16641c9831087f7))) (q (q (w 0xfec27081df0906 0x43442682e30906 0x6ec0f9410d800e 0x214a0f9c31504ea) (w 0x21e2086c64f021a 0x9d62b9800501e2 0xc4608684ad000d 0x21521c9c90710b5)) (q (w 0x31641c984d71656 0xc4608682e50622 0x164c1f58b45056d 0x15cc06585eb0b22) (w 0x1384137839385ca 0x1c08682e50622 0xc54515809a84df 0x26e14587030c2e))))) (q (q (q (q (w 0x43404d826f10a5 0x41aa086c64f000e 0xe9c0e080710212 0x43408f885a84df) (w 0x144254311800e 0xe7c3c943fb800e 0x6c0c2876306f2 0x2154565885886f3)) (q (w 0xc441fd884b05b6 0xa540ce82bc87f7 0x9415a81ef0857 0x17ec10e8227070e) (w 0x17ac2c8859307d6 0x89e00385730196 0x1b400d89310309 0x173453988d50616))) (q (q (w 0x6e41f83711a62 0xc243368b790399 0xdc46988beb0616 0x6e42c801b10aa) (w 0x3e7c5398cfd06f1 0x26cc41b89751a62 0x14f400d82ff1116 0xc441fd8227018a)) (q (w 0x6d40868007023e 0xc5420581b48037 0x1e08680070036 0x1c1728aeb0369) (w 0x1c7a003c84f021a 0xf2c4dc401b971a 0x14ac50a8afd03ee 0x16b418a86170d12)))) (q (q (q (w 0x285c28c406d8e02 0x2c72086c4050c2a 0x47e31e863b049e 0xd0404982730499) (w 0x380a0e6c6250376 0xa0443941f787d6 0x9360a4849a844f 0x72a17fc5c11111)) (q (w 0x17c41f443118486 0x5545ce890d032a 0x3e47de8307069a 0x99434583270a6e) (w 0xd0642d86a3000e 0x69c61389811ff5 0x243a1bcc68b1e86 0x7160e289c91922))) (q (q (w 0x386426b83791172 0xd3413286a3086e 0x1aac08785371f7a 0xd0442d800704ca) (w 0x135c2e588068683 0xc1c1da83792156 0x3d0c29b8c271f7a 0xac35583411162)) (q (w 0xd06003826510b6 0x1641bccf2b0585 0x16e4676819d00c6 0xda42d58a4280b3) (w 0x15cc1808e6d00b2 0x1640e2885480b3 0x285436a820509ae 0x3c3c85585ff0b96)))))) (q (q (q (q (q (w 0x1a8c087868b086e 0x14dc1c5899304ca 0x1c1a086ab0056 0xac426885310b6) (w 0x716343820480b3 0x1c02c822b19e5 0xdc112884c8683 0x1c02c88310906)) (q (w 0x216c1a082ff0682 0x45e08b8f4285ff 0x20c401b80af1099 0x16424180070682) (w 0x16642d885305fe 0xf32057c4e1136d 0x3d0c30280151946 0x3f34132865715b6))) (q (q (w 0x13845f2884b10ae 0x1c02c80af0016 0x43c36c8ac485ff 0x18d484343418056) (w 0xd478b82c11e86 0x309c3d183790076 0xac4468341034e 0x1642708007021e)) (q (w 0x18d45ac403b85fe 0x444129825d1e2e 0x20dc1138117822e 0x2bc27086b1111a) (w 0xbfc01d8bd9044f 0x2d5a1a0c00700b2 0xccc68c8eb305f2 0x21040d38437097e)))) (q (q (q (w 0x45a1bcc4e10d16 0xd041bc885709c2 0x1c01d80af044e 0xee29b82ff00b2) (w 0x45e01580050999 0x212a057c0af00b1 0x45c43942278016 0x3caa08bc02b044e)) (q (w 0x1f4479542ff8062 0x13841329055167a 0x3e745258f728683 0x3f5c525863a86f3) (w 0xde61bc8903080a 0x25d44458573032a 0x151c07c86b505d2 0xac0aa84830db2))) (q (q (w 0x10dc087834109c2 0x1c0158717022e 0x2bc01d80590d62 0x20dc67c8872815f) (w 0x2aac0cc8378822f 0x120c36c89750966 0x2bc41842e98ae6 0x138417485468683)) (q (w 0xdc01d80af00b2 0x10dc00384830682 0xf3a01dc8530a6e 0x16633e86a91482) (w 0x3e4291824d10ad 0x4dc05040af8952 0xe8433e846b05fa 0x246407c8c4f124e))))) (q (q (q (q (w 0x2bc374800912c6 0x21b4291868b000e 0x5ac01d84a90d56 0xccc20140a18076) (w 0x28b40ce89a8815f 0x2132126c29f04ca 0x212c12682e992b6 0x93605080071062)) (q (w 0x3d0a17ec00b16dd 0x2134132885700d6 0xe0c42b43419062 0x93405083410e0a) (w 0x1ab21a0c0070076 0xccc0bc43798542 0x190419188e082f3 0x10ec6738a2d07be))) (q (q (w 0x394415b432384ce 0x21341328f7902fa 0xae405082ed1062 0x2062126c007049a) (w 0x2bc191870502f2 0x1a2c418824d0e0a 0xd0400380a10a46 0xc9201dc8590076)) (q (w 0x3b44f240a18952 0x44608882c282f3 0x69c516858702f2 0xc9607c8c4e849b) (w 0x381a01dc03b0c9d 0x1ac21283bd0802 0xee01d884e8683 0xfee14f8d9b187d)))) (q (q (q (w 0x36c08987630155 0x118430940db8f46 0x67c3ef83db11d6 0x190c82a8c2f11d2) (w 0x28b47dc898f19a6 0x2aa421b806b05ae 0x11c18842d781c6 0x1b041ea848c808f)) (q (w 0x199c34c90ab169a 0x99418589bf0baa 0xf5620481da8623 0x99418890551561) (w 0xc2c17e431181c6 0x1006005834c85fb 0x2144201cb8b10b5 0x9fc43944098076))) (q (q (w 0x20d213fc00310a2 0x2a1221ac8730056 0xec3818bcd1402 0x83c02f8186887f) (w 0x6740eb81db1a32 0xdc611888d0aee 0x2b1471f874319f2 0x1c36c884b087e)) (q (w 0x1b0202fc68b0906 0x11ae2708e4f0912 0x2d8c2a48c7d0a99 0x3ee01480fa8913) (w 0x382c33182851099 0x12362bb85ed088e 0x12a40aa8b851061 0x17742b085670ffe))))))))) (q (q (q (q (q (q (q (q (w 0x18c435e86bb09ae 0x2b224cc44707a2 0x148c37a86170952 0x65415740ad8e02) (w 0x12b615c888b05da 0x382c24e819501f5 0xa1433180fb8bda 0x126418380ad095a)) (q (w 0x1a5433f867b000e 0x17b422386f50c2e 0x1f5437986a9079e 0x2144291868b15f2) (w 0x2b601d87010006 0x185c57c848d000d 0x1bcc35483cf0dea 0xc42885230d16))) (q (q (w 0x2b401d87d50e02 0x1a2c2918af8815b 0x89c1a6448d8e02 0x7e45cf885a844f) (w 0x126601d86310db2 0x1dac0ce805513c9 0x2b1471f805f1846 0x222427080070db2)) (q (w 0x212a02ac2270932 0x15442984e1087e 0xea02ac2270932 0xbfc7a1405f8806) (w 0x2fc42a42ffa0aa 0x1ae42e585830807 0x215c30b8c030d2a 0x138482a8ab105fe)))) (q (q (q (w 0xd0c15c803b17e2 0x154003805f0d62 0xe3406c8e7a893b 0x195c61382c30bfe) (w 0x214a256c68b034e 0x1bd224ec537093a 0x133662284ad181a 0x18c436c81f90a6e)) (q (w 0x35820fcc0070076 0x1aa401b83cf01f6 0x1bcc420861d0cf6 0x32cc0b4802b0dea) (w 0xec003888d0e06 0x5f40e340fb8d16 0x160c44589b31272 0x1a5435e86b90b96))) (q (q (w 0x185c6208c030cfe 0x12b407384e101f6 0xc01d86310db2 0x7e435880070572) (w 0x15629b8055093a 0x1b645d3827f0075 0x5a619f887281cf 0x89c0e3c6d9174e)) (q (w 0x195c42b427f80aa 0x1c6188d9f0bfe 0x14dc01d86fb0d46 0x3ce44338350893b) (w 0xbfc42b840306a3 0x127442d82b90076 0x4154558800717e2 0x214c13f800700aa))))) (q (q (q (q (w 0x30c42ff86568807 0x1276109885b111a 0xdc2e483331121 0xa4c01d8007093a) (w 0x14dc34580030076 0x1276199888c8527 0xbfe7a1811305fd 0x1c0c01588e71939)) (q (w 0x404c3a244ad8d16 0x2ec3378ee9057a 0xdc25689b308ea 0xbfc24e861706a2) (w 0x415415c80030076 0x364003829309c2 0xbfc199874285ff 0x15436c90551562))) (q (q (w 0x214c201827f000e 0xaa202ac00310a2 0x216c428803b0df6 0x81c00183490616) (w 0x39c24c427f80aa 0xaa6001885101cf 0x6740eb820f1a31 0x38fc3a1888d1846)) (q (w 0x212c07a843f022e 0x138434580070db2 0xc42888530552 0x71c02a820704fe) (w 0xa4c0fc40f584fe 0x1ae208bc00310a2 0x3ea0fcc6bd042a 0xec4288cb31806)))) (q (q (q (w 0x214429b80fb8d62 0xaf40d3890d09c2 0x13840fc86690d2a 0x9fc02a8207022e) (w 0x214c07a80070006 0x148c2b2805880ab 0x3d617682b080b3 0x367c33f80590952)) (q (w 0xe0c42b85230e02 0xae41a1803b0e02 0xd24183834d02aa 0x193c0038055044e) (w 0xa140cb884a80b3 0x185c2468007109a 0xec29187010dea 0x65e02c884c822f))) (q (q (w 0xc02c811710a1 0x1640b4821580aa 0x5a610a86d9174e 0x123426682070159) (w 0x1c00188510a46 0x65a10ac03b0e02 0x1640b482150666 0x3b5c281405580aa)) (q (w 0xac41f4059a10e 0x65e001840882d3 0x17e02f833f1095 0x1fd423583450911) (w 0x13845f287230f0a 0x94412c8853042b 0x1c01d86310aee 0x213202fc05f00aa)))))) (q (q (q (q (q (w 0x39c270884b087e 0x65a02fc85300be 0x8520cbc84b067e 0x9440018037017e) (w 0x1c0cb885304b2 0x17c02a803b0c62 0x1b6421f8ac4832f 0x89e01b843509c2)) (q (w 0x39c4298003000e 0xc428805f032e 0xf8c30f899280bf 0xea073c68b124a) (w 0x2fa0cbc64f0452 0x94410a8577006e 0x2fe2708b890006 0x19a4337829700b1))) (q (q (w 0x2e240d38d59057a 0x24ac4e4405989c2 0x15dc2b780371f4a 0x138442b81a700b2) (w 0x1c02a803b0c62 0x17c0cb88530006 0x2e24128821480b3 0xb8c02c405f89c2)) (q (w 0xf3a10ac1b50076 0x26ba114c6a915ca 0x14b42a383cf0842 0x179c731427f8a0a) (w 0x1aa44de8229079e 0x212c1878e591806 0x16ec1f0827f0d62 0x93c02c861709c2)))) (q (q (q (w 0xd42114c03b00aa 0x8544288229067e 0xec02c8003000e 0x18c400380bf044e) (w 0x85400180550076 0x3ec34a86b8844f 0x28842c1827f0b96 0x93c2dd83e106a2)) (q (w 0x138402c86170b32 0x89c05f88510572 0x18c40038055042a 0x222a02cc0030076) (w 0x19bc15e40fb82d2 0x13842aa89c903a2 0x2fc02c803701f6 0xec3188007044e))) (q (q (w 0x214c10a800300aa 0x185c2d6836680b3 0x254a0b4c1ff0e02 0x4645ae833f0216) (w 0x20c4068806b019e 0x148c0a780a10006 0x16401d87011096 0x40b442540a1800e)) (q (w 0x286050803b00b2 0x396c25488331051 0x53e29180070076 0x215a0e8c3831081) (w 0xec38081d1049a 0x1c13180a1029e 0x3d20a7c05900aa 0x1aec2b38347060e))))) (q (q (q (q (w 0x111c32f85cb07de 0x9042dc83a1079e 0x19ec33f8695137a 0x16b46cf81690dea) (w 0x1c04127814f0c2e 0x98c1a181970076 0x148c3458055000e 0x193c05082b900b2)) (q (w 0x21440e381168143 0x3d602c80a10006 0xec42887010705 0x1e00380590006) (w 0x32cc103849d0159 0x148c0cb8007111a 0xc01d80a110a2 0x32ca003c0f500b2))) (q (q (w 0x185c37a832d02d2 0x93c42687010a46 0xec050885100aa 0x213c00380590006) (w 0x1561998db4800f 0xdfa02cc8f5000d 0x2861c683b5138a 0x3a056c0671f5d)) (q (w 0x20c203bc07100ee 0xf04275405980b2 0x1f843bf85190612 0x340c5f182550fb2) (w 0x1b645c7904b17e2 0x34fc25b800708e2 0x141409f884b02b6 0x120c58d84371a7e)))) (q (q (q (w 0x56c00384650d16 0x2134429885900b2 0x2d7c1b489e681eb 0xe3420a8fa3022f) (w 0x1a8c2328bdf1422 0xa0407a8859000e 0x3d6429853701ea 0x253208bc38d022d)) (q (w 0x8dc644414f8d16 0x20c42538b071286 0x5a600380f5029e 0x216a0c7c385031d) (w 0x128a0cbc0f5196e 0x7ba0e3cf7f0096 0x2cb20e8c5eb0626 0x2f942a68d810142))) (q (q (w 0x15bc68480b909b6 0x2b2400386d919fe 0x2842b540b982b6 0x11c408c813f18c6) (w 0x85600384650d16 0x3dfc0e38b650675 0x2154146818f03a2 0x63e232868b1032)) (q (w 0x111404a8d410735 0x32e440c88551a16 0x63c30e8a150796 0x85402980670172) (w 0x18c4003868b1406 0x215c0ad884b196e 0x214c0b480f5032e 0x5a651188308173))))))) (q (q (q (q (q (q (w 0x9f413883330c55 0x3dfc02186a6831f 0xfc3534197875a 0x71e0cb84a3038e) (w 0xa24787845307f1 0x11401f86a7049e 0x1a2c1d184a30096 0x116172800708ca)) (q (w 0x41d2113c70505f5 0x3c1c2882702de 0x35f442d8a490206 0x11ec26b8a2706d2) (w 0x3aa442c8465094a 0xf24024840d082a 0x129435086eb078a 0x119434580f50656))) (q (q (w 0x220207ac059000e 0x89427f4229976a 0x266c45742258d16 0xacc183817d0bd6) (w 0x216a11bc2a3127a 0x90607a82e5044a 0x172c012858f0b85 0x91431d81eb03da)) (q (w 0x2a9c4f686f90bfe 0x3c0c682b719b6 0x65c0e384a30206 0x1c232868b031e) (w 0x27b20cbc33305ca 0x6346c58cdb16b6 0x45c2518103001e 0x10dc0cb80451972)))) (q (q (q (w 0x89411384650d16 0x11607a800705ca 0xadc53d807705a9 0x108421d818d104a) (w 0x63c0e38197001e 0xb9411384650d16 0xc1c2364117800e 0x11fc1b48d89070a)) (q (w 0x45c68f8cb9001e 0x1a2c1208045046e 0xb94112822708ca 0x11642c800701ea) (w 0x11942538dc718e1 0x45e37f864a81eb 0x43207ac0f51061 0x10dc321863b04aa))) (q (q (w 0x4360ad8b1b1a7e 0xf744818b151fad 0x34fc08684d7096e 0x166436c84831636) (w 0x56c003804508ca 0x213442c805910a6 0x265c7ec8902821b 0x34fc2a683f5096e)) (q (w 0x7344f6418f886e 0x5540ac80b31032 0x1b64241885b031e 0x114199811705ca) (w 0xd72059c00708ca 0xa240b681cd13da 0x214a08bc33305ca 0x216408680590166))))) (q (q (q (q (w 0x129452083548167 0x114059810d88ca 0x2e44264045800e 0x54c006813a8167) (w 0x360248497075a 0x2064041844b06b5 0x4240818d07001e 0x20c400684a301b2)) (q (w 0x12140b387ab079e 0x1c23288f50666 0x32b410087030686 0x2cc42980450d16) (w 0x2ce0a7885a801b 0xad205cc2950579 0x7bc0ce80b90b42 0x56c501821500a6))) (q (q (w 0x8140c480590796 0xc3430b868b142a 0x212c4268045062a 0x214c022800d0136) (w 0x28840dd81c4801b 0x30fa04dcf390ae6 0xa7c4d282b3031a 0x1a2c00680b985b6)) (q (w 0x4260a28330801b 0x267408483150815 0x11400687010656 0x2bfa006c0070d16) (w 0x8a421b887302b6 0x1194345887f106a 0x56c71f84a2808b 0x10dc4f18aff071a)))) (q (q (q (w 0x21fc41988c08213 0x2c1c1c6836913ce 0x1a2c00384a717e6 0x3b320a2c831001a) (w 0x2d9c57f80db086e 0x15dc00384650d16 0x27ec0068483006e 0x1c0a2810f008a)) (q (w 0x3d442d4145801a 0x3b410a40f5800e 0x34035815b029f 0x10dc4fd8afe82cf) (w 0x1140b3c167111e 0x1a2c0a280f5021e 0x2cc006800708ca 0xcdc4bb4045800e))) (q (q (w 0x46405080d9054a 0x277c005856d15fe 0x424463888f1182 0x20c401b806b19f2) (w 0xae4232868b0906 0x3414f80071446 0x11602280070166 0x84c01b823d10b5)) (q (w 0x116022800d0906 0x1a2c0b3810910fd 0x164006800708ca 0x7455840b38426) (w 0x263c1c684a301b2 0x1a2c21b89e3164a 0x34035800708ca 0x34035814e81eb)))))) (q (q (q (q (q (w 0x212c07a88588213 0x1ec2022c0450166 0x41e980d70e82 0x2d9c10a80bb0142) (w 0x21cc0af80a195fe 0x1c23284710d16 0xdc2bb806b021e 0x422059c00d0906)) (q (w 0x2f4a059c0b313f6 0xc64425810902aa 0x1640598cad050a 0x5a4022c0450d16) (w 0x2c0504059800e 0x1c23284710d16 0x120c01b857700d6 0x20c20e40a1801a))) (q (q (w 0xe3402683ad193e 0x1a2c71f84a3067e 0xae467c829f08ca 0x1c00680a10906) (w 0xb6455e84ca8143 0x120c02c80370142 0x214c022829f001a 0x5d4837800e808b)) (q (w 0x1ea4420882910da 0x3641dd80691096 0x273420684170656 0x29041c68a2706d2) (w 0x11ec2768dc5079e 0x129434583c50dd6 0x34022800708ca 0x14dc02280070972)))) (q (q (q (w 0x11942538dc4801b 0x166006885c808b 0x1a664983fd013d 0x3e5c305839114c5) (w 0x18241298f0e813f 0x2ce1188bb08143 0x276206bc0cb0b21 0x14d429740f5994e)) (q (w 0x4e432c83ce8213 0x22420a2c70712d6 0x7520a7c88909c2 0x138444e415f84e6) (w 0x256441c4167918e 0x63e54e88a082d3 0x3a0cbc32f06c5 0x11943478dd10322))) (q (q (w 0x71e3478dd0838b 0x73628d852108f1 0x28720eac37313ad 0x85c80b82050126) (w 0x6440c5800f11fa 0x24e14480cb0ae6 0x2f7c34280471c3d 0x7340a240478092)) (q (w 0x5420e6c4a509ea 0x321c1064151808e 0x5460858150841b 0x68e0d1822f03b5) (w 0x370210ac4490ad1 0x40ea07ec00f01fa 0x5ac4b18a690dda 0x7b44e381f4842f))))) (q (q (q (q (w 0x89e25c88ae844b 0xe2c49b82071605 0x1a2429e85050a16 0x35e2b980d6840f) (w 0x2da114c09515ad 0x39455840898112 0x164413e85fa81cb 0x19ec6e9422f83ea)) (q (w 0x18742ef42379a5a 0x349c007423d8faa 0x141c28580e88483 0x14c0818092849b) (w 0x7140e380831032 0xda40848c7b164a 0x215c06585730b26 0x24e2328859109a))) (q (q (w 0x1b720e2cf5b1141 0x2c92139c6070a1e 0x4fa030c061003e 0x34fa09fcd230a0a) (w 0x214213fc4371612 0x173442a4281801a 0xa4e39588c2850b 0xf7a154cd3b10b5)) (q (w 0x286a16ac38f084a 0x3a8442d42e389b6 0xbfe1f2888685f7 0x227a186c4b91095) (w 0xbfc455430f8cee 0x8462d888285ff 0xe3c21283bc8633 0xcae00188e51e46)))) (q (q (q (w 0xf4a196c4b7047d 0x1c1402a426984d2 0x44e089826880ab 0x2112134c1c7001d) (w 0x1fa20a1c1430042 0xc0c28a842f0446 0x4fa111cfd72036 0x229a09fc1590872)) (q (w 0x21420acc8c5001a 0x34441433180b2 0xec41dd433b90ee 0x3445543478232) (w 0xe3455643559196 0xda40ec89cd033a 0x178c484875d02fa 0x12e4427435b80d6))) (q (q (w 0x224c006888686cf 0x4fe033813e86e7 0xdfe451800d116d 0x512079c31501e5) (w 0xe0e252814589ea 0x1cd442d85251b31 0x40608088808717 0x414a1c7c4630ce1)) (q (w 0x4163498105054e 0xeda153c5ff1571 0xe6e21684e320fe 0x110455d823d06a1) (w 0x8f63808c110b76 0x228a1d1cc5b1179 0xc3c44b43ad85fe 0x3418c88b68763)))))))) (q (q (q (q (q (q (w 0x229218cc355075a 0x23221dac8bf001a 0xe0a1ddc8a9001a 0x14d480343838a4a) (w 0xf1600383a48783 0xc3a1e9c0590552 0x2a041d680030072 0xc6618c8372875b)) (q (w 0x26b21eec00710b9 0x23445a782c50786 0x1c45043c39242 0xf8e27188cc87bf) (w 0x217442b806d10b1 0x144c6b8902280db 0xfbe001841a87cb 0x33d209cc139042d))) (q (q (w 0xf3a10bc4a708ca 0x5ac28f8b3113fa 0x216a1fac7010956 0xbec42943f98ca2) (w 0x100e1d08ac685f7 0x20ca204caa71ba5 0x13cc42b440b8a0a 0x120c19884a71096)) (q (w 0x143457b80fc882b 0x119425385eb13a6 0xe8412540fd89a6 0x3f2125c68f148a) (w 0x250c7d1824b082a 0x129c23284d310b6 0x1a4c07f81fa882b 0x1c7220ac41503f7)))) (q (q (q (w 0x34a43a2825907aa 0xe6414b80c301d6 0x309c30682bd0586 0x30e1ec860b034e) (w 0x812075c4150551 0x171c1ac904306f2 0x1a3c2b98a2107c2 0xea47f08b3e84b3)) (q (w 0x2c3c04d4359a096 0x26e43386890322 0x181c178803d0bad 0x41f47af8b8f0586) (w 0x41540718ef90692 0x74089403d84ca 0x1ac39383950232 0x24f454c800e8227))) (q (q (w 0xcf41f58e03045e 0x15cc06580d70322 0x64617285eb0d1e 0x14ac1998283015d) (w 0x8be0758830815f 0xd2a141c2db0a9d 0xc1c0e68be10456 0xc4c6e98683056a)) (q (w 0xd6442c41cd8bd6 0xea45f88d031ab2 0x3a84429439982b6 0xcc41ccc39907ab) (w 0x216c07581cd0072 0x10dc1064415845e 0x24c42c86010466 0xabc7ba8295027e))))) (q (q (q (q (w 0x14f4426831b05ca 0x2222049c4650bd6 0x2132106c5eb0c4e 0x734049820d0042) (w 0x1054117885b01d6 0x24e42d80390662 0x73621784b50605 0x214404982831095)) (q (w 0x375a049c85b0072 0x9a2106cb75149e 0x8ce23283850212 0x14d41e081c716c9) (w 0x269c058817a838f 0x259404081cb0472 0x2f7c0a88047009a 0x1a4c23283850212))) (q (q (w 0xa7c1778ca70216 0x17143618a12808f 0x80c11c856d0276 0x1240e585a302a6) (w 0x14d468f8421071a 0x13c47d1854d14b2 0x6740238b5f09ae 0x11941528ca705de)) (q (w 0x42c2f1829f0d26 0x2d9c69580da808f 0x5f409e404982b6 0x1c2418d874b056a) (w 0x178c2bb8049109a 0x14f407580468093 0x56c1a1885b06b6 0x212c42b8093045e)))) (q (q (q (w 0x24c117835b0092 0x27ec023404d90b6 0x12429e8873111a 0x111440e404786b6) (w 0x8143108c9b0cbe 0x3e8c09f82b5032a 0x2a543a586d70ce6 0x1c24577831b1976)) (q (w 0x11a040c5e308ca 0xd6c0248081009a 0x216c049822f01d6 0x1260ad8d12808f) (w 0x1846a483db0419 0x2bc442c8601164a 0x36458c404d80d6 0x3e8c0e383c10332))) (q (q (w 0xc0447e846516be 0x2064592816d06d2 0x1a3c2b9813f10b2 0x21345f0804d10ae) (w 0x12603584650092 0x56c349827f10b1 0x13602484651096 0x21cc34989fb04fd)) (q (w 0xcd2040c465111e 0xc6c42583fb0d26 0xcc4024804d0102 0x8bc42d8039008e) (w 0x40c66e40478126 0xda40848233139a 0xbea024c68f08ca 0x8da023c2a9008e)))))) (q (q (q (q (q (w 0x1362f587070626 0x3812040c3171975 0x203c1e7800f0986 0x250c049c4d315ee) (w 0x2c64e980fd094e 0x129c4a180450125 0x17ac41889d301fa 0x1142f580b08127)) (q (w 0x24e04988508163 0x3ae1898d610641 0x24c07ecdd9008d 0x7ac025812c8127) (w 0xe1410c800f00a2 0x203c23e82a10642 0x12ac15b8e690566 0x17ac02386b113a6))) (q (q (w 0x24c42988310097 0x172c55285908127 0x84c0494109860e 0x141441988568127) (w 0x92c821412d91a2 0x1194522800f018e 0x4b42698b07094e 0x24c4288047094e)) (q (w 0x4b60be82b4818f 0x67c15e8c3b03ad 0xc1c18480b31762 0x24847bd82c70832) (w 0xfdc31880b38d2e 0x12ac5c88467079e 0x2c9c321413b808e 0xd341a4807d0612)))) (q (q (q (w 0x1414288860904ca 0x1c4446889210166 0xfdc36c86b10276 0x12ac5c88467079e) (w 0x4ee02380fd10a6 0x4f61ca836f2125 0x197421381e31e91 0x10c430c85bb16c2)) (q (w 0xc1c79d813d111a 0x23dc0fc8a1f0b96 0x11042b184d7135a 0xfdc34b82b90c62) (w 0x15dc294816b008e 0x12ac5c88467079e 0x339c221881e827b 0x4f4388888f0ad2))) (q (q (w 0xf3c09d816b0a52 0x214c25584671722 0x11c35880c701fa 0x84c41880930db2) (w 0x35c0fb85928127 0x17ac02386b10196 0x3f613889ec818f 0x3bcc7788f7503d6)) (q (w 0x3ac42c413b9b9a 0xadc35882b30542 0xac4e985eb154e 0x1745cb413d808e) (w 0x353c0b1839b077a 0x215c21b83950916 0x11c42bb813d05c6 0x12c429830710a2))))) (w 0xa8407580c70162 0x11c358802b0566 0x274c2f58aa7056e 0xbb)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,712789),(2,15504023735),(3,2089172),(5,12281454625),(6,2089175),(9,43985028710418),(12,12282265753),(13,1787976884512931844),(16,139103321989175),(20,14228693133),(21,1581209),(25,1148557009375469783),(27,1026874047126118425),(28,16980287575),(29,17114726612),(30,38387564128774040056045593),(32,70124560555203011552534568),(34,118211795853465),(35,15369674876),(36,69823915659921624907718681),(37,8449622212786007515176),(38,9335137994716412084264),(39,609138438975003871658649239729),(40,84121834545192),(42,140203706294465),(44,1761406),(46,8449568136595935395864),(47,309518863434079988981044748329),(48,508960086690045957),(50,508929300431577105),(52,172884214058002178283541249954970136281120),(54,1013379192907939880),(56,79723788034088),(57,8560118003803140194344),(59,80274080735272),(60,84121834528808),(61,84122371432488),(62,633893310382394418246206496801),(63,364830605701357606),(64,1153060609002873019),(65,10805051408),(68,62871706577759590912499848),(69,1108003718115483801),(71,62126769430560),(73,1031441421179478040),(75,8302025743848871223449),(76,51132458631176),(77,9408924972111030296616),(78,8322342999),(79,69825901371471),(80,572019281592967209),(82,240187571588616422325120868369),(84,1842040971433721888),(85,10773348921551653765124),(86,277313379838514095941587451913),(87,633902378211953672845272547473),(88,1031442526463270952),(89,314474553042812075549923926057),(92,135254360121384),(94,53332622712849),(95,37783064370525570110726185),(96,155037179535383),(97,314470623701852423931210047512),(98,123709487783976),(99,72544072604088378072735784),(100,139652808810556),(101,128108608659496),(102,117661972496408),(105,314474553042879642188718202902),(106,56630687752217),(107,1062976521021718568),(109,3689596535263954411543),(112,132503634845841),(114,14647106637932488105988),(115,1148557009375502551),(116,311994743623349231121865490508),(117,623994626030090144797496393768),(118,247720521641435143),(119,972878685320454184),(120,609138438975003871652071530521),(121,77077913371455484261105689),(122,9076626847213527859350),(125,125351036977176),(126,106115557105704),(128,117659959001142),(130,7932969247590541787283),(131,126452361044081),(132,8560320675681976295485),(134,127008694264021),(136,30239120171033),(137,31133529595750792980332569),(139,1148544911525683240),(141,959350843404001413),(142,33854018585813373099032620),(143,48362382970945264964976748),(144,314473646348514927917832454188),(145,2535556246633323030260554492166148),(150,12617924645),(151,972895727280783393),(155,1148555359436914863),(156,9445872500154570563737),(157,4503229787095153424488216518516776),(160,9408947495606456778942),(161,1013416029232005144),(162,76473450434700799750365397),(163,1107986675685073043),(164,109408319627305),(166,67102983767830900373586054),(167,9298167925025503092800),(172,126452293746774),(175,6457081081462711713832),(176,2535538904591296874710678026518544),(177,31133049948863736154619920),(179,9298239993615932465245),(180,9298113859840010592280),(185,7969822192894410432658),(187,4686035997458447384661),(188,14942245535912384790553),(196,11611185192),(197,9335097462319832473640),(198,11074052136),(199,9372081013107238641757),(200,623994323872435740879917424680),(203,9445602263833278537888),(205,1026915284114505769),(208,572025879065714767),(209,572013780679335944),(213,2361457991251614965767),(215,314474553042884120498168602646),(216,563017030543646797),(218,1753300),(219,100617059360808),(220,96218475716648),(221,127005338427432),(222,100616522227752),(223,127005875298344),(224,127004801294376),(225,139103321989304),(226,76774611401913203692068889),(228,819750800901324841),(230,66192858020459402475741262),(231,292764214496534550),(232,8892362064610836152360),(234,46734613094405),(239,8523427155094132138024),(240,103366442139688),(242,97317853143080),(243,1067479018990174386),(244,128104178720808),(245,6789194543930004275240),(246,8560118009300832780328),(247,8560081975006121230376),(248,17114259480),(249,8892371076208741384232),(250,8560118009300698333224),(252,68727664771117),(253,14429905049),(254,572025879736623164),(259,2854842513307704704913519345979140423683620910),(262,2576145825246059505514240018685956),(264,4649043430118823223321),(265,1581080),(266,77379554490088415019925649),(267,8523395679382884524182),(269,140754602909879),(271,1135012672032932018),(272,31132976062808249782771737),(273,34155696606864675724361746),(274,574473698252265859756737200168),(275,8412683688641710293088),(276,62871780490829527484792964),(277,123155503390753),(281,8523427204580276478098),(285,472950223541218124266982146088),(286,77077913371533560996610089),(287,4169419075903608242180),(288,1026939476591558788),(291,1107991623487553702),(292,309521886228271399666941878297),(294,311994743623349234970693132364),(300,8892371100950437994536),(301,499956188252135446),(303,123617277034373528068292625),(311,1040449721154461736),(313,572024230469443663),(314,4990062092083231730159888158613529),(315,995409879811727505),(316,68727664648261),(318,106114751766568),(319,609131486839352852613479792665),(320,2089046),(321,15369429032),(322,125352715100269),(324,106114751537192),(325,132504104607784),(326,132503030603816),(327,79171347292193),(328,77379554494590914934702240),(329,126458199507046),(333,279805279992169346329320284185),(334,866596112205286806849086701590),(339,131398552444966),(340,14363041916),(341,1139511872472842404),(342,9335137995816192155860),(354,38388006967750691788636218),(355,4686036006255144214588),(356,9408911450314413629510),(357,1044961018638082109),(358,855785096552431766),(362,508954591950610457),(363,20771479598993610828334923627136098329),(365,12416639016),(367,101166680088616),(368,633901773564567415396318699560),(369,563012082338586711),(370,12953526312),(371,311998672964313385240023711769),(372,14429904960),(373,138552692973661),(374,864792845495762985),(375,968374537145385126),(376,33539064520726),(378,391859350760849433),(379,8892375579808234537000),(380,62127776178221),(382,6752071343057886617641),(383,1013427572224737344),(385,3542202753600629358668),(386,26391030841351),(390,123709488275510),(391,1013426472713093184),(392,2555893129225628389310410262913049),(393,132506789388328),(394,132506789404712),(396,567521729212760128),(398,9408924951217220821000),(401,8855477549019665997841),(402,972895727280857221),(403,131957033582633),(404,18611443501404090396009806521140846616),(405,309519165702423881585854701576),(406,34155881065300962478047236),(408,1032278),(411,140200551833772),(412,59380405968901),(413,100064014549046),(414,1044961022799544360),(416,508950192964575257),(419,212946240488411344872430174212),(424,77077913371533558714646569),(425,72846340952475784269037701),(426,138546921832534),(427,12617965721),(428,21104009731680160017426556279266279449),(429,76473450461726245736751129),(431,9445602264933595480104),(435,123709488029780),(441,105561572687936),(443,309519165702374333741468598316),(444,1108009767845683387),(445,74357239914028594581651601),(447,123153758814294),(449,1139543211977138389),(453,596755109130442349918625734681),(455,990388907281792193805437779986),(457,1080990919531438120),(460,42041703677381437760124119645690331161),(461,563003284903215164),(462,463918594066161671),(463,454910296910757896),(465,1026926830194491492),(466,139652339761278),(468,38387158345440414719606809),(470,1139528361791193152),(472,954831297166606400),(473,563017030140862524),(474,125352782102614),(476,807167736395668423811933470726),(477,131949851967574),(481,4686036006804564426796),(482,14363033726),(483,224306412503116),(485,132503634845736),(486,309519165960628739777614954540),(489,1032316),(490,139102651064416),(492,572017632728244265),(494,1736830),(495,14228111444),(496,1085494519158989007),(497,1837537373954220110),(498,572025879736803407),(499,139100503253032),(500,1062977070777729188),(503,83571205922840),(505,138554573168781),(506,1148550411231862937),(508,1015895),(510,4686035998007196393489),(512,12281454640),(513,1040450275608486041),(515,51682885181459),(516,9335137996365947666596),(517,7969961770393635577897),(519,633901470742776165685137473600),(520,70126146885093315647807548),(524,68727664549933),(531,69827377602630),(532,508960090381541455),(533,12013854775),(537,508962287793840169),(538,100059853537304),(542,72846340749790158718566440),(548,123709689569425),(551,1842040971433844782),(554,1071984270166769830),(556,8560320698775009116294),(561,14757823148216879308818),(563,123709756711065),(567,65287897906426772071981094),(571,77078245480472634096861318),(579,56630687752233),(581,508963389251969103),(584,69521425955105633276846121),(585,851271047671849061),(586,77078319195392433334722601),(589,999917878962077846),(591,123709488275652),(592,1157557610485874752),(599,9335083949871146320005),(605,828731058497036380),(607,508963388110790697),(608,12953329760),(610,100615582687272),(611,9298240004069145378856),(615,1031443076353794181),(616,77379554490082916723892384),(618,1044961022799397037),(627,21104030014089462360109902238228889646),(628,563012083211083824),(631,33551454891329966674599942),(633,7969961783588311982121),(635,103366442131496),(636,12550865060),(637,9076883578784258129960),(638,972895731307323525),(654,132506252222648),(665,123153624596567),(669,574473698252265853157117050920),(677,53332153065504),(680,572025878998425660),(681,72846303856306410151280680),(682,55531511914532),(683,47834259382294),(684,101166076706948),(687,9445881507352281546897),(690,9445746397715736666272),(696,1085491218207924384),(700,88859811120687052333850660),(702,7969952775290217078844),(704,77078245480487479785537713),(705,596759038729724023150615363766),(707,14905261975772955222054),(708,20771662165439751099645084773223088172),(709,33853944789828779494457388),(710,143617669058218433890434039812),(717,572019282331312175),(724,824242852032159785),(731,6493974569610130808872),(734,130304812507261),(738,42540285934638239735802494555430191254),(743,1107991623890296872),(752,13429788191944442880044),(756,307042983466207710022134759492),(757,15369281576),(759,77078282337941882249027756),(761,9334881264245729976360),(764,968380035039068310),(766,633901471333153050184327233708),(769,106115489890344),(775,56630687752214),(787,139101174267944),(788,1153060609606910145),(799,9445881516150320717996),(809,53332018831392),(847,76473450493252543580922068),(855,1842018980529963033),(866,34155475169369098644045873),(877,117661972824128),(883,16980386005),(884,8523395679932774555780),(891,1135032458745126981),(911,218254266122244),(912,9445602263833211363488),(913,213858904293420),(914,222652312633348),(916,224851335888900),(919,69826572509222),(922,79169199546393),(924,9445818463007429754929),(925,3252501),(927,69827377619015),(931,3252503),(932,74357719596926305678991495),(935,9408924967160610447532),(938,3350811),(939,69827176570927),(942,1085497268072390852),(943,3318049),(944,3350817),(947,3252517),(950,3350821),(952,30830781623002576042795014),(953,3252519),(954,1134995625105686592),(955,1967621538818381207476031801409540),(956,562985690569449504),(958,1787960941527588882),(959,217707194990636),(960,71939609662750368669941799),(961,222105241501740),(962,224854020571180),(968,3350833),(971,563017030409134125),(973,220458121805900),(978,10805780496),(979,572019281995685929),(980,463909248217456662),(981,1153061708849963198),(983,2662693),(985,572024229395554336),(988,3285319),(989,15053106176229332672544),(991,222657145061452),(993,217709342736460),(994,224307217989731),(995,216060880781411),(996,628947897750361596845895303334),(998,1130522268155822230),(1003,69826572460111),(1005,4575224926977527496780),(1006,68726255132717),(1014,3285359),(1015,17593863946245),(1017,8191327264448818110502),(1022,314474552415622775944287592494),(1028,140204578439352),(1031,12349374611),(1033,9408668240540568223894),(1034,563012082606809105),(1037,936832844864520327),(1072,69825901371479),(1073,968375087236694166),(1074,1040455223477985412),(1075,1148550411634647175),(1076,1044961021927030917),(1079,9298023808193461969043),(1080,572025878931587117),(1128,8523849822),(1131,8523595859),(1135,2535568621801959056138523656634372),(1137,69827176570983),(1138,68726255362056),(1142,51682885427225),(1143,47833453879318),(1147,69827377725500),(1148,10268893316),(1150,12953575596),(1156,1139543212379906212),(1158,17114325164),(1161,4612194985665198825513),(1162,77075810226494035534020631),(1163,69827377872990),(1164,1108009217821393049),(1167,1010196855121254340687550840876),(1168,8523849838),(1178,9445872508951536042172),(1179,3320765255823988736044),(1182,12617973907),(1185,120960709206169),(1186,250093509938992619872183500836),(1187,224855832338438),(1189,130306959990909),(1192,101715093667880),(1197,14429986999),(1201,123709488152729),(1203,51682885623830),(1207,1148557008301629628),(1209,69826572509278),(1210,68727060734029),(1212,100615582834820),(1215,436895898266837017),(1216,74357129228998971589320742),(1217,33854018585810625662386222),(1219,69825297047590),(1222,571990141984759834),(1223,563012081197359145),(1224,76171182117838041390874820),(1225,16980091054),(1226,9408924972111030304961),(1227,117112082825309),(1230,9445818456958974992544),(1232,130300651741276),(1234,135252279746710),(1237,67626475364429),(1238,69827377856604),(1240,77380144848943670346776751),(1241,1026926273861558336),(1246,140204578291884),(1248,1148541614803255489),(1252,55531511914578),(1257,12416393256),(1258,14295203927),(1261,62128917061649),(1262,103366442541220),(1264,62128917102600),(1265,508960088904769561),(1266,222656809082886),(1269,67627213692996),(1270,12953559214),(1273,55531042111558),(1274,12349489325),(1275,12617809971),(1279,1148553160883396798),(1281,30238717452295),(1283,572025879736918108),(1289,9224480046622218576019),(1290,1148553160883421371),(1292,378324911237775366),(1295,123708950913159),(1296,132506655170733),(1300,67625804152854),(1302,26391030841369),(1303,7969952810475394572389),(1307,1153060605177241773),(1308,8892267488468502978696),(1309,572024230469492830),(1310,563012082338611285),(1320,12617973797),(1326,572019281996062758),(1328,132506252222647),(1332,9445746394417134698656),(1334,563017031214735420),(1335,9076870067985173766183),(1336,116556621946973),(1341,140750441873553),(1342,563003284902903825),(1345,2072790),(1347,12617810067),(1348,572025879736737840),(1350,109408319979558),(1351,140200686051463),(1352,9076811516241478590614),(1353,103366442164357),(1354,9445872513900143747260),(1359,14966317181),(1362,124807187726500),(1363,15235219620),(1364,53332421566486),(1368,247722171512832004),(1369,62129655119889),(1371,563003834994483255),(1373,9445881510652964102334),(1374,125906430869637),(1376,9445881522745175900343),(1377,1107986675685253270),(1380,68725986926624),(1381,828731058497036373),(1383,8892262976621531725960),(1385,572024230469533743),(1386,990910679573004421),(1388,1139540462862303355),(1389,4169428067157797052452),(1394,1085494519158907076),(1395,1080947483116970008),(1398,9445746394409080692769),(1399,1139543212245393585),(1400,463901000940683289),(1401,1148550411634647238),(1403,16577396900),(1407,609133602644441458769637146649),(1411,118211795779737),(1416,8302007727800624390277),(1419,633901773564598933445542281343),(1424,12483657775),(1425,3136320334185749331972),(1426,62128917086216),(1427,37783101318059662709833774),(1429,846777891794157653),(1431,563003285842878544),(1436,9076811514592278274198),(1437,80274080784516),(1438,37783101241479225107726340),(1439,558479892791279660),(1444,69822679752751),(1445,4685981958111746252841),(1446,62129655373872),(1447,8523620443),(1448,1837530776884428881),(1449,6936223496085327585305),(1451,288263915149049900),(1452,4612172457768974139436),(1455,120960709206212),(1456,33853944789827131569438764),(1459,22542136057878),(1460,35735805804561),(1463,508942496047636512),(1465,1040453574210543748),(1466,4685981958108659130390),(1467,7858736364898371633231),(1468,30239925477401),(1469,314474553042870632792453718086),(1470,37480722248671019093557292),(1471,27808430148951558582378502),(1472,15089819488501457166344),(1473,33853944789827131770781740),(1474,15089819488502061203481),(1479,3691192339),(1480,1031448024223228109),(1481,141304224686144),(1482,106115490046130),(1483,30226466282644251840389124),(1485,572010485097603104),(1488,9445818456958974992577),(1490,2555863417153749640113457493278761),(1492,72845455315073572302602373),(1493,1031430429889413293),(1496,33854018585804027250196524),(1497,463924642386993193),(1499,463926291654434857),(1501,125906363555973),(1505,9408771827179080302737),(1506,15089684372816524361732),(1507,74356280539203979342659716),(1508,454910296977645593),(1516,14429986870),(1517,69827176439887),(1520,16980090944),(1522,68725651284027),(1523,14905216937577322717223),(1524,968374535333232772),(1525,563012082607079492),(1527,572025879736918076),(1528,53330676416537),(1538,33853465129440271045066768),(1543,37480832969667857997201445),(1544,9408924972111030304974),(1547,59380406648917),(1549,563009333827764284),(1552,59380406231045),(1555,56629546901545),(1557,3959873574),(1558,68726255427661),(1559,46180696375300),(1564,68726725025851),(1567,118209782145156),(1569,84030527453301166380867602),(1572,12684107808),(1574,508960088569225241),(1575,972861642219069573),(1579,7084351460706658254912),(1580,12953559164),(1581,16980123831),(1589,59380540940356),(1590,454889953395154949),(1591,563017031214538760),(1593,8523595835),(1594,55531578957860),(1596,572024229395554372),(1597,53330877554705),(1600,12027736550504988786756),(1601,9076798002144061317270),(1602,55531042119757),(1603,8523726907),(1605,9298167939327409692882),(1608,508962289739964421),(1609,68723839295520),(1610,1819489987478298665),(1617,37783101318042068376133636),(1618,50583642480708),(1619,12819292332),(1620,1139540462862303419),(1621,69825498677327),(1623,636374026570292702559656312968),(1624,3505268729757827711052),(1626,1026939476592181380),(1630,1837521980522930254),(1631,9445872513900143394990),(1632,13221568582),(1636,1824027674583752780),(1637,1783495277937418316),(1638,4686035997458246058060),(1639,14967038156),(1641,563012082606932016),(1642,69827377618952),(1651,125901665017873),(1654,609138438938087785239549386760),(1655,1139543212245393572),(1656,9297717512285738139702),(1657,62126769381408),(1661,53331616104480),(1662,55529901105197),(1663,463926291318824992),(1664,68726255534157),(1665,4362444832),(1667,53327991848977),(1668,463924644199129120),(1674,216195324518277127),(1682,12349374515),(1684,18611443501404090506708285361907638296),(1689,55531042029576),(1692,9335043396577402855492),(1697,62129789476909),(1702,53332018831430),(1703,56630687957060),(1704,2576143351179480430227712962314284),(1705,972878685320454279),(1710,120960977641668),(1713,62128917299292),(1714,1085497268072390820),(1715,69827377815599),(1716,12282159236),(1726,62126970576913),(1728,563000535318634528),(1730,9224480049372071608498),(1740,9335137992517187502225),(1743,9445881521099398504670),(1744,441397847553171511),(1747,9194487876),(1764,35736879628305),(1769,9335137996365948010660),(1772,69827377766487),(1780,69827377897575),(1797,128108541542441),(1803,1108005919353659542),(1805,1148518522240155798),(1806,9335137994716412084412),(1813,7969880750134456926341),(1816,30829748465705265861550086),(1823,968379483134885942),(1824,8523251547150365376678),(1825,391835709717291015),(1833,117108324352147),(1838,8302034750497363517593),(1843,1139534415213011097),(1855,508963389520404559),(1861,4169428084752130580505),(1862,138003474981060),(1865,307043285955912527111399260236),(1872,139103322169557),(1875,463893304023654407),(1879,56630687506451),(1881,33539064520742),(1882,38085258954455229361668140),(1887,83569393803297),(1890,139103322218702),(1899,563017029335531597),(1906,563017029805154349),(1916,69826370789398),(1917,38386900045993434027507756),(1919,124809335447748),(1921,1080990362929848399),(1922,30829305680793252013326340),(1927,62129789739056),(1928,53332153065540),(1936,14161494171),(1937,3542193746401240399948),(1938,572024230469533775),(1940,572010484829167641),(1941,13195683086340),(1943,13503521126143398363185),(1948,1148550411634647206),(1950,9076870068535266394247),(1951,463926292795285545),(1953,463901001410486280),(1961,14631419981),(1967,47833453879321),(1969,27204041026120537960660996),(1974,25993934493259411985842180),(1977,68726725238869),(1980,26391030824985),(1984,69827377856572),(1989,17531453733450004876681220),(1993,14647174208971610841094),(1994,277317913642401565425711497232),(1995,572024229798355023),(1996,46184119066630),(1998,68725584339012),(1999,68726255476821),(2005,53331481591816),(2006,454917444944371744),(2009,29017540436006924584230928),(2010,563017030879060045),(2011,572019280452378672),(2012,43985028849689),(2014,62126769537065),(2016,68726725271643),(2022,68727060570157),(2025,30829748429675369062522886),(2030,69826572509254),(2031,35737282355232),(2033,8523409194030192042134),(2034,1157564208629399648),(2041,240189082819664412155060797484),(2046,53330676359185),(2047,1736791),(2049,39034273587204),(2050,9445881521099398504638),(2052,38085775490320789081276492),(2054,37936372719621),(2063,62127776047141),(2065,572025877991931983),(2070,1148550411634614455),(2071,8560329651539981819929),(2076,68725584339004),(2085,53330676514841),(2090,3221561349),(2091,88512363937800),(2098,132506252427473),(2104,1000293939306824141793743487026),(2110,69825095983126),(2126,56631157809239),(2133,508966136890007593),(2135,463918594066292761)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2749055 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3d0c00a8c2b1945 0x9940d38adb097e 0x1ae422783e2827b 0x8b432e85cb0d76) (w 0x11dc0e486950bde 0x1a2430b83f7081a 0x2bcc79c886706a2 0x21742dd8a211822)) (q (w 0x120c15c848710ae 0x265a09fc0470662 0x1aec35c830703ce 0x1a542f7865d0b96) (w 0x103423b82c90e9e 0x1a2430b838d0826 0x3044579886706a2 0x121c4468a210b76))) (q (q (w 0xac15c813f1126 0x4fe02383310906 0x2c943e1806301c9 0x2ddc21440e59e22) (w 0x3948068b970a16 0xb8c4c790ab0ba6 0x15dc42c8265086e 0x174198813f08e2)) (q (w 0x213209fc0470126 0x4fe09f81518056 0x4a20b6c3f510b9 0x15b406c89911982) (w 0xc9c0b58bb30f52 0x20ba0bdc599072a 0x339c0b58291042a 0x11c35888c90e22)))) (q (q (q (w 0x12ac5c884670056 0x3640cf846e838f 0x3ef41a688ef02c2 0x214c0b582651f9a) (w 0x25420f838d0397 0x339c40c88530892 0x71c293862310b2 0xf3c358817b10ae)) (q (w 0x11c23384ab1722 0xcc409f885302da 0xb0a0bdc09300ba 0x107a0e3c8ef14de) (w 0x22341d781a7054e 0xa8c6c241e38906 0x52c00786e51e42 0x285404a8c4f1786))) (q (q (w 0x11f20f3c6230d12 0x23e4247838508ae 0x107c1c681e701b2 0x25450f81e30c46) (w 0x207c0ba84490ad2 0x224c447852719ce 0x2e441e7816d02f6 0x4fc42984ab08ce)) (q (w 0x17401580930662 0x2f9c15f405d9062 0x106403440938586 0x4fe34b8bf102b6) (w 0x31c19e8a870465 0x11c09f884c82db 0x6e42ac413f80ba 0xa2c43481ed044a))))) (q (q (q (q (w 0xae4189813f05ca 0x1a5c7cb88590bd6 0x4fe4298599008e 0x5d609f825910ad) (w 0x23041d48191111d 0x17402386b102ea 0x9644594175827e 0x214409f81751162)) (q (w 0x2f6c0348bf0827f 0x1a634b815b0832 0x341a09fc13f0661 0x5b20bacc7b1f32) (w 0x37a442b85730196 0x214431880470bd6 0x22c209fc331027e 0x22cc18980d5205e))) (q (q (w 0x3d8a0b6c0471bb2 0x152c08c87ef00ae 0x38c554815b1592 0x26c307888c80af) (w 0x15c0718893111e 0xb0202bc04702da 0xa2c0f6819d1a4a 0xb9407185eb0626)) (q (w 0x4fc02b885902f7 0x844458405780ba 0x15c45b88b30136 0x15e09f805d02da) (w 0x56c04780a90f75 0xe545148248811f 0x29ec387811710ae 0x341c42682e51032)))) (q (q (q (w 0x11c3588aa9011e 0x18c402e813f01c6 0x333202bc85300ae 0x164421385cb1f82) (w 0x2a4424d8675071a 0x6bc06c8851094a 0x1a5c46884190a0a 0xc4c023853d0bd6)) (q (w 0x8d44fb82bc811f 0xb1c18383091762 0x101420c85eb011e 0xcc446886970dbe) (w 0x15c4268859008e 0x2bdc548408f80ba 0x40c267800e8137 0x1294292813b0136))) (q (q (w 0xb94428809b88ca 0x23e02b85eb011e 0xb0c14b839709dd 0x1b7c15f88ef0832) (w 0x2a6071869701aa 0x11c054821100d9 0x21640bd884d0a7a 0x23e02b805d011e)) (q (w 0x3f042e580d710ad 0x113c30387e90a2a 0x234436f8de90eae 0x11c2f5869703fa) (w 0x11a081c53d0662 0x64442841179bd2 0x11c358884d10ae 0x45e0818631022e)))))) (q (q (q (q (q (w 0x26e17285eb0135 0x1c141b280fd06c1 0x5c404d88ad0666 0x40c08b837305ca) (w 0x2a1c03b811e8137 0x31c2e583f30bfe 0x15cc06580d701e2 0x206442b868902de)) (q (w 0x38c5b486b110ba 0x18c405485eb0422 0x3c629e809b008e 0x10403b82e5103d) (w 0x80410e81c103de 0xda42fd84591afa 0x31c19e83eb150e 0x1ac42b980cb01ae))) (q (q (w 0x10631885eb008e 0x3c4020860f10ad 0x15c047809b01c6 0x33545d8404180ba) (w 0x67c0ac89211926 0x1ac08c80db034e 0x48446840578ef2 0x1de34b8fdf1926)) (q (w 0x36c0ce8f3910b9 0x1de403b806b0232 0x11c2bb80570b32 0x162c35d405790b2) (w 0xaf433482970d7a 0x3d0c1048251068a 0x215c03581a715e2 0x2ec40cf8a2c811f)))) (q (q (q (w 0x335420c8309068a 0xcc434b85510dbe 0x15dc047859900d6 0x33cc02bc057008e) (w 0x11c0838330811f 0x2144119849e8137 0x3de40be880f10a6 0x994047815b0136)) (q (w 0xae41a182ed00ae 0x15e02e810f0082 0xc42047c0e316cd 0x42bc42b403d807a) (w 0x1a2430b82748137 0x217206bc5bb116e 0x16ec81780d7047a 0x23c0ad84830136))) (q (q (w 0x23c0ad803d10b2 0x10402e804700ae 0x1fb43e3838e80af 0x248446886111006) (w 0x67c0ac869719aa 0x2ec06d82bb034e 0x3e52047c06b0232 0x2bc47a181a30412)) (q (w 0xdf204dc06b034e 0x7c13c80ab0f5e 0x3d0c04d80a71f72 0x1a5c03581a715e2) (w 0x11c4023808f10ae 0x2d7a00fc3310aee 0x11c024875d1296 0x7e00f833110a2))))) (q (q (q (q (w 0x12625284cf10c9 0x83200fc01f10b1 0x7a030caf100c2 0x10402b8047020e) (w 0x3e4c665408f80ba 0x26e47b88d10356 0x15041f18c730f09 0x10dc4f1898f0136)) (q (w 0x31bc3ab8cd504fe 0x214a04dc06b0d2e 0x1194347809b0092 0x21442cc8047003e) (w 0x1740208057011e 0x9e404c401f8662 0x9e47dc40499e46 0x26b40fc8b6107ae))) (q (q (w 0x33546ec80490d2e 0x1a5c238857700d6 0x23e02380e320fa 0x4646378dd91f65) (w 0x23c1f2806b19ce 0x15c020869720fa 0x11c02e801f01c6 0x21344ca885c811f)) (q (w 0x42bc42b88590906 0x7c0208057011e 0x174c5ac409980ba 0x12041298b9709ae) (w 0x263c16b8369003a 0x2aa421b8b250962 0x120c08784710a7a 0xb54857806b01c6)))) (q (q (q (w 0x7c04c8853003b 0x11c02e804100ae 0x2bc40c409b8aee 0x213442e86890e0a) (w 0x42bc047809b10ae 0x1ac08c815519ce 0x15c00f809901c6 0x157a00fc05d0082)) (q (w 0x2c441a40418e0a 0x5c5cb40578506 0xe541de8d4f0736 0x21f421b848b05c6) (w 0xc1c07580c710fe 0xadc55388530542 0x254402580190566 0x1ac423885770056))) (q (q (w 0x214441885eb008e 0x7ec418401780ae 0x7c428884b0097 0x17659390aa80af) (w 0x204a047c01f1095 0x6546ec885d01ee 0xa7c023801905ba 0x15c04788531062)) (q (w 0x25c24a80c880af 0x1ac41ab84ab060e 0x1402b88310133 0x7c00b8047011e) (w 0x1cec3a38c42802f 0x324c08c877f0176 0x1ac00587791fbe 0x41455e8be880af))))))) (q (q (q (q (q (q (w 0x213416c8bab0bf2 0x11c402b829f10a2 0x5c0478283008e 0x44c42b401f803e) (w 0x218442e409b8016 0x215c42c884d063a 0x26c03588571d16 0x23c0028283003e)) (q (w 0x29e2bb8471002e 0x216408981550ae1 0x15dc42b8853109a 0x2172057c00508e2) (w 0x20646f482d90082 0x1442b8853109a 0x26c05380af19ce 0x7c2bb8471000a))) (q (q (w 0x11c00b808f0506 0xc1c75f834a802f 0x26b200fc5e307d2 0x23e20880478596) (w 0x211c00f885b02d2 0x5c4e98839000e 0x102204dc3130bd6 0xf2a053c3130bd6)) (q (w 0x2be02881f509f2 0x14ea058c3130bd6 0x2c4063c00f00f2 0x17ac4078af709f6) (w 0x42420840b18626 0x20e44238169135a 0xc4c2f580170162 0x1c04d80a710b6)))) (q (q (q (w 0x274c418409b802e 0x28dc0dc82aa814f 0x2c602881f500e6 0x13dc03981bb1325) (w 0x2c400780c700f2 0x26ac7494073901e 0x10dc3eb860111c6 0x213c5a7885910ae)) (q (w 0x32c42e80170aee 0x29c2f5885b00e6 0x14f41a1809b0e2a 0x23dc0fe816680e7) (w 0x238c42c40b18d62 0x131c42e869710ae 0x26c05380730d62 0x20c404d80170076))) (q (q (w 0x1ce20588d08077 0x26e45080c31135 0x359c7728f971a51 0xcc45f2869707b2) (w 0x18c442d809b09c2 0x400c55840c9802e 0x415418580d796f6 0x3240ac855111a2)) (q (w 0x18c42bb809b017e 0x268204dc01710b6 0x17fc03b85830a82 0x1a5c46886df0832) (w 0xcc42cc8631002e 0x81203bc85b0136 0x1c03b409b9952 0x30c42e4077802e))))) (q (q (q (q (w 0x5c31880c9800e 0x3ae2f18d6510ae 0x26a064c0c910ad 0xab434f861b1326) (w 0x178c07581950192 0x212c00b863100ee 0xb1203bc8510076 0x13844d6892117ca)) (q (w 0x17c82a80d68137 0x106418483c3113a 0x15dc34b88d10162 0x3caa02fc01710b6) (w 0x67c59e80b1860a 0x42ac4c7813d1d6a 0x10dc51e9055080a 0x63c1328f0f17ca))) (q (q (w 0x216c02f88a11192 0x213a02fc017000e 0x415480140c9802e 0x2df459f8d4d05e2) (w 0x10dc05090ab05f2 0x1f5c050c2650d62 0x15dc06488591f7a 0x1dc01d8b4f00be)) (q (w 0x212c00b800710ba 0x11e02383b28077 0xee418803b02a1 0x2a94028843d1325) (w 0xc4c4848dd3018e 0x3ffa02fc5eb101e 0xee01d8077802e 0x14c2a68b811979)))) (q (q (q (w 0x67433081d10842 0x321c75987b30bfe 0x1a43898b3f05e6 0x7c1278b490416) (w 0x43c29e834d0696 0x18c40ad8343000e 0x5c06483130bd6 0x7e01d884b0662)) (q (w 0x35e00180070389 0x35c43a8f291105 0x1ecc79740d7800e 0x161c1798c87034e) (w 0x56c1a6834b192a 0x279419880eb9016 0x18c40ad80c901da 0xec00b80d7003e))) (q (q (w 0x1804136401f9096 0x1e3c5c081b300b6 0x332465e87730e3e 0x321c75987b31996) (w 0x137c59f82f318e6 0x9b202dc20b09c2 0x251c4f28b510f1e 0x37c02d854d014a)) (q (w 0xd2c5c78b490416 0x56c1a68b9b039e 0x296064833100b7 0x56c1a6826501d5) (w 0x3ac62688c881d7 0x32405280ed13ca 0x212c0ad8017000e 0xec00b80d7003e)))))) (q (q (q (q (q (w 0x29600b82ea803f 0x15242a685091705 0x33bc42640d78f66 0x32427080eb90b6) (w 0x11a078c5eb003e 0xc4c07880eb0d2e 0x11e00f80c90bd6 0x2945f08b931269)) (q (w 0x2de2052c01f09ae 0x2f6c5b08ed70cde 0x7e44d680d7169e 0x18c42bb885b0d2e) (w 0x3ae052803b0192 0xf1a078c01f1099 0x197c4a386211ea6 0x153407687b30842))) (q (q (w 0x5540cb40ed9736 0x1a9407687090636 0x20431482050d2a 0x33bc5778709032a) (w 0x29407585e301e2 0x11e01d80c9008e 0x2172052c5eb0c05 0x212c00b8007008e)) (q (w 0x1c7c80681de808f 0x1f0c446863516fe 0x2d3c6f489210356 0x17542e98273171e) (w 0x223c47b89ad0d2e 0x14f4449814f1122 0x292075c017000e 0x216c34b83b3060e)))) (q (q (q (w 0x7c02380c901d6 0x5c003885d0076 0x2dfc806871e814b 0x21642e986350f86) (w 0x2d3c4908bdb0356 0x23dc4d681f9171e 0x7c42d8a710d2e 0x5c01d80c9008e)) (q (w 0x5c003885d014a 0x2f84301884c814b 0x11cc7dc40eb8bd6 0xf1a076c859086e) (w 0x2aa078cb9b0d5e 0x1d9c42b85ff0f02 0x332c1c680611d26 0x12cc0ea85050a12))) (q (q (w 0x358c4f08cab12fe 0x15dc428806b086e 0x43c00186b10a7a 0x29407580ed10b2) (w 0x7c02380c9002e 0x5c003885d0076 0xda47ce401f9096 0x11e099898c8077)) (q (w 0xb8202fc9d300bd 0x1c1c0268ec50882 0x7c02f883d009b 0x30a02fc85b10b2) (w 0x18602f80c90006 0x1284052c4a90271 0xac42880611112 0x324001885b003e))))) (q (q (q (q (w 0x50c061883680c3 0xc00f8061107a 0x13ca030c05f0192 0x22cc42188a90952) (w 0xc00f805f00c2 0x29445b405f8192 0x3f94001885101ce 0xcc4234061803e)) (q (w 0x5c030883d019a 0x17c064885b003e 0x324001805f0776 0x203c05780c68067) (w 0xc4c2f5859913a6 0x7c429405f9062 0x2be0a4896280c3 0x182c15e84190651))) (q (q (w 0x1b6c34b83d90c1a 0x69c0038003074a 0x18405780170056 0x17e064803300be) (w 0x106433782970b11 0x309c15e8d670e7e 0x20c2057c697034e 0x40e46a8405f80be)) (q (w 0x31e48f844f1f02 0x3b5c2ce8af71301 0x3c0c20c80c7084e 0x234449085050c1a) (w 0x15dc24183bb0d2e 0x17ac015888f0b32 0x324001885113a6 0x31e02f88430066)))) (q (q (q (w 0x15dc00380af1191 0x210c015888f002e 0x324019805f018e 0x1b7c4c98ad88067) (w 0x1a7c15685ff0c36 0x2c8202fc0170bc6 0x1c1c05240c786f2 0x812066c85b014b)) (q (w 0x5c51085830c36 0x39c066884081cf 0x178c38388510102 0x215a066c85b0006) (w 0x17ac4e98af709f6 0xc24185811c81cf 0x3ae16388d11242 0x3cf4075822d0391))) (q (q (w 0x3b649085ff0b62 0x385c5b9819906a5 0x16ec25480f90a4a 0x3b207bc68f07c2) (w 0x215c2b985bb0d1e 0xcc03080cd01ce 0x3dc0ac40cd8192 0x3240018033019a)) (q (w 0x3dc44640cd80c2 0x1840158033019a 0xc1c09681d6819b 0x3ac1638251033e) (w 0x3b600b81b481cf 0x32400180cd10a1 0x13940638936819b 0x26b47b98c39079e)))))))) (q (q (q (q (q (q (q (w 0x23442e585e5080a 0x24842ff85830832 0x1a5c5108573002e 0x722063c68f07c2) (w 0x3de2d88f3d0e42 0x1ba2066c0cd1061 0x3e42928b39095e 0x100c34784a90ae6)) (q (w 0xc45480fd8952 0x2304064884300c2 0x131a081c0cd0066 0x364641410593a6) (w 0x440828ab101ce 0x234420c85050dd2 0x1a3c081885b0d2e 0xc1dd88a90952))) (q (q (w 0x2304421802b111e 0x3240198061019a 0x33606d82c28067 0x8b4759820f16ad) (w 0x6740e48f8103b2 0x160c79e85b10b96 0x1a3c2dd8573002e 0x1a7425b86e081cf)) (q (w 0x184026885a8207 0x213c0bb808e809b 0x134198801f002e 0x13624185eb0626) (w 0x23e0d385770199 0x23c42b805f10b5 0x215a02fc4830662 0x15dc42780c7015e)))) (q (q (q (w 0xcc026805f002e 0x1472026c0ed00b2 0x134426805985ca 0x23c019405f80c2) (w 0x22341ad8890815f 0x336010885a818f 0x13403080af018e 0x17a057c03300be)) (q (w 0xc0a047c033011e 0xf3c1e88ae50076 0x186c48b820506f2 0x1ac66a80e70bfe) (w 0x15cc51083e10d1e 0xee241801f111a 0x5c2c185bd01ed 0x31e34785bb0ae6))) (q (q (w 0x19341e784d10eb9 0x8141b183790c92 0x23f4063861b13da 0xf84347852502e2) (w 0x1c3442b85731442 0x18404780c90076 0xcc02f80af009a 0x216407684830662)) (q (w 0x1ca40d480aa8067 0xee06880cf0eda 0x2dd2019c0331095 0x11d2026c1a701b6) (w 0xdac3fa863b0bc2 0x6b449b8723085e 0x1cbc333869d0722 0x321c6a188e31fba))))) (q (q (q (q (w 0x314030405f8c02 0x334426408f9062 0x37a402f884e8157 0x17e01980170aee) (w 0xffc28a89470fd1 0x37c332869d0b3e 0x180477c86df12e6 0x17c0558060815f)) (q (w 0x17c6f4803280bf 0x30415f405f90ae 0xa5c184898d0eaa 0x261a060c937078e) (w 0x6741db83cf039a 0x16bc2d8838d0742 0x1a3c24185ff0c0e 0x3be46438f8a818f))) (q (q (w 0x31e2cd80c71a86 0x57c10282a118ad 0x224440f816f0316 0x23c00f8d7d018e) (w 0xa41b485cb0726 0xfac1c380250022 0x18400b85eb0b22 0x32c19e80330c62)) (q (w 0x1f22014c05f0ae6 0x17ec0ff84d50856 0xcf41f580290d62 0x15cc34780cb0b22) (w 0xcc31885eb00be 0x1e9c42b40298db2 0x3f402fc0290066 0x23e42d883100c2)))) (q (q (q (w 0x3ef41a6830716a5 0xa4047803304ca 0x31e2128fb6811f 0x32e3af816502f1) (w 0x37e12e82530f05 0x59433882bb0231 0x2c8c3e1875b0d3a 0x407c0bf842f0e3e)) (q (w 0x28b40d2819f0f06 0x1ac06f80c71ef2 0x23c05540c78196 0x40341dc408f80c2) (w 0xa642c6800100c6 0x42ac16284bd0ce2 0x113c03e87bd0f8a 0x3ef47e6834d0612))) (q (q (w 0x234454486090a0a 0x18c42bb89210e22 0x1ac403084830db2 0xa447182650686) (w 0x18e019808f0d2e 0x2cf483882bb01b5 0x34426e84bd0196 0x25d449088d1199a)) (q (w 0x18cc31a8cec8157 0x234466685ff1f82 0x1ac34b8c6f1242 0x29a407c837a81b7) (w 0x12a40b58711103e 0x1ac434788310056 0x339c06d86310db2 0x7c02f85730d1e)))))) (q (q (q (q (q (w 0x23c03080290906 0x3a00fc0630066 0x7c07640298546 0xf142418331003f) (w 0x7e425801f002e 0x65407a40338506 0x17e045899313ba 0x22c5e387cd197d)) (q (w 0xb744bc81470952 0x7c349829f1776 0x26b2030c7070102 0xb7402f406381ae) (w 0x42c418801f0d26 0xf1a02fc85b003e 0x1ac04f86530076 0x2c5cd80330aee))) (q (q (w 0x214c00f805f0192 0x1600f800510ae 0x16002801707b9 0x18842e2867d197d) (w 0x11346cc865f1d8a 0x1c1c1278263102e 0x2c085834d0a4a 0x178c00f80330d26)) (q (w 0x5e383808100c2 0x3b1433e84410b89 0x7c3498e1d152a 0x2bfa01dc5e30e0e) (w 0x197c0a984211e42 0xbbc65382450486 0x93c01d831f1326 0xcc349800b053e)))) (q (q (q (w 0x42c38380810bc6 0x5c1a68525003e 0x216400f800b10b6 0x100400f4005800a) (w 0x16002803304ca 0x214c34b84e100c5 0x2c06487790aee 0x100200bc033003e)) (q (w 0x7c00b803b84ca 0x2f1c72e40178066 0x1a4c14f8bbb05ba 0xb740a38a9f003e) (w 0x5c418801f0d26 0x279475380ea802f 0x1dfc3b381870f06 0x324c3bc857701a2))) (q (q (w 0x2c06480171fbe 0x279202fc033003e 0x61c02f82651a2a 0x3443bf87830ece) (w 0x5c3bc8c931fbe 0x7c064800b0aee 0x1424183310066 0x16426807710a2)) (q (w 0x1400f895b10a1 0x1e94094400580ee 0x3e41c48ffd09fa 0xbb45838045094e) (w 0x32d200bc005014e 0x2c1c25380f91c56 0x20c400fc00508ca 0x5e428884f002e))))) (q (q (q (q (w 0x85c1c68bb71119 0x7c667849b13a6 0x20dc02284a701f2 0x222c21a8885110e) (w 0x368200bc005002e 0x15bc6848c731962 0x2b41d48b3f1f56 0x2d241058069117a)) (q (w 0xdc5f8834b171e 0x118a00fc00502b6 0x27c6398da10f36 0x215459f856f1f5a) (w 0x2e3c5a48b4f0752 0xdc825834d1a06 0x7c358800502b6 0x214c42680171096))) (q (q (w 0x7e16d89a4802f 0x42c349804b006e 0x6341594033800a 0x5e019801680bf) (w 0xf9c65385f30599 0x2142019c2db053e 0x1a4c05c4017802e 0x5e00b885280c3)) (q (w 0xf0a031c037106d 0x1a62e68fcd1872 0xe242a68025025d 0x11425384d7086e) (w 0x5c4188943160e 0x37a41d44025800a 0x98412a884b06b2 0x9401b815b069a)))) (q (q (q (w 0x21444278005002e 0x182012c84d10a6 0x11600b80250076 0x18402280631111) (w 0x116002802503f6 0x131442d89790065 0xd5c1838b6f17de 0x14452800b1076)) (q (w 0xcc03488aa80c7 0xdc16d805f1ad2 0x221c45288a300c6 0x5c012829f008a) (w 0x260c6434017800a 0x34e43704025967e 0x4a019c4d70a82 0x272422e88d70a86))) (q (q (w 0x1a60028854808b 0x33ec5a485e90049 0xd341a58d030ca6 0x49a012c371169e) (w 0x554147807780f6 0x274c07c8069004a 0x7940f485fc80f7 0x1e9415b81270312)) (q (w 0x2f6c18385ff07fa 0x138447b89210e26 0x1b6403d86b10d2e 0x144e9801701f2) (w 0x1ee425883110b2 0x67c82a80b10585 0x20606180bf01d6 0xefc18381d30691))))))) (q (q (q (q (q (q (w 0x15042a28033130e 0x1a41b88025008a 0x1ec00b808110b6 0x30b466640259096) (w 0x1ee464040339f3e 0x14543ed87e3190a 0x34e437086df080a 0x1161b884d70206)) (q (w 0x2062012c02510a5 0x274c07c87a500ee 0x2ec009407793b6 0x32441b882f91562) (w 0x26c42d80a1086e 0x943eb80771f7a 0x212c4188017169e 0x16c425401390a6))) (q (q (w 0x4c4298005006e 0x16743b84013802e 0x34cc1cf8eb3190e 0x280c5a480ad167e) (w 0x2e3c1a6834b1a06 0x4c426401786e2 0x332c0d5871e8027 0x1a5c47b8c2d03f2)) (q (w 0x3c2012cb8f01a2 0x16e28784df0a82 0xd2a03bc2dd1061 0x42c1688ca705be) (w 0xa7c025803705b6 0x14009800b0d26 0x4e428884d10a6 0xb9413e818903d5)))) (q (q (q (w 0xa2c384835e80f7 0x62447e40818636 0x3a040c6270102 0x173c158408f89ee) (w 0x26e172829f0d26 0xcbc47e81890449 0xa24137835d0b86 0xbc0ba80831032)) (q (w 0x23c00282e50686 0x316449e885b0102 0x4c109809b05ca 0x112c17b808c811f) (w 0x16dc38780b50caa 0x29ec144809100e2 0xbc0ba80831032 0xbe17283430012))) (q (q (w 0x24dc3aa8b8f008d 0x176c1b48c79078e 0x8b426d84e3132e 0xc1c4f686bd1f02) (w 0x2154425802f03c2 0x26c232869705ca 0x213c00286d90d62 0x214c0098213011e)) (q (w 0x11e01b8212805f 0x214c01780050026 0x1c61098012805f 0x2154270802511a1) (w 0x96002834310b6 0x34e451d82730ee1 0xefc26b805b006a 0xdc4595843713e6))))) (q (q (q (q (w 0xc6c034808110b2 0xb940178071004a 0x214c0098bd90026 0x214c0028046804b) (w 0x1940678bc4805f 0xf1c3b08b8502ca 0x940178012808f 0x37641fc801390a2)) (q (w 0x264c0f040138026 0x9616d81b7037a 0x66a017c0391121 0x1a1465a405b93ea) (w 0x20fc2d4887a80cb 0x34a038c0051116 0x38c77c88ef04b6 0x4e00988528103))) (q (q (w 0x31b4338845f1289 0x20e392877d0306 0xd32046c0dd16cd 0x1b7c5a482350222) (w 0x5ac077408f8d2e 0x4c04dc4ab13a6 0x4a04fc005107e 0x29442c40a1818a)) (q (w 0x214442d88310026 0x4c3838b16814b 0x2860508850815b 0xaf400a80311ed9) (w 0x9440cf81db03ae 0x29403980eb01a6 0x1664248401580d2 0xb4c46880eb0a0a)))) (q (q (q (w 0x3fc16e8fdf0116 0x12a414f800b0d26 0x12a400a884b0026 0x214405080a50026) (w 0x11044d840159062 0x264c3838ec50d9a 0x542018c99304f6 0x216a00ac831002a)) (q (w 0x22e00980738dce 0xa3460b85cb0159 0x1cd426b8031089a 0x213c42d80170716) (w 0x1a400a80130116 0x4c1c1885a802f 0x22e0ab8dc88063 0x321460281031949))) (q (q (w 0x1ac5e48371073e 0x5c018884f0116 0x1a400a80130a7a 0x2adc1108122802f) (w 0x116c081856f01a2 0x23c61680c101d6 0x106449088d1080a 0x540348b8f0d2e)) (q (w 0x126c15d8a8c8063 0x6bc25e80d90ce2 0x15bc6b381b10182 0x248446884050a0a) (w 0x129403486970832 0x4c00a8031109e 0x215c06c8fe28117 0xc4427808b01a6)))))) (q (q (q (q (q (w 0x1a400988d10a0a 0xb6c1584017802e 0xe0c43a4031853e 0xbbc0db89928117) (w 0x23e14f83e70062 0x28600b885b1096 0x1ac052c0cf068d 0x33c400586f701a2)) (q (w 0x22a056c0051102 0x22e29e80ad06ce 0x34403583710149 0x284045884b0016) (w 0x5c03480150026 0x4c18688748117 0xca052c0610143 0x294019c0130a7a))) (q (q (w 0x29600b808b00d2 0xcc00a80570141 0x22c00b8069014a 0x1dd42928144802f) (w 0x14f41d884a5133a 0x303a045c0130942 0x135c60b8555194a 0xe7c2108c85081e)) (q (w 0x8402c806b1792 0x12840458371109a 0x1a400b80150026 0x1c345d0884e802b) (w 0x22e0098017109a 0x54045803300d1 0x264c71f8ac2802b 0x21cc34982db0062)))) (q (q (q (w 0x5c42640319122 0x13042b8884a802f 0x54009853d002e 0x93c2a9401590a2) (w 0x2c08c834d00a6 0x1a440df82d301b2 0x216200bc29f05b6 0x17647da4015802a)) (q (w 0x5ac25580ee8067 0x4c24181b500a7 0x22e4188015014e 0x16741498315205d) (w 0x38c77c82c31ebe 0x52050c4830202 0x212c040c0690102 0xb6c00a80a1014b))) (q (q (w 0x29e04582e5109a 0x28400b809d0525 0x19c204ec0150906 0x1dfc22f84070efa) (w 0x359c0d089371df6 0x1e5c040856f0362 0x1a400a8c930d2e 0x294005801710ae)) (q (w 0xeb442d4017813a 0x120c050c53d013b 0x4c28e884c814b 0x5e04580a7002e) (w 0x3c4fa886f1ca5 0x52045c05f03c2 0x144c05940a787f2 0x1dc425801511a2))))) (q (q (q (q (w 0x902056c017014e 0x4c46a9812b0236 0x20c400284ab02d6 0x120c0da8013015a) (w 0x101c04140ad802a 0x15bc0d881a11df6 0x1dfc00a869700d2 0x23450c40838f06)) (q (w 0x20c046ce431c62 0x2c7218fdf1926 0x1a434b87970006 0x2044258081002a) (w 0x20600b80a7015a 0x20400a80a50025 0x2960a888308107 0x1efc04940a78102))) (q (q (w 0x41f403588e519aa 0x24e00a806901c6 0x31d4791866b2045 0x24c0c081f910e2) (w 0x1a5c00980030a7a 0x5403480e320fa 0x298442640159096 0x20c0538013002a)) (q (w 0xaca00ac0170102 0x216200bc00500b6 0x16e3d38015802a 0x8c15a83171e41) (w 0xc94094814d0d0a 0x1a3c5b983a71232 0x258c02d88570806 0x5ac25480c501f2)))) (q (q (q (w 0x2a0c41880130a4a 0xd2a040c84b10b6 0x4c46888f715da 0x13dc37488568107) (w 0xc1c00984a913a6 0x22e420184508127 0x42ac0b085cd0146 0x55403e85690aca)) (q (w 0x14140498265069a 0x20c46886090616 0x18c429e8de91242 0x1400984a9002a) (w 0x5431886b10e22 0x20442886d90686 0x18c00a40819062 0x12e040804b0102))) (q (q (w 0x18e00a86310731 0x18c42780af10ad 0x12c00a80130a7a 0x206086801280c7) (w 0x11423a822311ad 0x54009853d060e 0x3c14161404586e2 0xedc1df8035022a)) (q (w 0xd61b88b8f03aa 0x18dc31c89eb0dbd 0xd2c1a48255006a 0x2044278371008a) (w 0x2e3c42d80630b32 0x212c00a804b00d2 0xf54022884e806b 0x216c0348fbd171e))))))))) (q (q (q (q (q (q (q (w 0x54009853d00b6 0xd6425804b006a 0x1fa428a82851f81 0x18243038551089e) (w 0x14f46f488d11242 0x1401a80150026 0x33cc047885a806b 0x11601a800b002a)) (q (w 0x3de202dc0610069 0x22641e680d11946 0x54009853d044e 0xddc02b4063800a) (w 0xbf41848fdf00c6 0x16c1328a89069e 0xae4005804b002a 0xd64288045006a))) (q (q (w 0x222c1d1802110f5 0x2132022c005117a 0xb940e1404b806a 0x61202bc8731102) (w 0x12a02dc7230ec6 0xd402b8013019a 0x2a4c03d40578026 0x30fc01885cf048e)) (q (w 0xb6c34982b910c6 0x18e52e80148063 0x18c4268c5b1185 0x15c018819d037e) (w 0xd400982ff008a 0xc45a5884a8063 0x4c01a8045002a 0xe346d3812880af)))) (q (q (q (w 0x5ac07c89631366 0x20dc2548e67061e 0x14009885b0042 0x14f408683b080c7) (w 0x19943ab407b85fe 0x32c06780c70f06 0x206009853d002a 0x33c040822318e5)) (q (w 0x1ec37b83230866 0x18c02580211186 0x5401882ff0c62 0x4c29e8035008a) (w 0xba4425800500ae 0x8601a801305fe 0xc60108de90029 0x215c009810d109d))) (q (q (w 0x541728acb0062 0xc6010804b00d2 0xd407d804d0029 0x43444c4045800a) (w 0xc8c05580050026 0x3ec43d80451172 0x5431880130a7a 0x140188021006a)) (q (w 0x12e01a80a4808b 0xcc7b980d1008d 0x3c9401a80130a7a 0x5401086970b9a) (w 0x1247e088d08067 0x4c29e803300d6 0x281c34b85cd1e4a 0x8401880450096))))) (q (q (q (q (w 0xba2010c84b002a 0x864288021006a 0x27c44c403187f2 0xce00280210006) (w 0x19b40008fd30579 0x9e463a857f00b6 0xc2418586091df6 0x26b47c0892111a2)) (q (w 0x37a434b80210b9a 0xca000c031002a 0xc401080010152 0xc2403e805c8003) (w 0x14142888fbd069a 0x24844688a890c12 0x84009800104ca 0x5431883430e22))) (q (q (w 0x212c36c80310d62 0x31d43fe88d08003 0xc42e6869715a6 0xc1c52880150042) (w 0x1a42e689ad1f02 0x4018801505b6 0x5f403b82b68067 0x1dfc04687730af2)) (q (w 0xc1c1848fdf1bd2 0xcc13282fd069e 0x5400082b90016 0x601880210006) (w 0x139c5ab827919f9 0x3c9400980030a7a 0xc42e6869715a6 0x41f417880150042)))) (q (q (q (w 0x17347c0800101c6 0x2940108031002a 0x4e425800100d2 0x414f8b951099) (w 0x1a45f783070026 0x782000c0150062 0x419840138b9e 0xac427b8064802b)) (q (w 0x52010c00513a6 0xf4a018c85b0072 0x97c49b40338002 0x3fca01ac4db07c6) (w 0x29f401a85491b02 0x15bc6498cff1a12 0x93484e403582ba 0x58c211843701d2))) (q (q (w 0x42b78d01006a 0x214c04d8830806b 0xc1ef8033006a 0xe0008069002a) (w 0x212a01ac05310a5 0x35442540038006 0x284a001c0150006 0xb3a022c00f1012)) (q (w 0xf9c012868d066e 0xb6c14f8355115a 0x1a3400f40258002 0xe46b480011196) (w 0xb6c02f8061004a 0x217200fc003053e 0x1a3402240258002 0x6f410f82ce808b)))))) (q (q (q (q (q (w 0x1ac4012868d008a 0x15d41a1805f003e 0xc16d829f0b32 0xe00083dd000a) (w 0xcdc0c4823b13b9 0x6f416982cf007e 0xb6c14f805f008a 0x1e94093401f8d1a)) (q (w 0x17c28288f9017a 0xbdc10282a1142a 0xc5434489d303e6 0xa8c04540458c2e) (w 0x1e402888f9001e 0x81c4b3404793a6 0x49c12a86c501b2 0x30e43d28cd309c6))) (q (q (w 0x205421b82e30976 0x11442c87170b9a 0x14f442b8855008e 0xe442d80030686) (w 0x9400389d3002a 0x1c4e98035000a 0xbd201ac831004a 0x3f0414e404582b6)) (q (w 0x6c11f84610fc2 0x38c50187ef185e 0x402200dc0010b9a 0x190c5a688ed085e) (w 0x3c8a023c001068a 0xdb433386990aae 0x11c60d8a6d0d82 0x215403685cd0036)))) (q (q (q (w 0xc02288530552 0x94003800d08e2 0x401a801501c6 0x1a00dc84b000a) (w 0x42ba88c5003e 0x6241594035800a 0x6fc7208025066e 0xa7c0018343006a)) (q (w 0x8ea001c01b05b6 0x203c157800f007e 0x213200dc2db053e 0x29ec41440358006) (w 0xb9438180f301aa 0x212c0718d0710b2 0x344288035014a 0x2c9201fc0250006))) (q (q (w 0xf8a022c3750672 0x10141358b590f22 0x18ec11887dd047e 0x17346838cd3008a) (w 0x216c42580e310aa 0xd400a80390426 0xf7c01f84370006 0x223201ac001000a)) (q (w 0x21cc41b80d501e6 0x2224447809b0006 0xc012800d10a2 0x216402c8852807f) (w 0x401a83df007e 0x34041ba88de807f 0x3abc635839d072a 0x1162e6856f1cfe))))) (q (q (q (q (w 0x11e5f5866d057d 0x4022024c4250535 0xdd411f804906da 0x1160718045008e) (w 0x862558a2f0041 0x19c1ba832d0655 0x11441b40479afa 0x222c01785cd0042)) (q (w 0xc444888710e6 0x94006803507be 0x860028001007e 0x11631d85ff00a9) (w 0x173402088230876 0x400683b51146 0x2b9c0224049800a 0xac318883d0082))) (q (q (w 0xae17280690b9a 0x11c3ee825716b1 0x214c02088191566 0xb9400180e30b9a) (w 0x124034802b1096 0x3401082e5013a 0xfc01a80250006 0xcdc0c4801a8007)) (q (w 0x1a340df8e4105a6 0x6e16d829f00be 0x15d400f8a8f0025 0xc16d868d0036) (w 0x4002802507be 0xc23880068007 0x41ef4003804a 0x6e2ad8aba8027)))) (q (q (q (w 0x49403a806f0ab1 0x1bc0148016803f 0x86001812500ea 0x90465a80430e91) (w 0x16040274029800a 0xfb405a8e8d1dfe 0x185c344881b0122 0xfb405b402b8896)) (q (w 0x394c09a847f01c2 0x49c015800f08d2 0x394a015c44b11f2 0x2dc00780e1026a) (w 0x112c01583f11036 0x185c34489ff079e 0x112c044400f91f2 0x2cec0a5402b850e))) (q (q (w 0x14c46ae84c91ca6 0x24340158389079e 0x3e00288f9001e 0x3c1e484450451) (w 0x3c00f8028801f 0xb200fc6170d12 0x1152015c381010e 0x3840e48085195e)) (q (w 0x285409b8d9f121a 0xf3c29886a913fe 0x2430b86890756 0x28545d4402d8006) (w 0xb42228539012a 0x1a2400f80750056 0x84014401f8c2e 0x3e30b8689001e))))))) (q (q (q (q (q (q (w 0x7244de858108a9 0xb42258a39016e 0x2430b86890756 0x64c5678003121a) (w 0x7c0078023004e 0x215c7fe88190f4a 0xa0400684871062 0x212c001802510a6)) (q (w 0x5a004c02503e2 0x3e001800500ca 0x2ec01b8fab0eed 0x14001806b0232) (w 0x21e4071837e803f 0x4456a84d7003e 0xbb41158119001e 0x43c1a1800d0962))) (q (q (w 0x94001800100d6 0x312415a400f8012 0x386c0ce81d902fa 0x1ac012811901b2) (w 0x3c005829f0012 0x19f464540098006 0x4600480a4801f 0x1a2480287ab001d)) (q (w 0x1c0c19990af10ae 0x34258884d1096 0x21440018039021e 0x240128011001a) (w 0x1ac18e884c801f 0x2400780110006 0x216400083df004a 0x4c1fa88308013)))) (q (q (q (w 0x71a007c009004a 0x185c3448d9f0cf6 0x38c857852b10ae 0x5442580030e02) (w 0x460048025001e 0x6742f6873903b5 0x386c31f814120ca 0x382c295833f0436)) (q (w 0x364346829f0e02 0xc035800b0232 0x94007902d000a 0x2232009c0090022) (w 0x4445802f05ce 0x245482b401f800a 0x8608782d90ae2 0x2144010902d003d))) (q (q (w 0xc15c806b001a 0x4c008802507be 0x260008009001e 0x5cc58883370035) (w 0x2644fa8017012e 0x12ac00c82dd028e 0x3e001868d053e 0xa004c00910b1)) (q (w 0xf42994011989a 0x4001801106fe 0x4462688788023 0xdc1bf40118006) (w 0x4e0008003000a 0x212a00bc03b0005 0x141da4019807a 0x994669801b8002))))) (q (q (q (q (w 0x7e0018853086e 0x403435b8429172d 0x21ec2e980e51f7a 0x2cbc4c78cd30c86) (w 0xc004843704ca 0x214c018801f000a 0x334c038401f8012 0x2421b82650686)) (q (w 0x214c00f82b90006 0x5c008401f8062 0x41ef801f0012 0x72c0cf807e8023) (w 0x12ac2be830b1d6a 0x244c61c8ab30a7a 0x9942e68b4d0c86 0x20c400080031e7e))) (q (q (w 0x54034884b00e6 0x41ef80110012 0xd0475a8912802b 0x6040d3819f1872) (w 0x99419d81dd03b6 0xc00085cd00d6 0x6200bc0330036 0xcc00b80030a7a)) (q (w 0x560088009002a 0x2b0416e83ef1075 0x216c37e8ea112de 0x5c0078830802f) (w 0x541ef8011004a 0xc1c096400f8002 0xc035834f03ba 0xc005829f04ca)))) (q (q (q (w 0x2e0048015001e 0x27541ef400f814a 0x46000800f0026 0xaca00ac00b1099) (w 0xa7c16c82b10926 0x560348015002f 0x7443d40198012 0x3c1ef800b0012)) (q (w 0x7600080050006 0x742e688e51749 0xb8c21b89e3072a 0x2400782d500d6) (w 0x8fa00ec0010006 0x7e0718c212012 0x22bc43c85cd11ca 0x2416a8011003a))) (q (q (w 0x4007801300d6 0x4400a80050006 0x275418c40058012 0x1429e83df0016) (w 0x1fcc5db40118002 0x149408688c5034e 0x141ef88ad094a 0x4e00180010036)) (q (w 0xd8c41182771381 0x18ec12782670842 0x15419985ff09d2 0x5c4009800d0e0a) (w 0xdcc00d833b0b9a 0x44002800b0012 0x212a006c0010006 0x1a42e688e5003e)))))) (q (q (w 0xb5403580050a7a 0x340088009001e 0x1a2001c0030002 0x282004c009002e) (w 0x2418c400d8032 0xc29e800b06e6 0x32000c001000a 0x2c00280030906)) (w 0x92000c4710002 0x1000e 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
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
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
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
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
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
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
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
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h10 h14 h15 h26 h28 h31 h36 h44 h52 h58 h59 h60 h64 h78 h79 h122 h188
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u74 := (R u10 Z459 10)
  have u21 := Z1042
  have u85 := Z1043
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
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
  have u17 := (R (R Z3941 u14 14) u78 78)
  have u81 := (R (R Z3942 u14 14) u78 78)
  have u90 := (R (R (R Z3944 u14 14) u26 26) u78 78)
  have u33 := (R (R Z3947 u14 14) u78 78)
  have u97 := (R (R Z3948 u14 14) u78 78)
  have u53 := (R (R Z3955 u14 14) u78 78)
  have u117 := (R (R Z3956 u14 14) u78 78)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2749055 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3818,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 Z1062 85),(R u37 Z1970 37),Z2811⟩,⟨⟨(R Z191 u100 100),Z4063,(R Z191 u100 100),(R Z191 u100 100)⟩,Z1221,(R (R Z2169 u74 74) u122 122),(R u121 Z2942 121)⟩,⟨(R u79 Z550 79),(R u85 Z1490 85),(R Z2380 u78 78),Z3298⟩,⟨Z896,Z1756,(R (R (R Z2563 u52 52) u58 58) u178 178),Z3522⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3907,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1108 85),Z2011,Z2842⟩,⟨⟨(R Z349 u69 69),Z4123,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u121 (R u90 Z1268 90) 121),Z2221,(R Z3129 u53 53)⟩,⟨Z600,(R Z1550 u78 78),Z2413,Z3322⟩,⟨Z942,Z1808,(R (R (R Z2616 u52 52) u59 59) u179 179),Z3601⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3933,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1166 85),Z2045,(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨⟨(R u1 Z417 1),Z4150,(R u1 Z417 1),(R u1 Z417 1)⟩,(R (R (R Z1365 u28 28) u59 59) u155 155),(R Z2299 u173 173),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R u79 Z753 79),(R u79 Z1599 79),Z2439,Z3420⟩,⟨Z972,(R u37 Z1873 37),Z2686,Z3663⟩⟩,⟨⟨⟨(R u36 Z156 36),Z4019,(R u36 Z156 36),(R u36 Z156 36)⟩,Z1197,(R u57 Z2080 57),Z2910⟩,⟨Z521,Z1426,Z2341,(R (R (R (R Z3234 u31 31) u59 59) u64 64) u191 191)⟩,⟨(R (R Z799 u14 14) u15 15),Z1655,Z2482,Z3475⟩,⟨Z1019,(R u101 Z1932 101),(R Z2778 u53 53),Z3753⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3823,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1077 21),(R u37 Z1974 37),Z2815⟩,⟨⟨Z289,Z4070,Z289,Z289⟩,Z1225,Z2188,(R u121 Z3036 121)⟩,⟨(R u79 Z556 79),Z1504,Z2385,Z3305⟩,⟨(R u90 Z920 90),(R (R Z1761 u97 97) u100 100),Z2580,Z3546⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3911,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1112 85),Z2019,Z2852⟩,⟨⟨(R Z375 u136 136),Z4129,(R Z375 u136 136),(R Z375 u136 136)⟩,(R u121 Z1280 121),Z2256,(R u121 Z3143 121)⟩,⟨(R Z613 u74 74),Z1584,(R u79 Z2417 79),Z3327⟩,⟨Z946,(R (R Z1812 u97 97) u100 100),Z2627,Z3613⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z3943 u14 14) u78 78),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1170 85),Z2052,Z2889⟩,⟨⟨(R u65 Z447 65),Z4164,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1375,(R u101 Z2311 101),Z3199⟩,⟨(R u79 Z771 79),(R (R (R (R Z1628 u28 28) u31 31) u64 64) u160 160),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3427⟩,⟨(R Z983 u81 81),(R u101 Z1889 101),(R (R Z2699 u100 100) u124 124),Z3670⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4026,(R u36 Z160 36),(R u36 Z160 36)⟩,Z1202,(R u121 Z2100 121),(R u57 Z2925 57)⟩,⟨(R Z533 u15 15),(R u90 Z1434 90),(R Z2353 u14 14),Z3251⟩,⟨(R u79 Z809 79),Z1712,Z2486,Z3493⟩,⟨Z1031,(R u101 Z1936 101),Z2793,Z3757⟩⟩⟩,⟨⟨⟨⟨Z35,Z3866,Z35,Z35⟩,(R u21 Z1082 21),(R u101 Z1987 101),(R Z2829 u53 53)⟩,⟨⟨(R u79 Z331 79),Z4077,(R u79 Z331 79),(R u79 Z331 79)⟩,Z1230,(R (R (R Z2195 u44 44) u59 59) u171 171),(R u121 Z3040 121)⟩,⟨(R u10 Z566 10),(R (R Z1526 u14 14) u26 26),Z2394,(R Z3312 u124 124)⟩,⟨Z925,(R u36 Z1771 36),(R Z2589 u122 122),Z3551⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z3918 u14 14) u78 78),(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 Z1133 21),(R u36 Z2024 36),Z2859⟩,⟨⟨Z402,Z4134,Z402,Z402⟩,(R (R u90 (R Z1337 u74 74) 90) u122 122),(R (R Z2274 u100 100) u124 124),Z3158⟩,⟨(R Z617 u74 74),Z1588,(R u79 Z2424 79),Z3372⟩,⟨(R Z957 u17 17),(R u36 Z1819 36),Z2642,Z3641⟩⟩,⟨⟨⟨Z139,(R (R Z3951 u14 14) u78 78),Z139,Z139⟩,Z1187,(R Z2060 u100 100),Z2898⟩,⟨(R u10 Z474 10),Z1390,(R u101 Z2320 101),(R Z3206 u122 122)⟩,⟨(R u79 Z775 79),Z1636,Z2467,Z3443⟩,⟨Z990,Z1905,Z2766,Z3696⟩⟩,⟨⟨⟨Z173,Z4033,Z173,Z173⟩,Z1213,Z2117,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨Z541,(R u21 Z1452 21),Z2361,Z3259⟩,⟨(R u79 Z813 79),(R u36 Z1726 36),(R (R (R Z2511 u17 17) u33 33) u53 53),Z3500⟩,⟨Z1039,(R u101 Z1940 101),Z2797,Z3773⟩⟩⟩,⟨⟨⟨⟨(R u10 (R u1 Z40 1) 10),(R (R Z3896 u14 14) u78 78),(R u10 (R u1 Z40 1) 10),(R u10 (R u1 Z40 1) 10)⟩,(R u85 Z1104 85),(R u101 Z1998 101),Z2838⟩,⟨⟨(R u79 Z343 79),Z4116,(R u79 Z343 79),(R u79 Z343 79)⟩,(R u57 Z1251 57),Z2217,(R u57 Z3111 57)⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R u90 Z1537 90),(R Z2408 u15 15),Z3317⟩,⟨(R u90 Z929 90),(R u36 Z1775 36),Z2594,Z3559⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3929,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1156 85),(R u36 Z2029 36),Z2875⟩,⟨⟨Z406,Z4141,Z406,Z406⟩,Z1341,(R u37 Z2284 37),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u79 Z660 79),(R u79 Z1595 79),(R u79 Z2428 79),Z3413⟩,⟨Z968,(R (R (R u36 Z1841 36) u52 52) u164 164),Z2646,Z3647⟩⟩,⟨⟨⟨(R u36 Z151 36),(R (R Z3957 u14 14) u78 78),(R u36 Z151 36),(R u36 Z151 36)⟩,Z1193,(R u57 Z2067 57),Z2906⟩,⟨Z512,(R u90 Z1421 90),Z2330,Z3211⟩,⟨Z795,Z1647,Z2475,Z3470⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R u37 Z1910 37),Z2770,Z3745⟩⟩,⟨⟨⟨Z181,Z4056,Z181,Z181⟩,Z1217,(R Z2164 u122 122),(R u121 Z2938 121)⟩,⟨(R u79 Z545 79),(R u85 Z1475 85),Z2372,Z3263⟩,⟨Z823,Z1730,Z2548,Z3506⟩,⟨(R u21 Z1046 21),(R u37 Z1959 37),(R Z2802 u117 117),Z3813⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3820,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u85 Z1066 85),(R u37 Z1971 37),Z2812⟩,⟨⟨(R (R Z272 u5 5) u14 14),Z4064,(R (R Z272 u5 5) u14 14),(R (R Z272 u5 5) u14 14)⟩,Z1222,Z2170,(R u121 Z2943 121)⟩,⟨(R u79 Z551 79),(R u85 Z1493 85),(R Z2381 u78 78),Z3299⟩,⟨Z899,Z1757,(R (R (R Z2565 u52 52) u58 58) u178 178),Z3524⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3908,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1109 85),(R u36 Z2016 36),Z2849⟩,⟨⟨Z353,Z4124,Z353,Z353⟩,(R u121 (R u90 Z1271 90) 121),Z2222,(R u121 Z3132 121)⟩,⟨Z609,Z1580,Z2414,Z3323⟩,⟨Z943,Z1809,(R (R (R Z2618 u52 52) u59 59) u179 179),Z3602⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3936,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1167 85),Z2046,(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨⟨(R u1 Z420 1),Z4152,(R u1 Z420 1),(R u1 Z420 1)⟩,(R (R (R (R Z1366 u28 28) u31 31) u59 59) u155 155),(R u101 Z2304 101),Z3187⟩,⟨(R u79 Z755 79),Z1606,Z2444,Z3422⟩,⟨Z980,(R u37 Z1875 37),(R (R Z2694 u100 100) u124 124),Z3665⟩⟩,⟨⟨⟨(R u36 Z157 36),Z4023,(R u36 Z157 36),(R u36 Z157 36)⟩,Z1199,(R Z2086 u33 33),Z2911⟩,⟨Z522,Z1428,Z2343,(R (R (R (R Z3236 u31 31) u59 59) u64 64) u191 191)⟩,⟨(R (R Z800 u14 14) u15 15),Z1656,Z2483,Z3488⟩,⟨Z1020,(R u101 Z1933 101),Z2790,Z3754⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3824,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 Z1078 21),(R Z1983 u167 167),Z2823⟩,⟨⟨(R (R Z294 u69 69) u78 78),Z4071,(R (R Z294 u69 69) u78 78),(R (R Z294 u69 69) u78 78)⟩,Z1226,(R (R (R Z2191 u44 44) u59 59) u171 171),(R u121 Z3037 121)⟩,⟨(R u79 Z557 79),Z1515,Z2387,Z3306⟩,⟨Z922,(R (R Z1762 u97 97) u100 100),Z2583,Z3547⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3914,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1128,Z2020,(R Z2855 u117 117)⟩,⟨⟨(R Z376 u136 136),Z4131,(R Z376 u136 136),(R Z376 u136 136)⟩,(R u90 Z1319 90),Z2262,(R u121 Z3144 121)⟩,⟨(R Z614 u74 74),(R u79 Z1585 79),(R u79 Z2418 79),Z3328⟩,⟨Z953,(R (R Z1813 u97 97) u100 100),Z2630,Z3632⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z3945 u14 14) u78 78),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1171 85),Z2053,Z2892⟩,⟨⟨(R u65 Z450 65),Z4167,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1384,(R u101 Z2313 101),Z3200⟩,⟨(R u79 Z772 79),(R (R (R (R Z1629 u28 28) u31 31) u64 64) u160 160),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3428⟩,⟨(R Z985 u81 81),(R u101 Z1891 101),Z2753,Z3689⟩⟩,⟨⟨⟨(R u36 Z161 36),Z4027,(R u36 Z161 36),(R u36 Z161 36)⟩,Z1203,(R u121 Z2102 121),(R u57 Z2926 57)⟩,⟨(R Z534 u15 15),Z1437,(R Z2354 u14 14),Z3252⟩,⟨(R u79 Z810 79),(R u36 Z1723 36),Z2487,Z3495⟩,⟨Z1036,(R u101 Z1937 101),Z2794,Z3765⟩⟩⟩,⟨⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z3868,(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,(R u21 Z1083 21),(R u101 Z1995 101),(R Z2830 u53 53)⟩,⟨⟨(R u79 Z334 79),Z4078,(R u79 Z334 79),(R u79 Z334 79)⟩,Z1231,Z2203,(R u121 Z3041 121)⟩,⟨(R u10 Z567 10),(R u90 Z1527 90),Z2399,(R Z3313 u124 124)⟩,⟨(R u90 Z926 90),(R u36 Z1772 36),(R Z2591 u122 122),Z3553⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3922,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1141 21),Z2025,Z2862⟩,⟨⟨Z403,Z4137,Z403,Z403⟩,(R (R u90 (R Z1338 u74 74) 90) u122 122),(R (R Z2275 u100 100) u124 124),Z3166⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R u79 Z1589 79),Z2425,Z3376⟩,⟨(R Z959 u17 17),(R u36 Z1822 36),Z2643,Z3642⟩⟩,⟨⟨⟨Z141,(R (R Z3952 u14 14) u78 78),Z141,Z141⟩,Z1189,(R Z2062 u100 100),Z2901⟩,⟨(R (R (R u10 Z480 10) u14 14) u26 26),Z1391,(R u101 Z2322 101),(R Z3207 u122 122)⟩,⟨(R u79 Z776 79),Z1637,Z2472,Z3446⟩,⟨Z995,(R u37 Z1906 37),Z2767,Z3703⟩⟩,⟨⟨⟨Z175,Z4050,Z175,Z175⟩,Z1214,(R u10 Z2135 10),(R u121 Z2935 121)⟩,⟨Z542,(R u21 Z1456 21),Z2366,Z3260⟩,⟨Z820,(R u36 Z1727 36),(R u121 Z2516 121),Z3501⟩,⟨Z1040,(R u101 Z1941 101),Z2798,Z3774⟩⟩⟩,⟨⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z3900,(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,(R u85 Z1105 85),(R u101 Z1999 101),Z2839⟩,⟨⟨(R u79 Z344 79),Z4117,(R u79 Z344 79),(R u79 Z344 79)⟩,(R u57 Z1254 57),Z2218,(R u57 Z3112 57)⟩,⟨Z596,(R u90 Z1539 90),Z2409,Z3318⟩,⟨(R Z932 u81 81),Z1782,Z2607,Z3560⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3930,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1157 85),(R u36 Z2030 36),(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨⟨(R u10 (R u1 Z408 1) 10),Z4144,(R u10 (R u1 Z408 1) 10),(R u10 (R u1 Z408 1) 10)⟩,Z1355,(R u37 Z2285 37),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R (R Z669 u69 69) u78 78),(R u79 Z1596 79),Z2429,Z3415⟩,⟨Z969,(R (R (R (R u36 Z1842 36) u44 44) u52 52) u164 164),Z2674,Z3649⟩⟩,⟨⟨⟨Z152,(R (R Z3959 u14 14) u78 78),Z152,Z152⟩,Z1194,(R u57 Z2070 57),Z2907⟩,⟨Z515,(R u90 Z1422 90),Z2332,Z3225⟩,⟨Z796,Z1648,Z2477,Z3471⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R u37 Z1911 37),Z2771,Z3746⟩⟩,⟨⟨⟨Z184,Z4057,Z184,Z184⟩,Z1218,(R (R Z2166 u74 74) u122 122),(R u121 Z2939 121)⟩,⟨Z546,(R u85 Z1482 85),(R Z2377 u78 78),Z3292⟩,⟨(R Z829 u78 78),Z1732,Z2551,Z3517⟩,⟨(R u21 Z1050 21),(R u37 Z1960 37),(R Z2803 u117 117),Z3814⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3821,(R u1 Z9 1),(R u1 Z9 1)⟩,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u37 Z1972 37),Z2813⟩,⟨⟨Z285,Z4068,Z285,Z285⟩,Z1223,Z2183,(R u121 Z2944 121)⟩,⟨Z554,Z1496,Z2382,Z3300⟩,⟨(R (R Z904 u17 17) u26 26),Z1758,(R (R (R Z2567 u52 52) u58 58) u178 178),Z3525⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3909,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1110 85),(R u36 Z2017 36),Z2850⟩,⟨⟨Z372,Z4125,Z372,Z372⟩,(R u121 Z1274 121),Z2250,(R u121 Z3137 121)⟩,⟨Z611,(R u79 Z1582 79),(R u79 Z2415 79),Z3325⟩,⟨Z944,Z1810,(R (R (R Z2619 u52 52) u59 59) u179 179),Z3603⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3938,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u85 Z1168 85),Z2047,Z2887⟩,⟨⟨(R u65 Z443 65),Z4153,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1372,(R u101 Z2307 101),Z3192⟩,⟨(R u79 Z756 79),Z1620,Z2450,Z3424⟩,⟨Z981,(R u37 Z1879 37),(R (R Z2697 u100 100) u124 124),Z3666⟩⟩,⟨⟨⟨Z158,Z4024,Z158,Z158⟩,Z1200,(R u121 Z2093 121),(R u57 Z2923 57)⟩,⟨Z528,(R u90 Z1431 90),Z2346,Z3241⟩,⟨(R (R Z801 u14 14) u15 15),Z1657,Z2484,Z3489⟩,⟨Z1027,(R u101 Z1934 101),Z2791,Z3755⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3825,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1080 21),(R u101 Z1985 101),Z2824⟩,⟨⟨(R (R Z298 u69 69) u78 78),Z4072,(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,Z1227,(R (R (R Z2193 u44 44) u59 59) u171 171),(R u121 Z3038 121)⟩,⟨Z558,(R (R Z1521 u14 14) u26 26),Z2388,Z3310⟩,⟨(R u90 Z923 90),Z1765,Z2586,Z3548⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3916,(R Z87 u74 74),(R Z87 u74 74)⟩,Z1129,(R u36 Z2022 36),(R Z2856 u117 117)⟩,⟨⟨Z400,Z4132,Z400,Z400⟩,(R u90 Z1325 90),(R (R Z2270 u100 100) u124 124),(R u121 Z3150 121)⟩,⟨(R Z615 u74 74),Z1586,Z2420,Z3352⟩,⟨Z954,(R (R Z1814 u97 97) u100 100),Z2639,Z3635⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z3946 u14 14) u78 78),(R u65 Z129 65),(R u65 Z129 65)⟩,Z1180,Z2057,Z2895⟩,⟨(R Z455 u74 74),Z1388,(R u101 Z2316 101),Z3204⟩,⟨(R u79 Z773 79),(R (R (R (R Z1631 u28 28) u31 31) u64 64) u160 160),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3430⟩,⟨(R Z988 u81 81),(R u101 Z1895 101),Z2764,Z3690⟩⟩,⟨⟨⟨Z162,Z4030,Z162,Z162⟩,Z1205,(R u121 Z2106 121),(R u57 Z2927 57)⟩,⟨(R Z538 u15 15),(R Z1445 u124 124),Z2356,Z3257⟩,⟨(R u79 Z811 79),(R u36 Z1724 36),Z2488,Z3496⟩,⟨Z1037,(R u101 Z1938 101),Z2795,Z3767⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3871,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 Z1085 21),(R u101 Z1996 101),(R Z2832 u53 53)⟩,⟨⟨(R u79 Z335 79),Z4114,(R u79 Z335 79),(R u79 Z335 79)⟩,Z1235,Z2205,Z3105⟩,⟨Z570,Z1530,(R Z2404 u15 15),(R Z3315 u124 124)⟩,⟨(R u90 Z927 90),(R u36 Z1773 36),(R Z2592 u122 122),Z3555⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3924,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1142 21),Z2026,Z2863⟩,⟨⟨Z404,Z4139,Z404,Z404⟩,(R (R u90 (R Z1339 u74 74) 90) u122 122),Z2276,Z3168⟩,⟨(R u79 Z656 79),(R u79 Z1591 79),(R u79 Z2426 79),Z3384⟩,⟨(R Z962 u17 17),(R u36 Z1825 36),Z2644,Z3644⟩⟩,⟨⟨⟨Z149,(R (R Z3953 u14 14) u78 78),Z149,Z149⟩,Z1191,(R Z2063 u100 100),Z2902⟩,⟨(R (R u10 Z481 10) u14 14),Z1392,Z2325,(R Z3209 u122 122)⟩,⟨Z777,Z1642,Z2473,Z3449⟩,⟨Z1001,(R u37 Z1907 37),Z2768,Z3742⟩⟩,⟨⟨⟨Z178,Z4054,Z178,Z178⟩,Z1215,(R (R (R Z2138 u44 44) u58 58) u170 170),(R u121 Z2936 121)⟩,⟨(R u79 Z543 79),(R u21 Z1464 21),Z2367,Z3261⟩,⟨Z821,(R u36 Z1728 36),(R (R (R Z2537 u81 81) u97 97) u117 117),Z3503⟩,⟨Z1041,Z1957,Z2799,Z3810⟩⟩⟩,⟨⟨⟨⟨(R u10 (R u1 Z44 1) 10),Z3902,(R u10 (R u1 Z44 1) 10),(R u10 (R u1 Z44 1) 10)⟩,(R u85 Z1106 85),(R u101 Z2000 101),Z2840⟩,⟨⟨Z345,Z4120,Z345,Z345⟩,(R (R Z1256 u17 17) u26 26),Z2219,(R u57 Z3117 57)⟩,⟨Z598,Z1541,Z2411,Z3319⟩,⟨Z936,Z1785,Z2613,Z3598⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3931,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1158 85),Z2031,(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨⟨(R u10 (R u1 Z414 1) 10),Z4146,(R u10 (R u1 Z414 1) 10),(R u10 (R u1 Z414 1) 10)⟩,(R (R (R (R Z1363 u28 28) u31 31) u59 59) u155 155),(R u37 Z2287 37),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R u79 Z751 79),Z1597,Z2435,Z3417⟩,⟨Z970,(R (R (R (R u36 Z1843 36) u44 44) u52 52) u164 164),Z2677,Z3651⟩⟩,⟨⟨⟨(R u36 Z154 36),(R (R Z3960 u14 14) u78 78),(R u36 Z154 36),(R u36 Z154 36)⟩,Z1195,(R u57 Z2074 57),Z2908⟩,⟨Z516,(R u90 Z1423 90),Z2335,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z797,Z1653,Z2478,Z3472⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R u37 Z1913 37),(R Z2776 u53 53),Z3747⟩⟩,⟨⟨⟨(R Z189 u100 100),Z4058,(R Z189 u100 100),(R Z189 u100 100)⟩,Z1219,(R (R Z2167 u74 74) u122 122),(R u121 Z2940 121)⟩,⟨Z547,(R u85 Z1487 85),(R Z2378 u78 78),Z3293⟩,⟨Z883,(R Z1737 u33 33),Z2560,Z3519⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u37 Z1961 37),(R Z2804 u117 117),Z3816⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z3822,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,Z1076,(R u37 Z1973 37),Z2814⟩,⟨⟨Z286,Z4069,Z286,Z286⟩,Z1224,Z2185,(R (R u121 Z2945 121) u122 122)⟩,⟨(R u79 Z555 79),Z1500,Z2383,Z3304⟩,⟨(R (R Z908 u17 17) u26 26),(R (R Z1760 u97 97) u100 100),Z2577,Z3545⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3910,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1111 85),(R u36 Z2018 36),Z2851⟩,⟨⟨Z373,Z4126,Z373,Z373⟩,(R u121 Z1277 121),Z2253,(R u121 Z3138 121)⟩,⟨(R Z612 u74 74),Z1583,Z2416,Z3326⟩,⟨Z945,Z1811,Z2623,Z3604⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3939,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1169 85),Z2051,Z2888⟩,⟨⟨(R u65 Z446 65),Z4163,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1373,(R u101 Z2310 101),Z3193⟩,⟨(R u79 Z768 79),(R (R (R Z1627 u28 28) u31 31) u160 160),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3425⟩,⟨Z982,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R (R Z2698 u100 100) u124 124),Z3668⟩⟩,⟨⟨⟨(R u36 Z159 36),Z4025,(R u36 Z159 36),(R u36 Z159 36)⟩,Z1201,(R u121 Z2096 121),(R u57 Z2924 57)⟩,⟨Z532,(R u90 Z1432 90),(R Z2351 u14 14),Z3246⟩,⟨(R u79 Z808 79),Z1658,Z2485,Z3491⟩,⟨Z1030,(R u101 Z1935 101),Z2792,Z3756⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3854,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,(R u21 Z1081 21),(R u101 Z1986 101),(R Z2827 u53 53)⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z4075,(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,Z1228,(R (R (R Z2194 u44 44) u59 59) u171 171),(R u121 Z3039 121)⟩,⟨Z565,(R (R Z1525 u14 14) u26 26),Z2390,(R Z3311 u124 124)⟩,⟨(R u90 Z924 90),(R u36 Z1770 36),(R Z2588 u122 122),Z3550⟩⟩,⟨⟨⟨Z88,Z3917,Z88,Z88⟩,(R u21 Z1130 21),(R u36 Z2023 36),(R Z2858 u117 117)⟩,⟨⟨Z401,Z4133,Z401,Z401⟩,(R (R u90 Z1336 90) u122 122),(R (R Z2273 u100 100) u124 124),(R Z3155 u117 117)⟩,⟨Z616,(R u79 Z1587 79),(R u79 Z2421 79),Z3353⟩,⟨Z956,(R (R Z1815 u97 97) u100 100),Z2641,Z3639⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z3950 u14 14) u78 78),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1182,(R Z2058 u100 100),Z2897⟩,⟨(R u10 Z463 10),Z1389,(R u101 Z2317 101),(R Z3205 u122 122)⟩,⟨(R u79 Z774 79),(R (R (R Z1632 u28 28) u64 64) u160 160),Z2462,Z3441⟩,⟨Z989,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2765,Z3694⟩⟩,⟨⟨⟨Z172,Z4032,Z172,Z172⟩,Z1206,(R Z2112 u97 97),(R u57 Z2928 57)⟩,⟨(R u79 Z539 79),Z1447,Z2358,Z3258⟩,⟨(R u79 Z812 79),(R u36 Z1725 36),(R u57 Z2490 57),Z3498⟩,⟨Z1038,(R u101 Z1939 101),Z2796,Z3769⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3895,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1103 85),(R u101 Z1997 101),Z2837⟩,⟨⟨Z336,Z4115,Z336,Z336⟩,(R u57 Z1248 57),Z2211,(R u57 Z3106 57)⟩,⟨(R u10 Z576 10),(R u90 Z1533 90),(R Z2406 u15 15),(R Z3316 u124 124)⟩,⟨Z928,(R u36 Z1774 36),(R Z2593 u122 122),Z3557⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3925,(R u1 Z99 1),(R u1 Z99 1)⟩,(R (R Z1154 u31 31) u151 151),(R u36 Z2028 36),Z2869⟩,⟨⟨Z405,Z4140,Z405,Z405⟩,(R (R u90 (R Z1340 u74 74) 90) u122 122),(R u37 Z2278 37),Z3178⟩,⟨(R u79 Z657 79),Z1592,(R u79 Z2427 79),Z3412⟩,⟨Z967,(R (R (R (R u36 Z1839 36) u44 44) u52 52) u164 164),Z2645,Z3645⟩⟩,⟨⟨⟨(R u36 Z150 36),(R (R Z3954 u14 14) u78 78),(R u36 Z150 36),(R u36 Z150 36)⟩,Z1192,Z2064,Z2903⟩,⟨(R (R (R u10 Z484 10) u14 14) u26 26),Z1393,Z2329,(R Z3210 u122 122)⟩,⟨Z794,Z1646,Z2474,Z3469⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R u37 Z1908 37),Z2769,Z3743⟩⟩,⟨⟨⟨Z179,Z4055,Z179,Z179⟩,Z1216,Z2154,(R u121 Z2937 121)⟩,⟨(R u79 Z544 79),(R (R Z1470 u31 31) u157 157),Z2369,Z3262⟩,⟨Z822,Z1729,Z2541,Z3505⟩,⟨(R u21 Z1044 21),Z1958,(R Z2801 u117 117),Z3811⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3903,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1107 85),Z2009,Z2841⟩,⟨⟨(R u79 Z346 79),Z4122,(R u79 Z346 79),(R u79 Z346 79)⟩,(R u121 (R u90 Z1265 90) 121),Z2220,(R u57 Z3118 57)⟩,⟨Z599,(R u90 Z1544 90),(R u79 Z2412 79),Z3321⟩,⟨Z941,(R Z1791 u33 33),(R (R (R Z2615 u52 52) u59 59) u179 179),Z3599⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3932,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1159 85),Z2035,(R (R Z2882 u52 52) u184 184)⟩,⟨⟨(R u10 (R u1 Z415 1) 10),Z4147,(R u10 (R u1 Z415 1) 10),(R u10 (R u1 Z415 1) 10)⟩,(R (R (R (R Z1364 u28 28) u31 31) u59 59) u155 155),(R u37 Z2290 37),(R (R Z3183 u58 58) u190 190)⟩,⟨(R u79 Z752 79),(R u79 Z1598 79),Z2437,Z3418⟩,⟨Z971,(R (R (R (R u36 Z1844 36) u44 44) u52 52) u164 164),Z2680,Z3661⟩⟩,⟨⟨⟨Z155,Z4018,Z155,Z155⟩,Z1196,(R u57 Z2076 57),Z2909⟩,⟨Z520,Z1425,Z2340,(R (R (R (R Z3233 u31 31) u59 59) u64 64) u191 191)⟩,⟨(R (R Z798 u14 14) u15 15),Z1654,Z2480,Z3473⟩,⟨Z1018,(R u37 Z1914 37),(R Z2777 u53 53),Z3752⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4061,(R Z190 u100 100),(R Z190 u100 100)⟩,Z1220,(R (R Z2168 u74 74) u122 122),(R u121 Z2941 121)⟩,⟨Z548,(R u85 Z1488 85),(R Z2379 u78 78),Z3294⟩,⟨Z895,Z1755,(R (R (R Z2562 u52 52) u58 58) u178 178),Z3521⟩,⟨(R u85 Z1060 85),(R u37 Z1969 37),Z2806,Z3817⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
