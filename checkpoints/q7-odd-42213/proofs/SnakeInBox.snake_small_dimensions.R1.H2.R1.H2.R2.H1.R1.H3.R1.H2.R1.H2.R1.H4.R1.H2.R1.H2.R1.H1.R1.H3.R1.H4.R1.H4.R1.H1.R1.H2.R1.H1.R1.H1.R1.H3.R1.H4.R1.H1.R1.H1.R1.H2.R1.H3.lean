import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1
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
private def s2749055 : Store4 := (node (node (node (node (node (lf 57349) (lf 1515700) (lf 7047274597) (lf 15435874320)) (node (lf 46730922074131) (lf 14430101703) (lf 811091) (lf 12080472116)) (node (lf 99517413531813) (lf 6107603027) (lf 69827176415294) (lf 99517413531813)) (node (lf 15906349229) (lf 14832804045) (lf 3309887) (lf 15906349229))) (node (node (lf 2483134469) (lf 68723570810925) (lf 876643) (lf 876568)) (node (lf 1237015) (lf 647245) (lf 1859795) (lf 1597536)) (node (lf 56627600613383) (lf 46734747664404) (lf 3260675) (lf 56627600613383)) (node (lf 26941189333009) (lf 140202699579599) (lf 3244363) (lf 26941189333009))) (node (node (lf 4765048839) (lf 69823350956079) (lf 139104127590605) (lf 786467)) (node (lf 155035032051730) (lf 7315529805) (lf 8389615707) (lf 126458199326806)) (node (lf 468400752277372936) (lf 9076798002144061571270) (lf 3293461) (lf 468400752277372936)) (node (lf 11879694508) (lf 59930162274341) (lf 3277151) (lf 11879694508))) (node (node (lf 11610988677) (lf 55531042021381) (lf 1144045712696983758) (lf 116559507521576)) (node (lf 811043) (lf 5302181903) (lf 68727664771132) (lf 15435915366)) (node (lf 1925293) (lf 9224371956933029675162) (lf 3326247) (lf 1925293)) (node (lf 32988905898004) (lf 61029808365607) (lf 3252619) (lf 32988905898004)))) (node (node (node (lf 1335429) (lf 8254890043) (lf 7047274537) (lf 17046683664)) (node (lf 46732801155093) (lf 14430036103) (lf 2023669) (lf 1597504)) (node (lf 125905424130181) (lf 12470404365078758055954) (lf 9445881521099734106302) (lf 125905424130181)) (node (lf 4228259887) (lf 53332690034775) (lf 3227973) (lf 4228259887))) (node (node (lf 11074183301) (lf 12685107381) (lf 1925347) (lf 11274616867)) (node (lf 47830433718279) (lf 876623) (lf 16980549861) (lf 16913031292)) (node (lf 88859811084653856798556166) (lf 9003002018649834406036) (lf 3178761) (lf 88859811084653856798556166)) (node (lf 3288719377) (lf 53332690051153) (lf 3178833) (lf 3288719377))) (node (node (lf 7305658333200028598407) (lf 17114325179) (lf 1135037413930401964) (lf 15435874339)) (node (lf 1532059) (lf 7315628109) (lf 114248139091603012690067514) (lf 139652339056726)) (node (lf 8560081976655523119240) (lf 9076798002144061472918) (lf 3277083) (lf 8560081976655523119240)) (node (lf 3557187603) (lf 486444291670442020) (lf 3162467) (lf 3557187603))) (node (node (lf 360314359609671692) (lf 15369609413) (lf 7449976913) (lf 126455112319016)) (node (lf 1859747) (lf 16040845519) (lf 141304224653501) (lf 16912449643)) (node (lf 1053944579064430754) (lf 68725718605909) (lf 3260715) (lf 1053944579064430754)) (node (lf 9002857885867424759956) (lf 495453140528414758) (lf 3309947) (lf 9002857885867424759956)))) (node (node (node (lf 1597575) (lf 9224227824150620029082) (lf 860201) (lf 12080021528)) (node (lf 10182981059645083369476) (lf 14564253893) (lf 2007219) (lf 15301640256)) (node (lf 6641602578041397330052) (lf 14698602707) (lf 9408965512754617893054) (lf 6641602578041397330052)) (node (lf 7449468967) (lf 69825498701903) (lf 3162439) (lf 7449468967))) (node (node (lf 1105927) (lf 139100905971885) (lf 7315693645) (lf 524323)) (node (lf 10256777027746147745798) (lf 1679555) (lf 16443547829) (lf 125358553464916)) (node (lf 783718705347707014) (lf 1761367) (lf 3326217) (lf 783718705347707014)) (node (lf 35737416605713) (lf 6510313552) (lf 3178845) (lf 35737416605713))) (node (node (lf 13745036271621) (lf 4362584112) (lf 7449927727) (lf 1925283)) (node (lf 14698373275) (lf 15906480325) (lf 17114816731) (lf 1925216)) (node (lf 385069) (lf 6376104027) (lf 3227941) (lf 385069)) (node (lf 12148170899) (lf 9003074085041039229124) (lf 3342691) (lf 12148170899))) (node (node (lf 3422724115) (lf 15369543813) (lf 60480388137040) (lf 139649252048936)) (node (lf 29139809902597) (lf 53331750412305) (lf 9445872513899808129212) (lf 139654889193596)) (node (lf 7315267629) (lf 68725718556749) (lf 3326257) (lf 7315267629)) (node (lf 4228276263) (lf 9076870068535266394310) (lf 11274616848) (lf 4228276263)))) (node (node (node (lf 1089541) (lf 68723570860085) (lf 15638241449) (lf 14362001432)) (node (lf 12147925125) (lf 1044953874766020804) (lf 2023603) (lf 16912449600)) (node (lf 25841275035655) (lf 46734814781461) (lf 3187075) (lf 25841275035655)) (node (lf 16040452263) (lf 12913288357382577635406) (lf 3293511) (lf 16040452263))) (node (node (lf 4764803079) (lf 4362592315) (lf 7315497005) (lf 14227767331)) (node (lf 1677901844) (lf 1053962173398220994) (lf 17114783959) (lf 138552693194836)) (node (lf 26940786663433) (lf 51682885648406) (lf 3244303) (lf 26940786663433)) (node (lf 4362477609) (lf 1876069) (lf 3342685) (lf 4362477609))) (node (node (lf 9740061023700435124228) (lf 1728707) (lf 110621361574202983892762670) (lf 17046986878)) (node (lf 1335331) (lf 6376005711) (lf 68727731888189) (lf 15301697636)) (node (lf 876591) (lf 8255168603) (lf 3162407) (lf 876591)) (node (lf 33538661720085) (lf 9003074083391570215076) (lf 3260783) (lf 33538661720085))) (node (node (lf 10403111059) (lf 56630687948871) (lf 59380607877168) (lf 117659824472116)) (node (lf 55528894275589) (lf 6510223377) (lf 69827243532351) (lf 55528894275589)) (node (lf 7315365933) (lf 139103053766869) (lf 3309885) (lf 7315365933)) (node (lf 4161159206) (lf 9076870068535266164902) (lf 14227767312) (lf 4161159206))))) (node (node (node (node (lf 155655) (lf 1515688) (lf 57731273498665) (lf 876560)) (node (lf 46732801122323) (lf 15503843527) (lf 811059) (lf 15772057652)) (node (lf 125905692598437) (lf 5704933395) (lf 69826371108926) (lf 125905692598437)) (node (lf 15906218125) (lf 16980353237) (lf 3326271) (lf 15906218125))) (node (node (lf 2483200005) (lf 11658630518499585720364) (lf 1007723) (lf 1925144)) (node (lf 1677910035) (lf 745549) (lf 1859763) (lf 15302418532)) (node (lf 3154436103) (lf 50583239688212) (lf 3293443) (lf 3154436103)) (node (lf 3288719401) (lf 14967038159) (lf 3260747) (lf 3288719401))) (node (node (lf 10134560903) (lf 8523341883) (lf 139104127590573) (lf 1335392)) (node (lf 155037179535378) (lf 6241755205) (lf 8389615675) (lf 14362173526)) (node (lf 468400752277356552) (lf 8191327264458147414166) (lf 3326229) (lf 468400752277356552)) (node (lf 1466419) (lf 486445941139456068) (lf 3293535) (lf 1466419))) (node (node (lf 1216014783430647814) (lf 1459212463857246212) (lf 1076488969238724782) (lf 117659019165736)) (node (lf 1351843) (lf 7449862223) (lf 563017030879117372) (lf 15772467302)) (node (lf 1433763) (lf 1810525) (lf 3162411) (lf 1433763)) (node (lf 99517816152213) (lf 56631493189671) (lf 3187075) (lf 99517816152213)))) (node (node (node (lf 1597573) (lf 4228341787) (lf 860261) (lf 286744)) (node (lf 46732801122309) (lf 15503777927) (lf 2056437) (lf 14227767360)) (node (lf 99517413499013) (lf 14430150867) (lf 9445881521099733975230) (lf 99517413499013)) (node (lf 7449485359) (lf 69825498701915) (lf 3260741) (lf 7449485359))) (node (node (lf 13221666949) (lf 139100906021045) (lf 2056427) (lf 11275624488)) (node (lf 5838675991) (lf 876635) (lf 16980549845) (lf 17047249022)) (node (lf 127005338443943) (lf 9002984002601856041108) (lf 3211529) (lf 127005338443943)) (node (lf 35737416605737) (lf 53332622934096) (lf 3244369) (lf 35737416605737))) (node (node (lf 1122313) (lf 17114325167) (lf 1957999) (lf 15436374118)) (node (lf 1794203) (lf 14027432133) (lf 17114833147) (lf 15301640288)) (node (lf 8560118005452542083208) (lf 9076798001593970114710) (lf 3326235) (lf 8560118005452542083208)) (node (lf 483379) (lf 486445941139210276) (lf 3195235) (lf 483379))) (node (node (lf 360314359609655304) (lf 13758931077) (lf 7449976881) (lf 11275165736)) (node (lf 1351717) (lf 16040714383) (lf 9445872513900345131228) (lf 16913358972)) (node (lf 1417261) (lf 53332555767885) (lf 3309867) (lf 1417261)) (node (lf 9002839869819446395028) (lf 468430992672604198) (lf 196624) (lf 9002839869819446395028)))) (node (node (node (lf 1335443) (lf 1548349) (lf 15638257893) (lf 524312)) (node (lf 12147925139) (lf 14027366537) (lf 2056439) (lf 15435874368)) (node (lf 8412526040113556504708) (lf 14430134419) (lf 2105598) (lf 8412526040113556504708)) (node (lf 4228243471) (lf 69825364451415) (lf 3211591) (lf 4228243471))) (node (node (lf 1006706695) (lf 16980091061) (lf 7315693613) (lf 1335360)) (node (lf 14429642899) (lf 1695939) (lf 16443416757) (lf 126458065109076)) (node (lf 1384489) (lf 52232641470535) (lf 3178765) (lf 1384489)) (node (lf 4362477613) (lf 6913040483) (lf 3244381) (lf 4362477613))) (node (node (lf 22541666164741) (lf 4362567728) (lf 8523735119) (lf 16912449571)) (node (lf 1269909) (lf 15906611405) (lf 17114816699) (lf 16912449632)) (node (lf 483373) (lf 6241869907) (lf 3260709) (lf 483373)) (node (lf 12550824083) (lf 9003074085041039229092) (lf 3309933) (lf 12550824083))) (node (node (lf 5570207763) (lf 117111747289221) (lf 60480388137008) (lf 12080119860)) (node (lf 55528894308389) (lf 6510223437) (lf 9335178535360133824700) (lf 55528894308389)) (node (lf 4094009381) (lf 12839366271999406669900) (lf 3178813) (lf 4094009381)) (node (lf 4228276247) (lf 9076870068535266394278) (lf 12080021520) (lf 4228276247)))) (node (node (node (lf 1409359877) (lf 35738221977645) (lf 1925227) (lf 786456)) (node (lf 14295408773) (lf 1044949476048404616) (lf 2056419) (lf 17046683712)) (node (lf 56628003282983) (lf 51132995510293) (lf 3195139) (lf 56628003282983)) (node (lf 16040452239) (lf 140202699612375) (lf 3342663) (lf 16040452239))) (node (node (lf 1543626759) (lf 69823350956091) (lf 68726792429645) (lf 14228414548)) (node (lf 13745371906056) (lf 1679437) (lf 16577781975) (lf 139652204838996)) (node (lf 26940786647049) (lf 47834259308566) (lf 3178773) (lf 26940786647049)) (node (lf 3288670225) (lf 59930162520133) (lf 3162463) (lf 3288670225))) (node (node (lf 11342520455) (lf 1859779) (lf 140203773452495) (lf 98967321215016)) (node (lf 303139) (lf 7449747535) (lf 68726792364093) (lf 15772450916)) (node (lf 876603) (lf 4501428942933745877018) (lf 3211559) (lf 876603)) (node (lf 32988906012708) (lf 9003074085041038983332) (lf 3285391) (lf 32988906012708))) (node (node (lf 7748434236364146507923) (lf 56630687883271) (lf 1007715) (lf 12080382004)) (node (lf 88253503491431971867082756) (lf 12396644407632502292496) (lf 69826438225983) (lf 88253503491431971867082756)) (node (lf 11879686309) (lf 14832853205) (lf 3326269) (lf 11879686309)) (node (lf 4161159190) (lf 9076870067985174806694) (lf 14362001424) (lf 4161159190))))) (node (node (node (node (lf 1161947396767268868) (lf 4228358203) (lf 860263) (lf 1925136)) (node (lf 29138736029701) (lf 13893165191) (lf 679987) (lf 138550545711156)) (node (lf 99517145063557) (lf 6107619411) (lf 141304358887615) (lf 99517145063557)) (node (lf 1433647) (lf 16980353229) (lf 3350935) (lf 1433647))) (node (node (lf 4630683653) (lf 11658900736126696767532) (lf 1941739) (lf 16912449560)) (node (lf 47830433718291) (lf 876621) (lf 1728691) (lf 15436636262)) (node (lf 6912598055) (lf 9003002018649834406084) (lf 3326211) (lf 6912598055)) (node (lf 35737416622097) (lf 17114587351) (lf 3293515) (lf 35737416622097))) (node (node (lf 11208417415) (lf 8523341871) (lf 139104127393965) (lf 15301640227)) (node (lf 155037179789339) (lf 7315497029) (lf 8523833435) (lf 15772336214)) (node (lf 101716168319113) (lf 9076798002144061571222) (lf 3277079) (lf 101716168319113)) (node (lf 434227) (lf 486445941139456036) (lf 3318163) (lf 434227))) (node (node (lf 11745222791) (lf 1459221259950268420) (lf 1144045712696787118) (lf 11275075624)) (node (lf 1368227) (lf 6375989263) (lf 68726725247036) (lf 138553901154406)) (node (lf 1925295) (lf 53332555817045) (lf 3195179) (lf 1925295)) (node (lf 6936804533563976614036) (lf 61029808136231) (lf 3195259) (lf 6936804533563976614036)))) (node (node (node (lf 1204359) (lf 8254906427) (lf 7047258153) (lf 1335320)) (node (lf 10182836929063844724740) (lf 127008023109831) (lf 2007267) (lf 14362001472)) (node (lf 125906229502117) (lf 14698586323) (lf 9445881521099197104318) (lf 125906229502117)) (node (lf 4228243495) (lf 53332690001999) (lf 3293509) (lf 4228243495))) (node (node (lf 13221798021) (lf 16980091067) (lf 1941613) (lf 12080021539)) (node (lf 5838659603) (lf 1486246157188972620) (lf 16980549813) (lf 117661971955796)) (node (lf 127004935774343) (lf 9003002017000365523092) (lf 3227913) (lf 127004935774343)) (node (lf 26941055115281) (lf 6510329948) (lf 3342673) (lf 26941055115281))) (node (node (lf 13745036271623) (lf 35738289143856) (lf 8523735143) (lf 1925155)) (node (lf 14698111123) (lf 14832771277) (lf 16980599003) (lf 15435874400)) (node (lf 8560118009301034123400) (lf 14564384981) (lf 3178789) (lf 8560118009301034123400)) (node (lf 417811) (lf 130307766132901) (lf 3228003) (lf 417811))) (node (node (lf 1204243) (lf 15369674949) (lf 7449747505) (lf 15771959336)) (node (lf 29140078370853) (lf 1712209) (lf 9445872513900345131196) (lf 17046683755)) (node (lf 3288703013) (lf 68725987057749) (lf 3326251) (lf 3288703013)) (node (lf 9002857884217955877012) (lf 495453140528185382) (lf 286736) (lf 9002857884217955877012)))) (node (node (node (lf 1597587) (lf 35738222026805) (lf 128108608659625) (lf 1597464)) (node (lf 14295408787) (lf 15638143173) (lf 2023651) (lf 876608)) (node (lf 1368103) (lf 14698569875) (lf 2105596) (lf 1368103)) (node (lf 7449600047) (lf 69825364418639) (lf 3227975) (lf 7449600047))) (node (node (lf 1543577607) (lf 16980091053) (lf 8389501005) (lf 1597475)) (node (lf 14429642887) (lf 1794255) (lf 1135041811574325428) (lf 14227955796)) (node (lf 26940786663461) (lf 52232641372183) (lf 3244301) (lf 26940786663461)) (node (lf 3288702993) (lf 13060772241828668530722) (lf 3277149) (lf 3288702993))) (node (node (lf 22541666230281) (lf 1614019) (lf 8523735087) (lf 16912769148)) (node (lf 990895282450497676) (lf 1695823) (lf 2072701) (lf 17046683744)) (node (lf 876589) (lf 8255152219) (lf 3309861) (lf 876589)) (node (lf 1482805) (lf 8707908163813707907236) (lf 3342701) (lf 1482805))) (node (node (lf 3025491222364862709779) (lf 125908377182341) (lf 60480387940400) (lf 13087703092)) (node (lf 55528088969221) (lf 53331750395921) (lf 9445872510601273245884) (lf 55528088969221)) (node (lf 7315234853) (lf 12839492374438441861196) (lf 3195197) (lf 7315234853)) (node (lf 3422871575) (lf 8781695141208057757862) (lf 524304) (lf 3422871575)))) (node (node (node (lf 2483101701) (lf 68723839311925) (lf 893035) (lf 15301640216)) (node (lf 14295670933) (lf 1044953874094915720) (lf 2056403) (lf 14228676692)) (node (lf 2751782919) (lf 50583239802948) (lf 3227907) (lf 2751782919)) (node (lf 1450033) (lf 14967070935) (lf 3162443) (lf 1450033))) (node (node (lf 2617434119) (lf 4362592303) (lf 68726792429613) (lf 14362001443)) (node (lf 1677901832) (lf 5436448837) (lf 2056315) (lf 14362083414)) (node (lf 468400752277372964) (lf 51682885550102) (lf 3227925) (lf 468400752277372964)) (node (lf 4362477585) (lf 59930162520101) (lf 3211615) (lf 4362477585))) (node (node (lf 11342520453) (lf 1613893) (lf 140203773452463) (lf 11274813480)) (node (lf 319523) (lf 6375989319) (lf 68727664902236) (lf 138553766936676)) (node (lf 10994736881380318609442) (lf 14967087323) (lf 3227943) (lf 10994736881380318609442)) (node (lf 32988906012692) (lf 1892455) (lf 3309935) (lf 32988906012692))) (node (node (lf 1220629) (lf 1468220762757849094) (lf 1007699) (lf 125356405981236)) (node (lf 88255274378863047984037892) (lf 1728595) (lf 69827176546398) (lf 88255274378863047984037892)) (node (lf 15906250925) (lf 16980353243) (lf 3211583) (lf 15906250925)) (node (lf 3355754518) (lf 1908841) (lf 786448) (lf 3355754518))))) (node (node (node (node (lf 1106053) (lf 4094124083) (lf 7047274537) (lf 16912449552)) (node (lf 46730922074117) (lf 15503909063) (lf 67076786634802) (lf 139650057355316)) (node (lf 125906229469349) (lf 5839151123) (lf 9445881521099734106334) (lf 125906229469349)) (node (lf 3288719399) (lf 1826911) (lf 3178821) (lf 3288719399))) (node (node (lf 4630814725) (lf 11658900734477227950124) (lf 1958123) (lf 17046683672)) (node (lf 1677910023) (lf 745551) (lf 9224480056518695862450) (lf 1597547)) (node (lf 6912532487) (lf 8117540287063797563540) (lf 3350935) (lf 6912532487)) (node (lf 4362477615) (lf 17114587343) (lf 3342667) (lf 4362477615))) (node (node (lf 13355901063) (lf 11732696719620923932718) (lf 1067481769849749676) (lf 15302156388)) (node (lf 1269907) (lf 5167947789) (lf 8523833403) (lf 138552827412566)) (node (lf 128105521160357) (lf 9076770979996205891734) (lf 3244315) (lf 128105521160357)) (node (lf 3959857203) (lf 468429893160960036) (lf 3342687) (lf 3959857203))) (node (node (lf 13892706439) (lf 14295867589) (lf 7449976937) (lf 125355600674856)) (node (lf 1466531) (lf 16040730831) (lf 141304224653533) (lf 139653412798566)) (node (lf 1925307) (lf 68725987057755) (lf 3244331) (lf 1925307)) (node (lf 9002857885867424759972) (lf 495453140528414790) (lf 3219847) (lf 9002857885867424759972)))) (node (node (node (lf 1335431) (lf 4501284810151336230938) (lf 7047258153) (lf 11274616856)) (node (lf 10182981044251920580612) (lf 127008023044231) (lf 2007251) (lf 786496)) (node (lf 125906229436549) (lf 14295916691) (lf 9445881518900173848766) (lf 125906229436549)) (node (lf 3154436111) (lf 69825498701911) (lf 3342661) (lf 3154436111))) (node (node (lf 7231862348606289805445) (lf 12685058221) (lf 8389501029) (lf 12080930868)) (node (lf 5838659591) (lf 1695949) (lf 16443547861) (lf 14227865684)) (node (lf 127005338427527) (lf 9003002018649834291348) (lf 3293449) (lf 127005338427527)) (node (lf 3288703017) (lf 6510329936) (lf 3227987) (lf 3288703017))) (node (node (lf 22541666164743) (lf 4362584124) (lf 7449927759) (lf 1335403)) (node (lf 14698111123) (lf 14832738501) (lf 16980598971) (lf 876640)) (node (lf 8560118009301034107016) (lf 14564376788) (lf 3195173) (lf 8560118009301034107016)) (node (lf 12550840499) (lf 130307497435301) (lf 3309923) (lf 12550840499))) (node (node (lf 1543675923) (lf 14295801989) (lf 7315529777) (lf 138549740404776)) (node (lf 55528357437477) (lf 6510223439) (lf 9445872513900345000124) (lf 17047576702)) (node (lf 4094042157) (lf 68725987057741) (lf 3211569) (lf 4094042157)) (node (lf 9002857885867424645268) (lf 131407143297191) (lf 1335312) (lf 9002857885867424645268)))) (node (node (node (lf 873787397950718084) (lf 68723839311931) (lf 15638257833) (lf 14227767320)) (node (lf 117110136283283) (lf 14564237449) (lf 2023635) (lf 1925184)) (node (lf 3154452519) (lf 1744981) (lf 3162371) (lf 3154452519)) (node (lf 4058562945784431820814) (lf 12913288357932669026382) (lf 3260743) (lf 4058562945784431820814))) (node (node (lf 2617319431) (lf 1564735) (lf 8389500973) (lf 1597603)) (node (lf 13745439023113) (lf 1794243) (lf 17114783975) (lf 15772319828)) (node (lf 22542605918217) (lf 51682885648454) (lf 3211535) (lf 22542605918217)) (node (lf 35737416572945) (lf 15504023779) (lf 3293533) (lf 35737416572945))) (node (node (lf 9739988966106397196292) (lf 1630403) (lf 69826438291503) (lf 17046683683)) (node (lf 999903581216882830) (lf 5436465223) (lf 68727732019293) (lf 126459138850916)) (node (lf 483375) (lf 6376087635) (lf 3326245) (lf 483375)) (node (lf 29140480991253) (lf 9003056068993060733092) (lf 3211631) (lf 29140480991253))) (node (node (lf 10403094675) (lf 1630279) (lf 60480119504944) (lf 116560312827956)) (node (lf 55528894341157) (lf 5436448785) (lf 2089087) (lf 55528894341157)) (node (lf 4094009357) (lf 12839492372788973043788) (lf 3244349) (lf 4094009357)) (node (lf 4228177943) (lf 9076843046387410583718) (lf 1597456) (lf 4228177943)))) (node (node (node (lf 4630585349) (lf 68723839311917) (lf 909419) (lf 15435874328)) (node (lf 117110136283269) (lf 1044953874766020744) (lf 2056371) (lf 14362894422)) (node (lf 6912548903) (lf 50583239802900) (lf 3252619) (lf 6912548903)) (node (lf 35737416622121) (lf 17114587355) (lf 3195211) (lf 35737416622121))) (node (node (lf 4764917767) (lf 8523358271) (lf 110016824868412175078228012) (lf 14362632278)) (node (lf 1677885448) (lf 6241787981) (lf 8523849851) (lf 125358687682646)) (node (lf 468396903785332744) (lf 122610110881943) (lf 3277077) (lf 468396903785332744)) (node (lf 91880723694654925561987088) (lf 55531981545509) (lf 3244383) (lf 91880723694654925561987088))) (node (node (lf 1207006484530044932) (lf 55531042086981) (lf 131407143362735) (lf 13087604776)) (node (lf 417827) (lf 7449731143) (lf 68727664902204) (lf 139653278580836)) (node (lf 1417379) (lf 14832853147) (lf 3309863) (lf 1417379)) (node (lf 29140413874196) (lf 61029808365639) (lf 3342703) (lf 29140413874196))) (node (node (lf 29138736029715) (lf 1468229558850871302) (lf 1007667) (lf 126455917625396)) (node (lf 88255274414894044026257412) (lf 5839167571) (lf 69827176546366) (lf 88255274414894044026257412)) (node (lf 15906218149) (lf 139103053717709) (lf 3277119) (lf 15906218149)) (node (lf 4161060886) (lf 7047274597) (lf 15301640208) (lf 4161060886))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xcda264c4230991 0x2e2379c279071a 0x12440f746f58112 0x42c11781e583ca) (w 0x12fc280410b8132 0x124617f833883df 0x1bde26e847d0639 0x13c237cc47d0a01)) (q (w 0x772278c4f50916 0x1bee0e284f58112 0xe8625c83a10681 0x1bf602780530009) (w 0xf561ea848d07b5 0x574122811703f1 0x147c2a6856701fa 0x1428b851d0a32))) (q (q (w 0x1bfe05580b887b7 0x7ea380c44d09fd 0x121419c470388fe 0xcbc24783268e0b) (w 0xcbe0e281fa864f 0x1c1e25584cb09d5 0x1382384c2ff063d 0x5140f4470b897e)) (q (w 0x125c1a4414583da 0x9bc19543438686 0xf9a04fc09f0693 0x179c2cf470d8766) (w 0x1c4620284768e1f 0x1a42389c2890091 0x187238ac65d0832 0xa1c1fb47178832)))) (q (q (q (w 0x1c6e14383468e33 0x77a38ec4bf09f9 0x11f427e471f838a 0x1c8e13383248e43) (w 0x13b2392c4bf09fd 0x1b6c0b447278996 0x1ca60718101020e 0x1402395c2890685)) (q (w 0x12640f4472d847e 0x64c0c781f88e5f 0x1cc61338326831f 0x1cce1b1842d09e5) (w 0x1cd625684ab0ced 0xab42b585c50b49 0x7440f4473782ba 0x1cee14480168e73))) (q (q (w 0x15b60ae85270ad9 0xf1a39ec2ff0641 0x12b4277473f8906 0x12ac19447418466) (w 0x123c27747438706 0x1d1e14483468e8b 0x99c1c08095064d 0x1d2e205861c8e93)) (q (w 0xcb23a6c23f04a1 0x9b43a7c1ed094a 0x1cea3a8c4b3020e 0xecc1e3473b84ae) (w 0x38c072814a8ea7 0x1d5e21684f08eab 0xc823acc4c50a01 0x15ac0ae475b890a))))) (q (q (q (q (w 0x1d7622685028ad7 0x1d7e20b812d0299 0x33618a80cd06c1 0x1d861d9844d07cd) (w 0x7e23b1c3810e61 0x6f41294765847e 0x1da613683d68ecf 0x159c3b5c5e10a39)) (q (w 0x5fc224476d800a 0x5a23b7c3d107ae 0x1682115c22b0462 0x8c615680050ed6) (w 0x16823b5c1c503b5 0xe3c19b47718bc2 0x32c1be83608ee7 0x1dde22083d08eeb))) (q (q (w 0x129a3bcc44107a5 0x7e20e9c1d3099e 0x8d40b4477b838a 0x3cc1e3422d845a) (w 0x149629385248efb 0x149e18e84810785 0x1ce23bfc25d07a1 0x3cc09e47398126)) (q (w 0x13723c1c40d0f03 0x8fc3bd4785897e 0x1e2624083208f0f 0x5a23c5c4cd094d) (w 0x87412944d389a6 0x1e3e055833c8f1b 0xeba3c8c43709bd 0x1474002479385f2)))) (q (q (q (w 0x121418f47958a3e 0x15405e479783be 0x1e6e10e84e08f33 0x5a23cec2c509b9) (w 0x22438f479f8256 0x1db63b6815c8f43 0x2243d1c47f03b9 0x196c3d2c79b043a)) (q (w 0x8743d147a78cba 0x159c0ae479b8f36 0x1ea624181f88acf 0x1eae18f847d09b9) (w 0xab23d6c47b0785 0x8a40b445a18b42 0x11f42704229845e 0x32c1b047af863a))) (q (q (w 0x74a065c4d1073e 0x6e43c147b18626 0x1ece04481de8f07 0x147628f851d0df9) (w 0x140228fc44307a5 0xdac18e46fd88fe 0x146428b80048f6b 0x134e21584d28a2f)) (q (w 0x146606d80df0f65 0x2f23dbc39f0a21 0x1f405c47b9814e 0x132c28447bb8142) (w 0x1efe0e281fc8f7b 0x1f0603e83630651 0x7f23e1c46d075d 0xf5a3e2c33b090a)))))) (q (q (q (q (q (w 0x10bc26e427584ea 0x1f2604280be8f8f 0x1f2e331838f0ce1 0x137a3e6c3830651) (w 0x16f23e7c4370442 0x1c3e1cc82ad0e1e 0x13f23e8c1b704a5 0xb441e947d388aa)) (q (w 0x120c1e247d587ae 0xf9a3ecc1df0faf 0x1f7619d87db8902 0x5a23efc44d09f9) (w 0xecc1f447e188ba 0x1f9624083ea8fc7 0x137a3f3c47b07cd 0x10bc1e547e9885e))) (q (q (w 0x45413b83f68fd7 0x1f963f2833a8fdb 0xf1a064c0c90421 0x113435947ef84ba) (w 0x1fce226871c8fe3 0x7aa3fac4b707ed 0xfea3fbc48d0946 0x149400247f98976)) (q (w 0x1fee22684728a4b 0x17aa3fec3b307d5 0x1dc42c447ff8376 0x20061328771855a) (w 0x142a401c42f086a 0x201626981690492 0x143628684930a1d 0x118a230c42708c1)))) (q (q (q (w 0x3940984463884e 0x119621384648263 0x1122223c425088d 0x38c0884449884a) (w 0x44e07181128223 0x4a221fc41d087d 0x36c07d412981ba 0x116620f845881f7)) (q (w 0x3f21dac4210769 0x36c07f40fd81b6 0x143e02d875e81ff 0x1da23afc4a90ef1) (w 0x12a428f4769895e 0x9d625782748a3f 0xf6a3bcc41d1005 0x148c00243db81b6))) (q (q (w 0x146e28d80048a47 0x572002c5210009 0x15940ae45218ac6 0x5762b4815c8ac7) (w 0xab22b2c59d0559 0x168c15645698b3e 0x167e2d282ac8b3b 0xc22156c5a70559)) (q (w 0x17341da43098b5e 0x16962e883b48b47 0xed22d3c5cb0769 0x17241da45af8b9e) (w 0x17262f284c8876b 0x1562264c5e90991 0x178c2c845598bc6 0x16ee2f185ba8b23))))) (q (q (q (q (w 0x1592290c5e30a41 0x178c1da45658bc6 0x153e2f3854e876b 0x146a2bac5e70ae9) (w 0x179c2b1451b8bce 0x15a62f385688ac7 0x17222d3c5e70b4d 0x178429645c98bce)) (q (w 0x14f62f0853c8a5b 0x15722a8c5e10aa1 0x17842c4455d8bc2 0x16562f085948b13) (w 0x168a184c5e10611 0x176c2a945a38bc2 0x172e2ed85d88aa7 0x165a2c5c5db0b15))) (q (q (w 0x176c00245978bb6 0x5762ed815c800b 0x14ba2cec5db0b39 0x17142a0452f8b8a) (w 0x16362e2858c8a83 0x16da2ccc5c50b31 0x17142e145b78b8a 0x148e2e285228b87)) (q (w 0x160a2cfc5c50b3d 0x16142ab45838b0a 0x152e2c2854a8aaf 0x14c22b0c5850ac1) (w 0x16142a145318b0a 0x15ee2c2857a8a87 0x5a2b8c5850ae1 0x96400b42b38566)))) (q (q (q (w 0x95612a801684b3 0x5a2c2c635002d 0x95c00b45c58d4e 0x96e12d801684af) (w 0x5a158c2b1002d 0x197c00b42b7856e 0x173e35180168b9b 0x5a2e8c69d002d)) (q (w 0x1aa400b45d98d12 0x178635580168bb7 0x5a2f1c69f002d 0x185400b45e58d4a) (w 0x17a635080168bcf 0x5a30ac675002d 0x5415c40178bee 0x17de31b82b8802b))) (q (q (w 0xae2005c00b0571 0x19442fb40118022 0x36606c85848573 0x96a2c2c64f0b89) (w 0x3842d2425b81d2 0x16be07085ae8b4b 0x169a1dac0e10769 0x3842d145a781c2)) (q (w 0x171631585cc8b47 0x17422e6c6470b9d 0x18cc2ec45cf8c76 0x176632a85da8ba3) (w 0x178a2edc6590bc1 0x192c2f245e18c7e 0x179630685e68bc7 0x18522f3c6430bd1))))))) (q (q (q (q (q (q (w 0x17bc00b45e98c5e 0x17be07987d8802f 0x13942fbc42d07b1 0x18d607983ca8c2b) (w 0x18de079873f03b5 0x197e0e481c70ed9 0x19d6223818109dd 0x143c0a5817b0225)) (q (w 0x772089c12d082e 0x113433f417b838a 0x1a260de82508a1f 0x1b7a34ec40b0cf9) (w 0x102c36e469f8816 0x1a8e20586b08d43 0x50a33ac67509d5 0x1a9e0dd86a580aa))) (q (q (w 0xcb2354c0f303b5 0x11fc35446ab84ba 0x112c27f473f8fd2 0x200e24d84bd07f6) (w 0x1372403c58704c5 0x8c2404c3c508f6 0xec2118c3030602 0x5fc223480b85e6)) (q (w 0x13b427781e705a6 0xd2a406c4930932 0x1d6c0ee480f870e 0x1e8e3d184e09023) (w 0x204e08d81210ed9 0x11ca40ac4cb0a15 0x1ef421688178896 0x203411f86bb0e4e)))) (q (q (q (w 0x94412982370426 0x1a2c35184ad0372 0x14842b98226901b 0x112c23984331033) (w 0x132c11e83a50a22 0x94c11b82050972 0x7540dc82510a26 0x206e35a863909aa)) (q (w 0xd2a40ec0a30f29 0xfa240fc49d050e 0x20861d9844d023e 0x1ac4406881b0d15) (w 0xe2c3ac480d8d46 0xbbc17982ac8eb3 0x208e26284fc9037 0x208a412c43108e1))) (q (q (w 0x47c3f148238716 0xec43998478904f 0x20a60e780c88e67 0x20ae05e81f70281) (w 0x80a416c1cb0ed9 0x1ab4406882f8266 0x20c60dc8252901b 0x20ce20e841f08e5)) (q (w 0x20d606e80db0279 0x13341ce83110ee9 0xc4c059807a8eeb 0x24c06381d10627) (w 0x20e62ee8458906f 0x20ee2cf85d3087d 0xf0408e82310639 0x20f60a1814101ea))))) (q (q (q (q (w 0x21c04080a70a49 0x2e241fc0bf017a 0x1492420c0a30102 0x210441f8053009e) (w 0x210e0e681fa907f 0xeec24348458146 0x21261b2831c908f 0x212e1b2838b0759)) (q (w 0xec423c83630ead 0x7d41df8486909b 0x213e05e81430282 0x11ca428c48503f5) (w 0x7a422581c3108e 0xd6403e82650a22 0xeb418f831d070e 0x8c42c7881b06ca))) (q (q (w 0x126417982ef107e 0x2dc0e181fb046e 0x99442781e9009e 0xc741ac807d010e) (w 0xd9418083ad063e 0x80c41f858f1036 0x213e17984110266 0x1cca429c3a50a21)) (q (w 0x20d425684cb109e 0x213e208880d1066 0x20fc40d884b0c11 0x213c289884d05f2) (w 0x203420888351066 0x21360258142901b 0xca2427c36b1015 0x215e04e8855869a)))) (q (q (q (w 0x216618584ad0706 0xf0c1e280f504c5 0x15942d8837690b7 0x203242fc35110bb) (w 0x14742b3480d90b2 0x13ca28ec23d1056 0x1542fd48598706 0x203434682511056)) (q (w 0x274194480d8822 0xe8614083a090c3 0xec2431c37f0e45 0x542e8486585de) (w 0x2032433c00b0022 0x11fc0fc480d8466 0x21ae08e81fc90d3 0x1b7a436c42d08e1))) (q (q (w 0x107c238486f878a 0x1912439c41d10e3 0x21d606d80e1078a 0x17d243bc2e308e1) (w 0x20340dc88798376 0x2076053881c901b 0x21ee185834d0689 0xe1c19487bb0689)) (q (w 0xc2c1d883af06c6 0x21f622684708f77 0x1e12395c0b50e55 0x10bc1e1487f86da) (w 0x220e1b683b09103 0x21fa442c4bf0fd1 0x15cc111487f885e 0x22261048521110f)))))) (q (q (q (q (q (w 0x10bc1b684e509ba 0x8242b6881a9117 0x139426e83b10982 0x10bc1b68808911b) (w 0x1a54445868a911f 0x6bc34c86910c62 0x20340ea81b90346 0x8242b288869117)) (q (w 0x137417782f30982 0x10bc077847909ca 0x22461b68833111e 0x814123815d0afd) (w 0x45c0e5856a9127 0xf041dd813d090e 0x14c027831d0a46 0x206c41e830106b2))) (q (q (w 0x20d41d683b105de 0xeba41ec433109e 0x206c156847705c6 0x1dc442d48959066) (w 0x205a3b8c47b0982 0xe941b2850d107a 0x210441f86f1112a 0x9444278237047e)) (q (w 0x20cc41a86dd0d32 0x9440ca888c902f 0x10bc44880ef08e6 0x20f61b68833111e) (w 0x85c10f88410a39 0x20f4348825304a2 0x20cc41a81d5102e 0x22341b388948a3b)))) (q (q (q (w 0x87c17981950ada 0x94423c8473042e 0x1ac4345842f04a6 0x20cc28a851d0d72) (w 0x1044406888b106a 0xa1c38686e48a3b 0x2084372481784ee 0x208625c84bb0de2)) (q (w 0x2841d687c10171 0x205c1a08347070e 0xd3441087bb08da 0xc2c25984110dba) (w 0x137421188888f77 0x12cc42b47c189ca 0x1f041b188178616 0x68c0d7842f10ea))) (q (q (w 0x10443dd81d50372 0x20fe21184dc8f83 0x11bc1d84841911a 0xd8c43048419082) (w 0x1f04322834d1082 0x20340d181af0f76 0x1eee28e830b0966 0x17643a3c0b50e8d)) (q (w 0x27441b832b04de 0x20841a6830b0966 0x14c13147c18dba 0x7ba410c1430796) (w 0x210622c856d040a 0x55c0ca82510445 0xecc41080ef1082 0x15ec2c385d710b6))))) (q (q (q (q (w 0xea444a85650ad2 0x1dc43f484dd06ce 0x11e423982ef05e6 0x175e4198835085e) (w 0xd0a3b8c1cb090d 0x2d414480110746 0xdec1c0826f0b9a 0xc2c1a683290656)) (q (w 0x12cc04e88370db6 0x20d626184e09043 0x2082420c4b90a21 0xc5c3dd87c10bae) (w 0x754208880d0a3a 0x1eee0dd85fa8a3b 0x1b1c3dd883d0bad 0x75428e863d0d7e))) (q (q (w 0x27a28ec80d0822 0x62c27f409f8966 0x107c27f45d78312 0x80c0f247bb8846) (w 0x61c43485d68f83 0x941e5480d8312 0x12ec14383409043 0x98c292858e907b)) (q (w 0x14ec0484857804a 0x10841e2485b8a2e 0x109c0cc822a90c3 0x120c1f5486981ca) (w 0x6240c381fe9113 0x20fe20e883e9117 0x149a446c16f09c9 0x20d2448c43b04be)))) (q (q (q (w 0x1eb426e4895842e 0x1a6a44bc43b057a 0xfc1f54899874a 0x62c0c387e29137) (w 0x14c04380be913b 0x22861d983c4913f 0xc7c191825f0461 0xb7417183e69147)) (q (w 0x229e2c78262914b 0x98a44dc03d1135 0xe9437848a9857a 0x22b610682469157) (w 0x2082457c3b30785 0xb241e5482181ea 0x2041bb48b18586 0x16842ce87950b6a))) (q (q (w 0x22d611987c09167 0x22de0f6849f09dd 0x22e6211841f09f9 0x22ee06e80df0ec9) (w 0x8ec45ec4c70a01 0x230618d8856917f 0x22da461c2c90785 0x8cc0f648b7895a)) (q (w 0x231e14383f0918b 0x22da464c3b31135 0xc2c19648cb8466 0x233e11984f2919b) (w 0x13f2468c42d09d5 0x234e1c883af05b6 0x93a430c41d10c1 0xef424348d58476)))))))) (q (q (q (q (q (q (q (w 0x1eb63d684de877b 0x4fa3dcc04f0f71 0x442e648d78046 0x223246cc00b002a) (w 0x12e440f488d82e2 0x236e28a850a903f 0x14c0a1481f903e 0xd3438d48dd81ea)) (q (w 0x27419648df8616 0x219a471c30b11c3 0xb0429348678d2e 0xe4428048e5857a) (w 0x23a610281fa91cf 0x23ae20e84210785 0x95a476c4c709fd 0xb0437b48ef802a))) (q (q (w 0x87c3b648f1857a 0x23d61b683ac91e7 0x235247bc4c109c1 0x6ac2b548d5842e) (w 0x27445a419f833e 0x2c00885e0916b 0xe9c47cc6c5002a 0x23f62e3839891f7)) (q (w 0x1cb247fc3010639 0xfaa480c1fb08fe 0xecc201882705be 0xc2c41e4903823e) (w 0x3bc1e5483d869a 0x141c24d83f0920b 0xe441c5859e920f 0xe441c585a09213)))) (q (q (q (w 0x24361a883989217 0x1aea424c3011091 0x112c281490f874a 0xe741d188669223) (w 0x245622c84729227 0xdac48bc2f50761 0x28413b834a9233 0xd2c25083f69237)) (q (w 0xdb42178526923b 0xa0414488ee8a4f 0x27e185809e91df 0x94a48fc4c109b9) (w 0xe8c1a04921843e 0x1e2c15c49238502 0x249612d825701ce 0x4c2480c23f1201))) (q (q (w 0x249e1fb83f10332 0xe44485859504f9 0x24ae44582509253 0x24b606e80df03f9) (w 0xeba497c89d04a1 0x10413e48a5914a 0x9942c685d29263 0x10ec12f86f68ba7)) (q (w 0x8f409281f89267 0x24de09381fc926b 0x15ac2b38523103a 0xb6c16b83e69273) (w 0x6c412948a5914a 0x24ee1cd83408363 0x24f613080870645 0x137a49fc44b07d1))))) (q (q (q (q (w 0x8fc1274941843a 0x87421787ac9287 0x251e2058666928b 0xec24a4c2f908f1) (w 0x161c132494b85f2 0x10143fd494d8a2e 0x253e1c3850a8ff7 0xce2407c2fd101d)) (q (w 0xc2c19249518156 0xecc1ff83c492a7 0x87c446825292ab 0x2114092882c911b) (w 0xc7a416c1ff03f6 0x7e24abc35106ae 0xcea4acc0dd01be 0xac194495b8156))) (q (q (w 0x714243495d864a 0x26c137832692bf 0x258e08381ec92c3 0x12dc22d828307e1) (w 0x259e104877092cb 0xd1a4b4c4bb118d 0x9b4195496b8976 0x12ec38d496d895e)) (q (w 0x25be1e7832c8e37 0x1da242cc4ab10b1 0x9b41ea4971876e 0xca4167832a92e7) (w 0x25d60db8250859f 0xd124bbc4bf0e59 0x111a023c341008e 0x87437d42d185a2)))) (q (q (q (w 0x25ee05a834a92f3 0x25da4bec26d07a1 0x12ac431497f871e 0x2606185834d10c7) (w 0x144a4c1c11503fd 0x12743a2498589ee 0x261e1d1872a8e8b 0xa2c1db812d0fe9)) (q (w 0x262622687248feb 0xf5a4c5c055017d 0x8fc126498d876e 0x264605081fa931f) (w 0x7ea3c8c21f0f21 0x26560e28993847e 0x76a4cbc1b908ed 0x3ac1ea4999843a))) (q (q (w 0x26761b6831c9337 0x7f24cfc28b07e1 0x9b44a949a18142 0x268e10e824e92a7) (w 0x7f24d2c0890dfd 0x542e749a78e0a 0x26a635b80110016 0x1db2414c2491051)) (q (w 0x24d40fe823900de 0xbfc19d49ab83f2 0x26be25b83f0935b 0x26c616483510559) (w 0x1cda46fc4bb11bd 0x14924d9c243048a 0x1eba4dac0830116 0x542f249b786da)))))) (q (q (q (q (q (w 0x26e6311800b0022 0x26ee055870503f5 0x254a32fc65f03b9 0xc4449d4953895e) (w 0xc6c0bd493b8972 0x2bc43580fc937b 0x15ac2b385230aa2 0x27060ba84e4937f)) (q (w 0x66e0cd82eb08c5 0xbae11089c103b5 0x2bc0fe80410675 0x270e16b827e9383) (w 0x21d24e2c59f0991 0x27a43ac645085e 0x10bc404409f869a 0x1c863908338938f))) (q (q (w 0x24b24e4c10d0a3d 0xd344b6492d8156 0x84c27949cb8616 0x11e41298363085a) (w 0x27360de82f90762 0x12b426586310bda 0x24b430545ed8c82 0x231e1db88c68c83)) (q (w 0x37406f87650c61 0x195a2f6c5ed0cae 0x4b406c492d9176 0x18f4143883707ee) (w 0x9c40fe860b0156 0x12dc1db810707ae 0x102c31486490c8a 0x18c44968411080a)))) (q (q (q (w 0x37c06e85ed07fa 0xe1c28640d9895a 0xe3c27e45ed8896 0xdb43844629897e) (w 0x273e20483e8925b 0xe9425c80d9103d 0x256411b86410c7a 0x37c06e81fd0142)) (q (w 0x143240fc8bb0cae 0x37428a8405127e 0x18f41d280d901c2 0x195c4ac82370c82) (w 0x207c32440d99176 0xcb206cc63101b2 0x1dba06ec4af04da 0x9b406e83b70702))) (q (q (w 0x102c3248645095e 0x3861fe864d080a 0x18c606c85190c59 0x111a322c2130ead) (w 0x164c13f41838306 0x19361c184ee8c93 0x132c32646578426 0x195e25586568c9b)) (q (w 0x1f321bbc2bf06ed 0x10043fe475780fa 0x146628c86388f9b 0x1ff618584ab10a9) (w 0xb4c224481f8706 0xd3428c860a90ab 0x36431686410c7a 0x1d5e25587568a33))))) (q (q (q (q (w 0x182a45dc07d0e3d 0x1d5c0ef460b8c62 0x18b428c80db01be 0x182c31c830b01b2) (w 0x21d2318c6410c7a 0xc2c28c896d01c2 0x190431e860b0c72 0x37c06d81df00fa)) (q (w 0x18c432980d90c5a 0x36e1a6895281b3 0x1f8a06fc4b311c5 0x100446440e18802) (w 0x182e20e89b08a33 0x24ca316c3ff0ec1 0x1c089463186e2 0x44e20e883a800f))) (q (q (w 0x200a31cc40b1101 0x6cc490463d8926 0x194e25b88da8c83 0xfd61fa849507f1) (w 0x1a1fcc403104d 0xdc4448400780b6 0x1d8615f88e48eaf 0x23c2401c2bf112d)) (q (w 0x3cc38f482786e2 0xd941b582ac9077 0x1df61d9877c90eb 0x13c445b849d12dd) (w 0x274119838309de 0x5fc168832c9103 0x1d0445b84f1093a 0x12ac1c1809d0466)))) (q (q (q (w 0x225e200877c9123 0x814037889b0ed9 0x4f40ef81db0312 0x47c0e2877b03fa) (w 0x5bc0ed476d81b2 0x47c0e2876d027a 0x232644e813c8edb 0x7143b6801b03bd)) (q (w 0x47c201813f0edb 0xfe420f80f30766 0xfe420f876c91b7 0xecc08f8403027e) (w 0x107c21985668edb 0x169424348e381b2 0x23c607c81de91cb 0x7f2499c0d91299))) (q (q (w 0x29419d493f823e 0x81c0fc494d860e 0x1ea41f44953840a 0x2ea3d4c18b0312) (w 0x1b6c46c49598156 0x2f4037885691b3 0xce24b7c0d9017e 0xe2418289b1814a)) (q (w 0x98c2c385650a2e 0x16f41cb49d181b2 0xc441a549d38ad2 0xda418e49d58972) (w 0x3642928933055a 0x2b40e681fc93af 0xdc43ce831c93b3 0x138401288f28f3b))))))) (q (q (q (q (q (q (w 0x23ce06c831f063a 0x2324edc19108b1 0x277606c85170a76 0x269a4efc16d01fd) (w 0x11741fa49e18156 0x279622e851093c7 0x12dc1fd84270fc1 0x2b405789dc8fc3)) (q (w 0x64423b49e78156 0x5c408949e9830e 0x13824f5c47108ee 0xf405849ed843e) (w 0x1cda058c1fb03f2 0xf1c1e282c50866 0xe4c27e49ef81b2 0x1c0c27f49f1898a))) (q (q (w 0x27d62cd827e93e7 0x3641c983950e6d 0x13d60e384f493ef 0x27e624684a10659) (w 0x27ee1d782bf0759 0x145a409c0d91025 0x364002451781b2 0x146e06c851a800b)) (q (w 0x1492118c0d90461 0x3643ca452581b2 0x148e06c85228f2b 0x15b22b5c0d90ad5) (w 0x3642b3456d81b2 0x148606c85208acf 0x5722b1c0d90ac5 0x364451415d81b2)))) (q (q (q (w 0x1cde06c87369147 0x20620cfc0d9033d 0x364460481981b2 0x22ce06c88b29183) (w 0x215a42dc0d910b5 0x364449485781b2 0x207606c881c9127 0x20b249cc0d91271)) (q (w 0x3644d5482d81b2 0x26ce06c89b29357 0x26d232fc0d90cbd 0x3644df49b581b2) (w 0x26fe04a85c481b3 0x27f6291855f0251 0xdde1bb859d0b69 0x25c635f89710d81))) (q (q (w 0x15aa463c413118d 0x145c29449ff8a46 0x3cc501c0591403 0x1552502c1df11e2) (w 0x74503c0fd0a46 0x2243d98a050276 0x28161ca85028277 0x121c45183551389)) (q (w 0x2c00885e6938b 0xab2504c6d1002a 0xdf44dc4a0b8a4a 0x8e40cf4a0d870a) (w 0xfa2507c24f04a6 0x47c508c1fd0906 0x494122877a9427 0x1e7e072879e942b))))) (q (q (q (q (w 0x285e2b285b106e5 0x76c0ee8023140d 0x13f416c8470940f 0x3dc0ed4a1988a6) (w 0x4b414783f69437 0x1bc4ee4a1d8976 0xe341c485a0943f 0x71405581fa9443)) (q (w 0x28961b6831e9447 0xd8c1b684f10dd5 0x104c4be4a27884a 0x25f62148425095e) (w 0x109421584ab09d9 0x28ae4be86da9453 0x28b62d0859504fd 0x502517c11f03f1))) (q (q (w 0x7145174a31823e 0x9b425783d0945f 0x2ea519c429084a 0x944004a358112) (w 0x28e621b8736946f 0x28ca51dc11f13c1 0x28f624886b70832 0x214a51fc21902f5)) (q (w 0x12dc2844a418972 0x291613b83f49487 0x27d2523c30710b5 0x12144ad4a498a4a) (w 0x29360558a4b83fa 0xfcc1f8811504ee 0x109c21489690d8a 0x29461838486949f)))) (q (q (q (w 0xce2529c4f9090d 0x8c418e4a55815a 0xac03b825694af 0xe3c05589008057) (w 0x10ac25584ea80ef 0x1ca41e94a59884a 0x10940b381650db6 0x1bf40fc47298852)) (q (w 0x2ac428895a8dfb 0x286e10d8a1a90a3 0xc723f7c7ef0659 0x5840e04a5b86c6) (w 0x214c377416582ca 0x8dc213842b047e 0x1b6c25887288383 0x214e19a81fe8e53))) (q (q (w 0x8c07d4a5d8f9a 0x29861d786d094bf 0x298e0b981790789 0x70411f84b90ddd) (w 0x85410d856c8383 0x47c444876494cb 0x85c10f87369113 0x2806500805694cf)) (q (w 0x1f9613d80af0fc9 0x1372534c5510acd 0x22a4535c4c106d2 0x47c52e8a3a94db) (w 0x222442986fc9477 0x177a429c11f047e 0x114439b48898ada 0x29c61b687a494df)))))) (q (q (q (q (q (w 0x137a539c0f312a9 0x9c4e84a75897e 0x29de0d9873693a3 0x140253cc23f1311) (w 0x2042280c23f071e 0x10c439b4a7b8112 0x1fc49c4a7d8866 0x159a540c08514ff)) (q (w 0xa40884a83903a 0x4461c7878e8053 0x1e3e07587a10d6d 0x76a542c07f1415) (w 0xda447f4a87838e 0x3d413083c69513 0x48413d87cc81eb 0x2a361ca82ac9517))) (q (q (w 0x23b2547c81d0171 0x12ec4634a918476 0x1cdc1028724918f 0x2a560e684869527) (w 0x28aa54bc11f07d9 0x1134515c6e3085e 0x2a6e15f8a169533 0x9041d8856d1035)) (q (w 0x84c0bc8a270476 0x94c28982511096 0x2002513c4f70836 0xc7418f8a9d810e) (w 0x11a427e847d098a 0x106c1d582f305de 0x289c34b4a9f8c46 0x1a0c10284f4944f)))) (q (q (q (w 0xe3c39b851d11da 0x10c420d838b0722 0x1e52550c6230772 0xec2551c567023a) (w 0xe4455089eb0592 0x11ac2378a610716 0x1b4451381a3035e 0x2962530c66d0822)) (q (w 0x13dc1d683630a26 0x225c3714a598dd6 0x1a0c2c48263107a 0x2374218851d1216) (w 0x1044311841b0772 0xe3c36283870d6e 0x2a861c180da912f 0x1b1437588970db6))) (q (q (w 0x225e35b8a59071e 0x225c52cc1b90d2d 0x225e33686d114c2 0x104423c82f90c09) (w 0x90c4764a6194b2 0x2a9e41e86e2954b 0x19b4368889714c1 0x68c2358a92912f)) (q (w 0x2a7c1c58391144e 0x10bc20d836d0e16 0x28aa513c435086e 0x1c92515c4bf0fbe) (w 0x10dc20d8a991366 0x28ac1c8838b086a 0x1a5a513ca270d6e 0x1f4c1028737043e))))) (q (q (q (q (w 0xd9c50c841b03de 0x289c26e84df06de 0x2a9a3e9c4bf0822 0xea43628471089a) (w 0x1adc3e98387071e 0x12fc51384dd06da 0x19b420886d1112e 0x225e0dc824c8fa7)) (q (w 0x1b14513c0ab0921 0x13041a884dc9457 0x2a4e52086c494c3 0xeb41d783671035) (w 0x47c3f086e29533 0xcf44d38277022a 0x59c32881610156 0x188c3e986ef0852))) (q (q (w 0x10ac11b8a930cda 0x2a4e3e986ef084e 0x2a7e05280a90a49 0x2a4c553c2510d2d) (w 0x6540ba856a9527 0x72c40d83e908f2 0x7f429185250906 0x14c027813d13b2)) (q (w 0xe240558a31023e 0x12e425b86c50dc6 0x109c21582370a22 0x188c3e986ef0836) (w 0xe1c368866d0822 0x137a3e9caa71526 0x1cda549c4c30432 0x29643e94aa785de)))) (q (q (q (w 0x5bc39b466d8cda 0x1b8c20b83f48fa7 0x45433684270fbe 0x105c5274a5988fa) (w 0x87c0d9824c949f 0x10144b486e29553 0x2aae214842707fa 0x11c2556c81b075d)) (q (w 0x97439e4aaf82e2 0xf9c02089d09563 0x25541d987e30786 0x12b434149d18836) (w 0xbbc00d88b29567 0x27ec05c80bd060a 0xce402083ad075e 0x1b4420d89a7067a))) (q (q (w 0x1a0a55ac6230156 0x12a451983d30f1e 0xff420586db0e52 0x28ce25d8a4e8f1f) (w 0x1a5a55bc52d0acd 0x2ad455cc6c50382 0x13cc10a8ab2956b 0xd9417782130e6e)) (q (w 0x93c0d981a706c6 0x9441d683af13f6 0x1b44212841b0856 0x13ca559cab50dd6) (w 0x1adc1b182130956 0x10ac55983ad049e 0x2ad437586d1084a 0x28ce51986e29567))))))))) (q (q (q (q (q (q (q (q (w 0x2742559cab30d2d 0x1b6c21784dd06de 0x1b8c51e83e504f2 0x11f452c86ef0fc2) (w 0xcf419c811504ee 0x58447a80ab134e 0x19b421481670ca2 0x274636886231566)) (q (w 0x2acc33687f31465 0x28f64e886c50c46 0x8dc51e8a410ddd 0x274436284270856) (w 0x1a0c4d18696947b 0xeb435b8363102e 0x27443628a3d11ea 0x1ada4e8cab30da2))) (q (q (w 0x1b6c4be8aab1456 0x188c202840b0dc6 0x16d41ba49d193a2 0xe43ca459d8b3a) (w 0x256c05e8081010e 0xbfc51080ab0dfe 0x28ae31189d10836 0x10ac25689cd0c09)) (q (w 0x2fc01e813a8c0b 0x2240e2877b0dea 0x6cc30286890d06 0x1b140e08251108a) (w 0x1a5c311884f1456 0x292a09dc6d10dd6 0x18160558039006e 0x28ae510852d00b1)))) (q (q (q (w 0x274433681330836 0xd8c4674a3d8036 0x109421582f30762 0x27343028a3c919f) (w 0x2ac34b80b9017a 0x1adc25588cf0856 0x1bac36886230276 0x70c4c8887a919f)) (q (w 0x28a428984b9094e 0x10ac0e0824f0426 0x12ac4e883870852 0x1b140e0c6970616) (w 0x1bac09d86b7119e 0x1d0c14a814c919f 0x125c1c18201065a 0x1f402581150a22))) (q (q (w 0x2e405e81fd046e 0x1bbc05581c51446 0x109c21586c5071e 0x27441c3866d02ca) (w 0x70434186230956 0x1b4409d86b7119e 0x1094375878f0dd6 0x4ee33686230852)) (q (w 0x1d4062c20b0189 0x152c2928845039a 0x158c2ad4165855a 0x82e15f84788383) (w 0x137414ac2bf08e1 0x70409446eb886a 0x1e3e37587368383 0x233e4e8838f1571))))) (q (q (q (q (w 0x1b1446789891465 0x1b444e8866d071e 0x1432467c13b0c46 0xe1c21382370a2a) (w 0x233c377813b09aa 0x1e443c7499193a2 0x1b8c34b83e5024a 0x9dc0e581150fc2)) (q (w 0x214438181fb03fe 0xe341c480ab1322 0x106c0b3865102c2 0x188c36889d10852) (w 0x58646786ef0276 0x1b1425c85150a0d 0x10ac46786ef02c2 0x13544e88387084e))) (q (q (w 0x8ec2b5413b8276 0x12243bf41618482 0x1adc0448a4f0e7a 0x1a0c555897d0d8a) (w 0x102c37186db0e52 0x109409d83fd080a 0x4ee33686230852 0x59e22687e70e01)) (q (w 0x1e5211dc5191359 0x4f40a080af003a 0xbfc3ce441b93b2 0x109e2638700884b) (w 0x76a214c21d112d 0x11ec1f4442b82da 0x188e22687df0a0f 0x194629085730449)))) (q (q (q (w 0x1cda336c11f13b1 0xdbc48b46838712 0x1ade05787948d2f 0xfa2362c1270fc9) (w 0x76a368c18d032a 0x714126877b026a 0x2c400285448db7 0x15160bc84788163)) (q (w 0x1b8e2cf80ef0ad5 0x1bbe02780a90175 0xe4381c0410281 0xb6423b472984fe) (w 0xfc50f477f85c6 0xbfc24883370f1f 0x1ca403789ac8f3b 0x16842a18595011a))) (q (q (w 0x9c0a147e7855a 0x233e499831c912f 0x2a7c292827b0675 0x9941a888fe922f) (w 0x26b24bec58f055a 0x48413d8141006a 0x97c461831c8243 0xd561aa84869187)) (q (w 0x8ea4c8c2df0e39 0xa9c1ba423b84f6 0x28a6298805893a3 0x149419d804f0e05) (w 0xda447b4703953e 0xb5c1b285a091ef 0xebc19b89fb075a 0x1d841d84a3385fe)))))) (q (q (q (q (q (w 0x28f612f831c8ec3 0xfe44ec841f1415 0x21842b44a41823e 0x9fc4ec8593026e) (w 0x9843028a411492 0xc844ac89570586 0xbfc4ad82dd063e 0x2552525c0ab0922)) (q (w 0x107c471856701de 0xfe43ca8239047a 0x2922471ca8b1476 0x2040438a4f85ba) (w 0x20447187b914b3 0xbfc4ad8a4b010e 0x20b2471c0ab0922 0x2884332482d847a))) (q (q (w 0xecc13d88c30f2a 0x2ac24882ff12b6 0x19ac37f8081010e 0x293c4ad48e391c6) (w 0x21c055849105fe 0x238e47186ff0102 0x238c527c6050179 0x21b427948e38156)) (q (w 0x2aae256869b0996 0x21d2559c2dd0ac9 0xc7c1c680b9153e 0x13c05d4ab585fe) (w 0x2aee020813e9573 0x2af6054804f0676 0x72c55fc57d048d 0x7f428d819509f6)))) (q (q (q (w 0x47c5458a3b07f2 0x20404380ab0922 0x27dc55f4a3b9496 0x3bc0c488c30ac6) (w 0x7fc24181cb0282 0x4744e0804f157a 0x256c5258a3b14b2 0x1a54055849105fe)) (q (w 0x18140b24a3b91c6 0x25644ab82c304c2 0x256c16e831f0642 0x596055849105fe) (w 0x238e4718a3b0cb9 0x137a51dc0a51265 0xaf41d84a598986 0x2b0643a831d157f))) (q (q (w 0x1c0c29289df1579 0x47452447038aae 0x2af611f885303fe 0xb741a883970d1e) (w 0x1c0c2e38a270676 0x1bfc04380810156 0x2b0e17f81d511c6 0x21c2562c23f09fd)) (q (w 0x182c56188750752 0x1bfc04380810e06 0xcec16e81d511c6 0x21c651382ff0156) (w 0x2af2561c2a312f9 0x2af617f833b05ba 0x2af41cb82ab1585 0x289c19d82dd0d1e))))) (q (q (q (q (w 0x20405587030b8e 0x75447186ff010e 0xaf41324ac785fe 0x1c0c2c78ac70762) (w 0x238c37f80870102 0xbfc438831d03aa 0x4fc4ef814090e3 0x2b2634a8874958f)) (q (w 0x24ca565c195048d 0x7c4994acd8586 0xb7400f8800959f 0x2fa568c33b0176) (w 0xc8455a8ad3803e 0x2ac5684ab585fe 0x19ac4718a2712ae 0xbfc18f83210586))) (q (q (w 0x2b4256ac87111c7 0xc84161849112ae 0x2ac56bc2ff063e 0x27cc1f281fe95b3) (w 0x16f41cb823f15b7 0x2b7616e851b1492 0xab256fc8710cc9 0xe42928ac19582)) (q (w 0x19ac56f8389017a 0xb7456a8081010e 0x2ac24882ff0676 0x136c0f0487190e2) (w 0x1a0451d8ad095ab 0x7242434ad18dde 0x2b5c56784230842 0x1bbc51d4adf8176)))) (q (q (q (w 0x255c3778ad115be 0xbfc18f83210586 0x1bbe51388711496 0xe5425f84250559) (w 0xa9c56144258726 0x28ee044867a854f 0x2562377c8710dde 0x1bbe377808700a6)) (q (w 0x2f23dac25f0f69 0x1e5454f8a4b809e 0xe241c68a21055a 0x1a0455a8081010e) (w 0x1ed617f87b5144e 0x2043da87031581 0xbfc3408ab5010e 0x21c45138389071a))) (q (q (w 0x782377c9a50dde 0x238a381c21b01ee 0x21c4377865b0112 0x1ef2438c61b0f6b) (w 0x1ef625b845d0496 0x238e16b82df132d 0x24ca560c2df08e1 0x6e40a14ac3815a)) (q (w 0xfd2568c01f004e 0x3fc09e49119222 0x2b8610b8a5895bf 0x47c4998027027d) (w 0x6ec17d4ae3959e 0x15542c6826495cb 0x2ba60dc883295cf 0x2bae13c811b0e6d))))))) (q (q (q (q (q (q (w 0x21d4576c2d7075d 0xfc056852515df 0x98424882ff066e 0x1a641198aaa95e3) (w 0x4fc0fb8a049557 0x24cc516802705be 0xfc0568ae3159e 0x225e00f8896940b)) (q (w 0xcdc1b282c31409 0x21b2502c49105fe 0x28b427982d705be 0x12c40568ae30996) (w 0x1a4434c82330d36 0x28b2567c03f0ce6 0xb0c0568ae311c6 0x28145678365007e))) (q (q (w 0xcdc161836315e2 0xdb41b2849105fe 0x281616b8ac091c7 0xc84438862111c5) (w 0x21c63da82ff063e 0x235a471c7b50c25 0x8c0a148d78036 0x2b3e0dc8ac18036)) (q (w 0x1ed44718af18f3a 0x108424348e390e2 0x2bc43474af38846 0x159a57ac8710f6a) (w 0x943c741a18342 0xbfc248831d066e 0x2bde43887b50f1f 0x2be6076821b03c1)))) (q (q (q (w 0x2b438f80f31265 0xb0c2488337007e 0x2bee17f831f0642 0x2bec57ec0f10e3d) (w 0x2bfe237814295f7 0x50c034c0691401 0x5de0b781771603 0x159c03180ed03b6)) (q (w 0x292451782450486 0x163c13282a1057a 0x22c3ca8539136a 0xbfc0e28af30106) (w 0x2c1612188bc9607 0x3cc0e280ed07b5 0x2c2616f8a48960f 0xdd42da858b04c9))) (q (q (w 0x1624132458b8586 0x161c13c83b48b6b 0x136424382651002 0x159a1dac2c30b16) (w 0x10fa585c1af0346 0xda42d04b0d8592 0x6b40d04b0f86e2 0x61c500813e8343)) (q (w 0x6863ca85670342 0x27420d6c219150d 0x2b9423849d18542 0x1a60348140950f) (w 0x2b9640981a10279 0x18dc52484db13a1 0x22c18d86350efa 0x159a3bec9b50b72))))) (q (q (q (q (w 0x2c4e09e8b11822e 0x2b3618f8acd0641 0x233a4d5c11f1355 0x2bf2467c2a113a2) (w 0x20ec5664afd8116 0x2c4a58acafd05fe 0x76c10d8215033e 0x16e44674b17838a)) (q (w 0x65423948cf8a4a 0x121c1ef84729633 0x2bcc58c80d9041a 0xa545434b1b9492) (w 0x364106848707be 0x2bcc5868b1b0f52 0x47c29285d50b5a 0x64c03142959492))) (q (q (w 0x121c1ef84708327 0x1a43d480d9041a 0x24cc15e82c5058e 0x2bcc0768295063a) (w 0x28bc0c9811f038a 0x14e417f88cf1492 0x254c0d041938f2a 0x4f40ed829582de)) (q (w 0x233c524811f0326 0x64e17f81c515e6 0x82424383bb08e1 0xb84163c177044a) (w 0xc7452489c305be 0x1df43b681db162e 0x714579819301e6 0x14942cd852305fe)))) (q (q (q (w 0x1a20c9c7950aee 0x121c02f84c31622 0x270c2d782a105c2 0x166c2918af31492) (w 0xf7e3ca85350a4a 0x275c18e82c509c9 0x159a29cc795161e 0x130c3bd89d78312)) (q (w 0x16bc1ef8487026a 0x3b40ec853904f2 0x1e5417f81c515e6 0x2b941ef45398a46) (w 0x76c10c82210342 0xbfc0e28af30a72 0xb840d08b0087bf 0x29244e1805f0432))) (q (q (w 0x1db431881db05d6 0x64c1ef80f30efa 0x1e542cd8535162a 0x7145798afd0a4a) (w 0x2bc05687b505fe 0x7d40cb85668327 0x121a0f9c1cb03e6 0x1372106c1f9041a)) (q (w 0x64c57a42e188fe 0x64e17f8491066e 0x28ca1efc31b15f5 0xfc037808b0f2a) (w 0x14e624882ff066e 0x14e43bec1c515e5 0xbfc1ef832105fe 0x24cc15e83aa87bf)))))) (q (q (q (q (q (w 0xc7c18e806f0116 0xbfc19b803f07be 0x2bc21efc1930922 0x14e61ef88710f6a) (w 0xcdc08f8aed1459 0x400d8023027e 0xd943da82ff0f3a 0x1a541ef887106d6)) (q (w 0x2bda29cc1930a72 0x27a21efc53907be 0x6842cd87811386 0x14942918ae50ad6) (w 0x9840bc81c9038e 0xc842f781df03c2 0x2bba29cc0f310c2 0x124401f8539136a))) (q (q (w 0x3cc43082ff066e 0x280457f89548f3b 0x1e741d582f91386 0x166c041808b01e6) (w 0x64c1ef8539136a 0xbfc19b803f0f6a 0x2aea0c9c8e30922 0xd409f43df8072)) (q (w 0xf7e1ef833b007a 0x3b40ec8161049d 0x1674164820a8a73 0xfa2105c77f06a2) (w 0x2b403a479d9026 0x204e1c6880080eb 0xc844ab82c30b16 0x7145798afd063e)))) (q (q (q (w 0x233c1cb458b85fe 0x14e41ac88718b8e 0x3b44d585a5090e 0x148c4da8af3162e) (w 0x27042c580830f2a 0x14e657e82ff038a 0xbfc0e28af3054d 0x20c4da8871054f)) (q (w 0x131c10748cf85fe 0x3b40ec83db0486 0x13ec1f643db838a 0x5da471c11f145e) (w 0x824112815100c6 0x18e47185a5090e 0xab415e83db03b6 0x2c0c1c983950186))) (q (q (w 0xbfc0e28af3119e 0x152428b8573136a 0x20c28d8537000a 0x26d417f887082ef) (w 0x13e447248718106 0x233e0fe81fb023e 0x76c467833500c5 0xafc43880c307b6)) (q (w 0xc741a8837513a2 0x16e4579853902ee 0x152428b8573136a 0x20c28d8537000a) (w 0x270457e81930b16 0x163da82ff038a 0x1e54002884f1441 0x2bf40c9858b0106))))) (q (q (q (q (w 0xbfc0e289c115e6 0xbec0dd8472800b 0x3cc3b689db08e2 0xa543c0406384be) (w 0xeec031417781e6 0x16b41568359090e 0x2bcc0bb825f0bbe 0xb1a031c2ff038a)) (q (w 0x18c16c82e505c6 0x26d407982ff038a 0x18e04185170ae6 0x5de458835106e9) (w 0x97c03183931519 0x7145798177063a 0x26d42dc80f305fe 0x288443a8a3c80c7))) (q (q (w 0x1e5458b8063071a 0x76c04189b50a46 0x270400280f30e3e 0xbfc0e28afd15e6) (w 0x121a002c1930f6a 0x764272406386b2 0xed4561833a82ef 0x255c0ee836d06e2)) (q (w 0x2bcc57e831f0642 0xa5617f81c51382 0x45c3bd818900d1 0x714076805f01b2) (w 0x76a163c5170a66 0x121c26182c709b2 0xb941718a970b4a 0xdc458782dd05b2)))) (q (q (q (w 0x20c3ca89b515e6 0xbfc0e289c1052a 0x2bf415342c795fa 0x7144e08295136a) (w 0x2afc1cb42a785fe 0x9921bac5c7055a 0xc7415383750542 0x26d42c78425058e)) (q (w 0x140c987b5052a 0x7144e08af315fa 0x6243bd429585fe 0x148c2b581170f02) (w 0x76c04182190442 0x270414a80f30e3e 0x140e28afd15e6 0x6e4105400585fe))) (q (q (w 0xf45738ac6852b 0x416e833b006a 0xb1e0008801054f 0x274a1bac1b90efd) (w 0x210a1dac37515d2 0x2b4429243db815a 0x1eec1ca82c7055a 0xed61da823f07b6)) (q (w 0x13660e68a5307b5 0x4fc13f81f50675 0x121c2928027003e 0xe5417f85af09b2) (w 0x9c00f813e83eb 0x1a3a299c9d90a4a 0xc841618957076a 0x27721dac2ff063e)))))))) (q (q (q (q (q (q (q (w 0x292229bc1b91582 0xe45634539804a 0xcea2d6c11d0b17 0x146c057811d0b16) (w 0x47429b454f8a9e 0x6e423c458b83fe 0x1eee08f827e8edb 0x161c2d685330b22)) (q (w 0xaac4be82650aae 0xcea421c0250546 0xbfc421887193ce 0x210e01280050326) (w 0x2b44ec87bb0675 0x17042a785970006 0xbfc42183970b7a 0x165e01280050326))) (q (q (w 0xa9c19d806f1265 0x942cb82a105ba 0x64c00283b505fe 0xc745748294854f) (w 0xa560c982a705fe 0xa9e11f83db1579 0x162a2cbc02513ce 0x2bc29b458b847e)) (q (w 0xed411f83db0b16 0x1ed40c98005052a 0x5a609d8168852b 0x8a2116c13b0459) (w 0x4ec3b742298276 0x8ae09d822a876b 0x2a29bc13b1009 0x4ec008400b8276)))) (q (q (q (w 0x5609d80148023 0x1e7a2c5c13b11dd 0x166413f413b8276 0x72c2a88b0a8edf) (w 0x164c4e085ad0e52 0x9417f854f0a72 0x135414a868e8a9f 0x235c4ee45ad8266)) (q (w 0x8360e5820c8f3f 0x1bbc002802513b9 0x153c19d48058266 0x1417f8805015e) (w 0x4cc0c985ad071a 0x4cc37786210a9f 0x210e4568486900b 0x164c2cd85a70b06))) (q (q (w 0xf6c19d811704fe 0xc056807113b2 0xe3c1c682ff100a 0x201609981930b5a) (w 0x1bbc4ec87e513b9 0x4cc012811f000a 0x13544f54805900a 0x276446b808c915b)) (q (w 0x47c4ed88ac9163 0x177429d88b1115b 0xdac34a859f0aca 0xbfc402831d0752) (w 0xe3c1c686ef000a 0x4cc0c985ad0712 0x17744568532900b 0x1a542cf82c710ea))))) (q (q (q (q (w 0xc7c19083a906d6 0xe3400282ff100a 0x64c2d68389071e 0x172424348058266) (w 0xcec11c86490b4e 0xc056807107b6 0xe3426a82ff0a9e 0x64c2d68389071e)) (q (w 0x121a2a7c8050266 0x132412885a783e2 0x22c4264c967033e 0x167c2a185af141e) (w 0x153c18e836b10ea 0xe34377800505fe 0xe3c4028ae90712 0x4cc0c984d50b5a))) (q (q (w 0x283c26485328a9f 0x21d42cf82c70b5e 0x153c18f832106d6 0x135400282ff15d2) (w 0x64c1c4838f071a 0x13262d688050266 0xc7c190836b15c5 0x47c4ec87e50f3e)) (q (w 0x1417f85ad0992 0xf6a264c1330dde 0x149408b80711086 0x153e2c180250a66) (w 0x3fa2d6c83f0dd1 0x3fa2d7c53f0aa6 0x276c4f540ff82ea 0x192613f833a8b93)))) (q (q (q (w 0x27da3cfc2dd1459 0x27740e58ac1035e 0x47408b84d9090e 0x2c3c2a188b10b46) (w 0xbfc21284bf06e2 0x4cc0c986ef000a 0x1366377861a835f 0x277a3b8c4c30ee1)) (q (w 0x14fc1ef81210aa6 0x1417f808d13ba 0x48633681330dde 0x14fe09986ef0c25) (w 0x14cc2ca811f03e9 0x154e00585e883eb 0x17262ee811f0b91 0x2c3c2cf82c703e9))) (q (q (w 0xe4c00282ff084a 0x12fc0998193072a 0xe2440941f586e2 0x26742d68025157e) (w 0x13240c982ff06da 0x16bc04644258266 0x274a2d7c00307be 0x1f9619d866d85ba)) (q (w 0x17042d18063072d 0x276408b815d0ace 0xb742d789dd00e2 0x274a031c9e70676) (w 0x87c47b84e5058a 0x48444a842500c6 0x944f3833b05ba 0x14fc3778005063a)))))) (q (q (q (q (q (w 0x18e099819305fe 0x1417f89e70fc9 0x4cc0c98351084a 0x14fc567806306e2) (w 0x6ba031c53f15d2 0x214c27f831d083e 0xe5425f823f0b2e 0x140c982ff00c6)) (q (w 0x15aa031c53f0266 0xdd44e94121847a 0x24b44ab832103ea 0x14fc17f831f06e2) (w 0x1884099819300c6 0x28da031c1330dde 0xbfc18f831d0dd2 0xa540c98389071a))) (q (q (w 0x14fc09980630992 0xaf4162876c835f 0x14fc17f831d035e 0x1ba42cf85c8835f) (w 0xc84163853283eb 0x21d42a181f51162 0xe240d783a906d6 0x1ba414a838d071e)) (q (w 0xbfc264853f00c6 0x4cc37780050326 0x50401a833a80c7 0x7d65318222835f) (w 0x28b457588c90e6d 0xf7c50f833b05ba 0x139426183c1087a 0x140c988f709c2)))) (q (q (q (w 0x9843ab81330dde 0xa5603182ff063a 0xf7c243807113b9 0xd6453083c10776) (w 0xdd603787e4858f 0x221a212c4d7108d 0x25d402b44c98a42 0x46c3f18141032a)) (q (w 0x2343f3856d0006 0x14b429e819f043e 0x167c44a8261052a 0x26744968a21055a) (w 0xbfc1c6838906da 0x1d5c37780050326 0x6ba08dc13300c6 0x14840cf82dd0232))) (q (q (w 0x277429d85410aca 0x211c3c24119811a 0x4640388375097e 0xa54130821f058e) (w 0xbfc384831d112a 0x1d5c00281930dde 0x46e08d813300c6 0x91c1dd820509c5)) (q (w 0xd641c985830a9e 0x45c08f8a2d13ea 0x1d5c00189d907b6 0xbfc031831d063e) (w 0x6be099819305ba 0x7fc07789d70281 0x4741ef80390396 0x2344ee853d1382))))) (q (q (q (q (w 0x9844f3833b035e 0x1417f831f063a 0x6be03181330dde 0x1e7a14ac9b313a5) (w 0x2b44ec833b023e 0x18c3ab82ff0006 0xb1e099819306a2 0x10943b881a103e5)) (q (w 0x11c43ca83bb087a 0xb6417282e30676 0xf7c3ca8b0f05ba 0x4cc377819305fe) (w 0x18c13081af058e 0xdd623f84de83e7 0x45c034818903f2 0x17c0fa82d905ca))) (q (q (w 0x14d42bb8b0f0ace 0x143ab81930f2a 0x6bc16381330dde 0x1dc41e080ef04c2) (w 0xbfc03181f3077e 0x7fc16e829480bf 0x17c057811d0676 0x1d5c17f81f301de)) (q (w 0x6bc1a8836d00c6 0x1fac02fc1330326 0x2acc29d406980c6 0x8c4f3808d0676) (w 0xb1c02f832100d2 0x64c17f81af06a2 0x1d5c09986ef000a 0x684589405f80c6)))) (q (q (q (w 0xeec21e877100d3 0x1e5403441a18f2a 0x1bbc310805e80d3 0x46e08d805f8266) (w 0x6861e083df0341 0x137c10b821f00d1 0x1a61ef83c508f6 0xb8c08b823d032d)) (q (w 0x2c3c2b3819f05ca 0x1f920cfc7950a46 0x1dc40cf80af054e 0x68403480ef077e) (w 0x1d5c37782ff04c2 0xd441b6805f00c6 0x46c16381330326 0x67e217806280d3))) (q (q (w 0x208410b821f0231 0x1a4190819f0f5a 0xbfc08d8351058e 0x4cc00281930dde) (w 0x2ba402f80630eae 0x2904324405f80be 0x15aa034c003015a 0x7fc07787290312)) (q (w 0xf7c545833b0396 0x1e5405789c1023a 0x28842cf859500d2 0x2972034c38d0712) (w 0xfe408f820d1596 0x1a434741198766 0xbfc18e825f04c2 0x46e099819300c6))))))) (q (q (q (q (q (q (w 0x132c22c81a30e65 0x1a6c55584ad0466 0x177408c86730d32 0xdac43a859f0b06) (w 0xbfc1c6838f0752 0xd441b1805f000a 0x18c09981930236 0x230c07a8a4080bf)) (q (w 0xbfc1d989031516 0x17c34740f580c6 0x98412f806880bf 0x18c0c982ff063a) (w 0x98403441198266 0x18c099819305fe 0x265a031c11906d6 0x18c19088b113b6))) (q (q (w 0x21d42cf85430bba 0x3d408c83a906d6 0xbfc1c6838f0712 0x17c37780050326) (w 0xfe430f40058266 0x1426c405f8896 0x4cc37786210266 0x143da860e800b)) (q (w 0x97c48b82ac80c7 0x24f418f831d0102 0x7144e0406985fe 0x21da08cc9b501eb) (w 0x10bc53089d305b2 0x5400885528237 0x67e12e86148327 0x68600580150b89)))) (q (q (q (w 0xa7429c80690e29 0x9dc12e804b0c0a 0x20417f831d12b6 0xd3c38480ab017a) (w 0xcc418b838d0712 0x1a63478613000a 0x5a20d7c3e112cd 0x122439741f38496)) (q (w 0x46617f811883eb 0x207405e86050f29 0x83608c86110102 0x9443ca80af1115) (w 0x15aa14ac23d07b6 0x83415642a7911a 0xe241c682bd1442 0xc7438483b1004a))) (q (q (w 0x2254153420d85fe 0x8742724295852a 0x149401c833a854f 0xbfc0408a9f017a) (w 0xb1c14a8624858f 0xe3451082ad0b3e 0xbfc18e80250712 0x1c2417f831d157e)) (q (w 0x11fc0ed42e580d2 0xb1c15e82ac87bf 0xbfc18e80250762 0xb7443843f98e12) (w 0x23cc4168a48884b 0xcec4f688950c0a 0x924064443d85fe 0x10f621e80bc89af))))) (q (q (q (q (w 0x104290823d03fd 0x23604689dd0a76 0xeec1f1856d0b49 0xf6c4ec8487047a) (w 0x170c14a407180e2 0xa8401283970b7e 0xa5617f831d0546 0xeee4e983590879)) (q (w 0xbfc18e80250849 0x10f404644258e12 0x27b44f3833b00e2 0x10944e9835914c2) (w 0xc7401281d505ca 0x1a444a870905fe 0x7b425183d680e3 0x1a414a8070811b))) (q (q (w 0x2632038c70905ca 0xb94369443d882a 0xf04503407180e2 0xa9c10e82eb03b6) (w 0xc7c04180f5038a 0xeea26cc2ff063a 0x184421280810156 0xbfc18f831d004a)) (q (w 0xb9400284d900d2 0xb9414a806900e2 0x1c617f8069063e 0x76c503816d0499) (w 0x85410d856a852b 0xb9403886d28777 0xb9651d861a80e3 0xf04212c3df09c1)))) (q (q (q (w 0x138e57380fc89b3 0x12b4299c9cd0bd5 0x14e631385358996 0x6141e284330acd) (w 0x7a40f5822b01d6 0x121c3ca81c30396 0x12b417f83b30476 0x1c429c861a830b)) (q (w 0xe241fc406980d2 0x51c14e41eb871a 0x121c0e1814503da 0x12b417f83b3030a) (w 0xa740e18144828f 0x1b3452484171382 0xd3c119814704ee 0xbfc19883170c86))) (q (q (w 0xd6413b8063095a 0x1c44ad82dd13a6 0xc7c040807d127a 0xbfc18e825f04ba) (w 0x2320a2c06903d6 0x1b2c08382330832 0x97418f807d095a 0x7ac03882ff063a)) (q (w 0x1a6031814500d2 0x1a418f820d05c9 0x92c4f2406985fe 0x69c22c4071896e) (w 0x1814459408d88e2 0x2ac0a2c087017a 0x184a0c2c625028f 0x21c1634147828e)))))) (q (q (q (q (q (w 0x132c25681470a66 0xdac1b68351030a 0x51e034838d10ea 0x184a0c2cab50c49) (w 0x6bc0fc41eb956a 0x72c11c8459049e 0x6cc216856d08e2 0x8cc39984f3034e)) (q (w 0x61426584ad03d6 0xea41b6836305fe 0xe342cf85dd10ea 0x51c034836b06a2) (w 0x61617f895a828f 0x9a425080cb1371 0x41c20c83d507a6 0x11c430e842d0962))) (q (q (w 0xd8c17f895b0236 0xb8c16c82d500c6 0xdc41a889d305ba 0x234105411b80d2) (w 0x17042e385cb122e 0xb2431283970d32 0x2041a8859d057e 0x16741618321010e)) (q (w 0x46c312818505ba 0x236034835105fe 0x21c040891708b1 0x82c19085cb0316) (w 0xb0c2e085c708e2 0xb742ce8397057e 0x186c2798185085a 0xd441b182ff0466)))) (q (q (q (w 0x132c26a814700d2 0x2360a3808d095a 0x10f208dc217049d 0x274a0a3c4b1020e) (w 0x1a41a8836d06e2 0x6be0c282dd0317 0xd441b581451569 0x5160c282dd0156)) (q (w 0x1a430881af0cf6 0x13405e408d811a 0x1dfc0d980fc835f 0x22c28b854d128a) (w 0x2b40bd89bd03b6 0x87400280f5038a 0x62c17f82dd0676 0x234034836d0d1e))) (q (q (w 0xf6c06280748317 0x77c19080270f2a 0xbfc07a81c50232 0x288443a80758a96) (w 0x1a41a8838d06d6 0x59456c40c5811a 0x77410a89c48233 0x9841d987950392)) (q (w 0x26d419041658642 0x274c1cb82c30b8e 0x1d42d941eb86a2 0xd440f589d10b72) (w 0x62c06282ff01ea 0x3f203ac08d00d2 0xdb436a408d8a9a 0x1b52062c07500d2))))) (q (q (q (w 0x3140348627028a 0x59438b406980ea 0x1cf412e8a2d0532 0xbb416b8875136a) (w 0xcc41a783af1466 0xbfc19b8277062e 0x184a03ac36b06ca 0x1e3c18f40c5944e)) (q (w 0x14d4312414585fe 0x289c308814506da 0x1d20a2c069018a 0x2bc0a283ad06da) (w 0x18c51380c50922 0x13041ad406380d2 0x18c513861a80eb 0x440d0406380d2))) (w 0x1a45138626828b 0x6380c6 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,57180443811881),(3,8523422683936004055175),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,80273342496784),(20,810742502202318997),(21,7342691439533838475398),(35,9076798002144061571207),(47,1076486761557073944),(49,567511834144989269),(56,1148555359436914863),(58,4612109407376003186714),(59,572010484829003801),(70,14315123785353289572356),(79,118211795656837),(88,25994192743172843956649988),(98,51682885673024),(100,1126004373065261234),(101,140202498285778),(102,1126021967399051411),(108,17614299400529598587940015374877212676),(109,125908847091925),(110,1031445275242807444),(111,990910129817288885),(112,60480052568102),(122,47834259169287),(125,10773132750418941878276),(126,10773348923201055662084),(127,10773389486384832880644),(133,101167217877125),(136,572010484829044761),(137,37480722248671019093557292),(140,477429394961539092),(141,68723839320123),(144,14905446628856175214636),(148,10847144907794660253702),(152,95668787273862),(157,1040433780048076967),(162,981897982156013608),(163,1040457421158785193),(174,1806001728584532012),(176,14905541226988472623148),(179,572014334193483838),(180,102266259734690),(187,4612172457768235868181),(189,4026966036),(193,130307430383757),(194,47834460635161),(199,3355828239),(201,981897982156111924),(205,16040902799),(207,604183958513105492052281958460),(214,68723436593188),(215,13745371881479),(216,35738154803217),(224,262474118076930293647676858374),(233,76473634987712128386293907),(242,846777897163456660),(247,69827377741886),(249,1148522920823586978),(250,1112492474403037332),(276,103915996954786),(277,1139514621721690274),(278,139100905914530),(280,32039670540121858879045636),(298,887298196832829572),(299,896305396087570564),(300,950348591616016516),(301,124804368744580),(314,8560320698775009263749),(330,2028401911310838193864330094723078),(339,563009333223759925),(342,1837526928123871308),(344,923326993851793540),(345,932334193106534532),(347,986377388634980484),(348,119860593524899),(359,9002984002601856114836),(360,130307430326444),(368,68726725247027),(370,98962489647125),(373,563000534513369133),(388,14647120165776485146642),(393,968371786755506323),(403,990910679573102740),(407,4161183766),(417,999917878962077846),(420,9002984002601855647877),(426,441403896880578610),(442,68726724984883),(443,307041169708493863709477290060),(464,1148536666665402575),(474,76171329691790631067287748),(477,14905446628856040955950),(478,4501496501875354517541),(490,1062977070777794724),(493,5838979091),(495,67623992074276),(506,1071984270166769830),(525,119989724911358835788398615),(530,563000534983155748),(531,69825901084731),(532,562985691710398505),(533,270245118056210477),(542,9003051565391419875492),(543,13429788191944442740780),(547,130307430383788),(548,138554371571884),(556,13503584176538181550126),(560,139654017630414),(561,131407076245678),(562,139654017433774),(584,51682885672982),(612,32038895677780574549164076),(617,1148555905367113890),(619,1148555356550946994),(620,37782953708079374922121269),(625,30225949706237499448532996),(632,1153060608667254972),(634,382838957635182617),(640,572024229395619905),(643,554003234286264358),(646,1153061708313116862),(647,1035926878865449012),(651,213856219611140),(652,56631627014151),(653,216055242866692),(654,8412530502476195242009),(655,9335097462319832473764),(656,1751958533056086060),(657,222652312633348),(658,224851335888900),(659,4612154448320481894468),(662,3252489),(663,3318025),(664,3350793),(665,76473782561597640269111320),(667,77380661402821424854696098),(672,3318037),(674,468418345805676589),(680,3252517),(683,3350821),(684,3186983),(686,3252519),(688,3350823),(689,1769972931565568044),(690,1751958535203831884),(691,1783483730447679532),(692,1769972933713313868),(693,1819512527466643500),(694,1842030525603495980),(696,3350833),(698,3219773),(701,3350845),(706,80273342496875),(708,3252549),(709,8043748802220791185540),(710,3318085),(712,3187015),(714,3252551),(716,3318087),(719,1824016129241759820),(720,1783483732595425356),(721,218259904036963),(723,549493036112404519),(726,16912310364),(730,1787984032748314628),(731,3318109),(733,3187039),(738,756685010740740136),(742,1026900988382969956),(743,954843394345042004),(744,80273342496832),(745,1643868844672458756),(747,69827176046639),(748,1134987379439861884),(749,1143994578694602878),(752,963850593599782998),(753,1035908187637710950),(754,80273342496792),(755,80273342496864),(756,810728206269186100),(758,1153061705090981983),(759,3984965149811403989012),(763,9003042556542897651821),(770,47830433603591),(773,1837528577726980174),(785,572014334193680422),(788,572025879535558743),(790,69825901404230),(792,68726255427661),(794,3984965149812410720297),(795,3837377668281373466665),(796,68726255534148),(798,9261305965378909757502),(800,8389140525),(802,1153060607592603709),(806,9445881522748867125436),(808,37480611406061045989883948),(809,9408974522152426127550),(811,1153060609606721597),(815,262461424171356899302904479748),(822,38085074460002242498494535),(826,77380587633871626778149068),(833,2150175607069896729350563697115180),(836,4362584081),(843,68725986926609),(846,125356406022196),(847,139653278580841),(848,138553766936681),(849,125358553505876),(850,3837138962656105013265),(851,468396903651024913),(852,454896551270432809),(853,9003002017000365129797),(859,1787976882365546500),(866,57181517570055),(872,468430992672546863),(877,292768064666509353),(881,2150185509078721687464053985058853),(885,563017031013433421),(889,463924093772251215),(890,46732801155094),(891,563009333223923780),(892,69825297276990),(893,46733271146521),(894,69825297104934),(895,5838675988),(896,69827176489022),(897,454899300049461268),(898,51682885394454),(899,9445881522748330311893),(900,50583374045204),(901,69827377725500),(902,495453140528439366),(903,38085074455495893823635532),(904,60480052396080),(905,7932847631706153353351),(906,128099816046632),(908,9076843046387410722982),(909,1040450275608510614),(910,69827377872990),(911,3557064724),(912,572017632124526614),(913,9003002018649834406093),(914,69827377872958),(915,9445881522748867313852),(916,98531291680769657035685929),(917,122060287959175),(918,69827176415297),(920,990910679573176468),(921,626473226744986175303697694768),(922,139104663273524),(923,32039854985043497118449708),(924,1098981675520925843),(925,968383332164452484),(926,47834460618772),(927,563005482785480745),(928,1153060609606779061),(929,1139529467276443796),(930,1153060607593439420),(931,1108004270019068039),(932,118761551667347),(933,15301681176),(934,8523358256),(935,604181237950540163048856125588),(936,69219120699700039325655188),(937,468430992873914404),(938,1044936279962443912),(939,563007134804648013),(940,69825498669118),(941,46733808001044),(942,69825901346878),(943,9335097462319832735908),(944,3837377684226439815245),(945,118761551667348),(946,69823350849574),(947,4362567697),(948,1044961022799683748),(949,4026966052),(950,486445939729899561),(951,1824013929413140486),(953,572010484829143110),(954,16980336855),(955,76473561146694288360972484),(956,4612176960270029594628),(957,4161183782),(958,7181320245),(959,57180980633648),(960,3837377660034230853670),(961,454899300049428518),(962,69827377856604),(963,69823350874150),(964,54431530385428),(965,76473634987712128990462130),(966,68723839246384),(968,68727664549933),(969,6510329873),(970,218254266122244),(971,414377898519330836),(972,22541666271249),(973,563000535318700052),(974,18279035134983241956529530785224605700),(976,46732801245209),(977,563000534983155732),(978,4612100396326712680473),(979,54407860551667615931891737),(980,468430989384081446),(981,563009333223923732),(982,4612172464368527114300),(983,563000536661000252),(984,76473634987712128721838227),(985,382835108740366361),(987,9408965512754617868478),(988,2751668231),(989,12027628455864977121286),(990,1153061709319823535),(991,3557081110),(992,846776247023599764),(993,61029405671473),(994,47833453740054),(995,68727664844892),(996,29138735923205),(997,9371909852130196578344),(998,56631627399206),(999,68727664451629),(1000,35738154770449),(1001,262470492037476330044412796974),(1002,9003056068993060806820),(1003,486445941139071012),(1004,3984965149811403948052),(1005,495453140528291910),(1006,4058752127208035762198),(1007,69827176489054),(1008,631419243840446821342454792354),(1009,495453140528439334),(1012,68727664844860),(1013,563007134804508708),(1014,9076843046387409543207),(1015,4949452701291341344343972727504932),(1016,1035944471051493460),(1017,69827377815646),(1018,9408884439714383601799),(1019,1022418282630906004),(1020,8781690634858913120422),(1021,69826236964912),(1022,1139531666433941652),(1023,3288670232),(1024,32040223973969267557703684),(1025,563007134804615245),(1027,1747442840008957956),(1028,4612172464368527310884),(1029,6510313549),(1030,8523227183),(1031,9076766467046702309459),(1032,382843355748802580),(1034,9445881522749001416894),(1035,120960709206197),(1036,37480611392548597437677612),(1037,1837526928593731665),(1038,218254736023556),(1039,139102651064468),(1041,69826371133531),(1042,495453140394049613),(1043,68725181653069),(1044,1148555356550946997),(1045,3837206520499141812232),(1047,1515561),(1048,4362567721),(1049,7181500464),(1050,68725651243067),(1051,14429888659),(1052,14905536726140107472942),(1053,55528894308372),(1054,127008492937429),(1055,8389484636),(1056,9408965508355497582782),(1058,4160954387),(1060,53332421550148),(1061,69825498669141),(1062,617050326775963684),(1063,6510256205),(1064,47833453936665),(1066,138554371711148),(1067,3099395315889445421062),(1068,1139548160517644476),(1069,3099287203109908037636),(1070,37480611536681379847323724),(1071,37480611545690228369506380),(1072,58830852235300),(1073,1139529467276443853),(1074,6510313551),(1075,119860593524800),(1076,1139542110049312935),(1077,27490542338055),(1078,130299510718544),(1079,76775201828339497806086180),(1081,7181500496),(1082,15053020599040051159118),(1084,4295368745),(1085,1108007568553975958),(1086,572016533284118608),(1087,572025878931578965),(1088,9445872510600803426485),(1089,68725986992208),(1090,69827377799228),(1092,1652879341253935148),(1094,68725651284013),(1095,4612154448320481894436),(1096,1153060608130326709),(1097,38085074315869460290191404),(1098,68725651284027),(1099,468412297619251205),(1100,122609975935040),(1101,468430992672219143),(1102,468430992873758767),(1103,46731995848709),(1104,486445941273698340),(1105,262473817100029646078455365636),(1106,468430992672825423),(1107,1837514832556367876),(1108,1459212464192790532),(1109,1135029716073300092),(1111,486445941273698372),(1113,20605184100368234123130370946324545540),(1114,1139527815861174436),(1115,77380587498732848476881044),(1116,8523702366),(1117,9999654948),(1118,69825297104955),(1119,69825297129531),(1120,3431436709216217350150),(1122,9335151479123860553876),(1123,130857387729111),(1125,9445872497403442266260),(1126,9003002018100078477460),(1128,9445872513900345000045),(1129,69827176439887),(1130,69827377504315),(1131,468396903785209861),(1132,1026940575633997924),(1133,56631627259945),(1134,3837377657284981891077),(1135,127008023158934),(1136,9003002017000365523125),(1139,572024229395554366),(1140,33539064479766),(1141,58830852235332),(1142,69826370846779),(1144,454892702778163205),(1146,68725987065941),(1148,981902380337037398),(1149,9408843900169905340502),(1150,15053110669932885622862),(1151,50583642480708),(1152,69825297129494),(1154,3984965149812410654761),(1155,633902378211985201893505482950),(1156,14942434715138039472204),(1157,14610393321811267543116),(1158,12913288357382778961998),(1159,1004420928631717972),(1160,70126220825214540153864254),(1161,122609976574016),(1162,906210193905181372407999758382),(1163,123616465476733266517180420),(1164,53332018831377),(1165,9076798001593969074199),(1166,609136625549340423124380074134),(1167,68726725247067),(1168,68723839205421),(1169,1108004270019068111),(1170,42041825443638678169279933591151755396),(1171,74357498236005667501834374),(1172,314468810091802617045861326854),(1173,35738289037334),(1174,563003285574426644),(1175,3837386693622905684015),(1176,1468220762757849127),(1177,3689691126247949647876),(1178,56629211316271),(1179,56628204453895),(1180,2150190451166439119284305637031940),(1181,1148538315999994054),(1182,454914145603756037),(1183,56628204609558),(1184,563017030878896181),(1185,8523358268),(1187,125355600715816),(1188,486445940870610961),(1189,6510313489),(1190,47833453633555),(1191,9445881521099733712991),(1192,51682885648409),(1193,4094124070),(1194,59380540940324),(1195,52232909922324),(1196,47830433693704),(1197,47834259308569),(1198,9003002018649834406021),(1199,67076786634805),(1200,120960776315013),(1201,73752924452054386326446228),(1202,1148545463832297679),(1203,53881573187643),(1204,1071984270166999255),(1205,8523368657784919343254),(1206,1031443076219551892),(1207,3099395315889713774598),(1208,70125593703468927250366550),(1209,1062977070777933988),(1210,35738288988177),(1211,69827377741889),(1212,562996687028002841),(1213,9076798001593970114695),(1215,572025878663061569),(1216,139102651064525),(1217,11207688214),(1218,2105471),(1219,118761685901447),(1220,69827377815614),(1221,22541666254865),(1222,9003056070092773687460),(1223,69823350931504),(1224,572025878461669447),(1225,69823350849558),(1226,69823350874134),(1227,495453138984640553),(1228,562985691106394148),(1229,1062977070777794597),(1230,563003285440184388),(1231,9076870068535266394247),(1232,10133848102),(1233,68723839320117),(1234,47834460495897),(1235,51682885287958),(1236,981901280825409620),(1238,47834460635158),(1239,9408911461862038323398),(1240,423386199231766547),(1241,38387305887874955239481388),(1243,563003285440069692),(1244,119860593524760),(1245,51682885484569),(1247,7859069662060277170216),(1248,47834259144711),(1249,1468229559052197894),(1251,563007134804705316),(1252,9335097462319832539309),(1253,125908511531156),(1254,76473782561597640269111313),(1255,495452590436589606),(1257,38085074460002242498510924),(1258,9408839397120100843670),(1260,5838782483),(1261,13503584176538181550119),(1264,51682885287961),(1265,9408884439712303276198),(1267,391841756427231236),(1268,57179973738535),(1269,307042379040186887255003611212),(1271,2150192940044241336510272697122852),(1272,69826371084375),(1273,69826370846742),(1276,1022438075987951764),(1277,6510329933),(1278,30829305680793252013326340),(1279,32038674249289996760563716),(1280,885524789128048197636),(1281,1475820599486753849348),(1282,59380607868999),(1283,247606143699950350403966746630),(1284,119860593524832),(1285,32039854985043494433767428),(1286,139103053660184),(1287,1819512527936520233),(1288,495453140527923222),(1289,495453140527947798),(1290,69825901010991),(1291,32040076413534074370113612),(1292,572024230133956687),(1293,454899300049502253),(1294,8560329705974398263431),(1296,14610298741271156154444),(1297,47832916992025),(1298,563003285440184340),(1299,51682885672985),(1300,15089616805076205092868),(1301,17614238573116593932890688833116487684),(1302,32040297760945562395926534),(1303,56629010014249),(1304,468430989316923400),(1306,382835107062530056),(1307,32040223973969267557703701),(1308,309517956961044677848734318638),(1311,68723436593172),(1313,9445881521099197178046),(1314,1071984270166507591),(1315,26297236003449925537939460),(1316,3763487110841554223108),(1317,22541666271239),(1318,47833453740057),(1319,47830433710087),(1320,549493036447842323),(1322,51682885648403),(1323,262471096758649569837196558340),(1324,68726724984891),(1325,121501739794500),(1327,10773132750418941878293),(1328,68726725271643),(1329,468429893160902701),(1330,15089914069593136472110),(1331,309517049676330112222369390638),(1332,1319612968828518444),(1333,68726725238869),(1334,97927603561242183510564868),(1335,274854729056008854737420501036),(1336,4612122914324849532953),(1337,486445391383273513),(1338,69827377856572),(1339,262470492037476332243436052526),(1340,69827377815617),(1341,382843355748802585),(1342,32947139749155317058322478),(1343,17614360175956376107124712985208201220),(1344,2150190451166549817764247190577173),(1345,32038674249289997230465028),(1346,2150158270771006059676888792612868),(1348,68725584339012),(1349,463926292795170823),(1351,218254735998980),(1352,69826370871355),(1353,68726724976693),(1354,67076786634771),(1355,495453140528185385),(1356,1837537374558232670),(1357,32040076413534074370138190),(1358,2150183033198901380137632523296789),(1359,1842020078028251140),(1360,139103590605013),(1361,262460819450183666109136388100),(1362,8523726907),(1363,262472608100405039658971807788),(1364,68723839320109),(1366,1837526928593764442),(1367,495453138984509485),(1368,108307734503444),(1371,1193512179262144556),(1372,184661330094096391),(1376,468400752277233669),(1378,69827176546369),(1380,15052980064443844640832),(1382,30226281806164425760096260),(1385,37934829043717),(1386,4612176961917619044372),(1387,32040223960462313543352340),(1389,572013782290120726),(1390,1947346557761475254684861759275012),(1391,5922721126019523290836145675747332),(1392,68726725025851),(1396,58830851940393),(1398,53332622827591),(1401,7181320242),(1404,292763115857453076),(1406,46732801286149),(1410,8523595835),(1411,2576128480483470568411442668683268),(1412,4095636590559383044100),(1413,1783483730447704105),(1420,486445938588909615)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2749055,get4 s2749055 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2749055 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x942034c45108ed 0x4a20b2c23d034e 0x27641ed818b831a 0x18c1c780c48343) (w 0x64409440c58d1e 0x8fc4f981ff07ca 0x82e3b7855e83d7 0xb7c1f281910252)) (q (w 0x1411f85030dfa 0x124417f8337007e 0x156c0f5420d80c6 0x7fc04380410a36) (w 0x2ac08c8185108a 0x314002861b047e 0x1492031c063071e 0x94a0f5c081010e))) (q (q (w 0x5c44c7423b82da 0xb1e25f821f09be 0x26321a7c45509fd 0x18c106435b820e) (w 0x175c1264063818a 0x83622a8472818b 0x1b3a1fcc17301f9 0x107c21184fd071e)) (q (w 0x16ec2d4453580c6 0x6f41d482fb072e 0xaa420e883308e2 0x1c2420f82ab054a) (w 0x1b642588962854b 0xe5e03e831b11d6 0x2ec302801f15b9 0x84c1b683970642)))) (q (q (q (w 0xaac20e84df09ba 0x18840c280ab0d2a 0x70c002866b0d02 0xbfc2118487039a) (w 0x1b620c2c0630842 0xaae075810710c2 0xa94256807d1189 0x1a5429a81850dd2)) (q (w 0xbfc21184870386 0x19ac34082ab0842 0x1882002c063000a 0x160318005144e) (w 0x108421182ff12bd 0x1322002c00500c6 0x6160ca806382f2 0x20a2152c1030a3d))) (q (q (w 0x5a2155c16909a6 0x175c10643978886 0x14e60208a488a6b 0x14f61c682790679) (w 0x14fe228812507d1 0x11ca2a1c4351471 0xba2a5c47905b6 0xdc4fe402f80c2)) (q (w 0x75e0eb83c680c3 0xfd2062c2410189 0x9c40842418896 0x122424a83d68a9f) (w 0x7f416e85388aa7 0x124617f833b0922 0xc8229cc11503f9 0x6344494583877e))))) (q (q (q (q (w 0x288c2cec1fd0b2f 0x9ec13c8a0a8b4b 0x16be09389fe8b53 0x11da120c2770481) (w 0x10643fa45b385f2 0x77c10d80fc8b77 0x29a407e45bf83ba 0x170e0de89488b83)) (q (w 0x1c9a090c2390241 0x5cc32845c78886 0x10f22e5c2050b93 0x1ea30ac0eb04ba) (w 0x8b4277407b8932 0x1bbe1b5831e8c93 0x1a4a384c0f1160d 0x19142f747178fbe))) (q (q (w 0x171c29b464583c2 0x8ae40a824b0456 0xf5a2e3c0c902d1 0xfda397c271021e) (w 0x10443074771808a 0x1e7e20889468f1f 0x19c23dac4110cd1 0x104431547e58822)) (q (w 0x1fd620586ca8fcf 0x196a402c45d07e5 0x42421e48138822 0xa0c1fa481584e2) (w 0x20a620880049043 0x29439e8ad31265 0xfe437d482d8152 0x257c34043f98f42)))) (q (q (q (w 0xbfc08c84230842 0x102c00248438112 0x214e1c78a26908f 0x1c7a36bc4050dad) (w 0x184a30ac73d0c2a 0x2012421c6731086 0x201625b81690276 0xfca3bbc2690eed)) (q (w 0x219c0b4813b08be 0x18cc24984cd099e 0x97452d84ee87e7 0x147c1f984ad06b6) (w 0x8cc1db81070ebe 0x101432e86910d26 0xbfc42184110816 0x12421f9c00507fa))) (q (q (w 0x21c0f6845f8386 0x2ac39e807d0102 0xd6c1e9825d09d2 0x1a4c0838613076e) (w 0x197420584050d22 0xfcc42184ad1052 0x22821adc00507fa 0x45412043f38806)) (q (w 0x7ce12481f28483 0xeba124c2ef075d 0x148c1dd42f185e2 0xe5e26783968923) (w 0x13c2267c70903b5 0xe5e11684ef072e 0x29ba28fc1a70775 0x3b40ed4843889e)))))) (q (q (q (q (q (w 0x21de1cd89d490e3 0x2202443c2c31181 0x104457448818962 0x1cbe258872e9117) (w 0x2472450c4091461 0x8a415548ad8976 0xe5e25483968557 0x29f22a1c41d0a85)) (q (w 0x107c42148b1883a 0x1ea609287a89087 0x27ba001c0030341 0x8cc39c41a190c2) (w 0x5fc1684739895a 0x13cc252832d079e 0x12b41c181e9093e 0xb46119809d03ca))) (q (q (w 0x1d021e7c8811121 0x8fc511449f86c6 0x2246142829a9103 0x2306229844d1491) (w 0x842461c17908e5 0x5cc40c40d181a2 0x2326203813c8423 0x77a444c88908b1)) (q (w 0x104433248cf81e2 0x1bf4120850291c7 0x8fc3b9c38f0ee6 0x204c4d2878e91cb) (w 0xbfc47248eb800a 0x23be00288e587fa 0x11744d7828b04ad 0x80c3f387390556)))) (q (q (q (w 0x1e7c1db872f1392 0x10143da87e507fa 0x1ed239cc00511d6 0x1ce4002840511ca) (w 0x1ce600288e306b6 0x239636f84010dcd 0x2f41c686051491 0x21c51380ab12b6)) (q (w 0x24ca475c2ff0102 0xe447582bd0802 0x2ac4ad80bd0762 0xc7401280050102) (w 0x1bfa479c2ff063e 0x143a583dd11d6 0x1b5e20586d691ef 0x240e24d848d09dd))) (q (q (w 0x1436b88f70fe9 0x187c4168ad691ef 0xbfc18f82c30dc2 0x101433f482d8e7a) (w 0x1a0408c8610923b 0x97421e80eb0e3e 0xc54065443d8e7a 0x1ddc50689b90bca)) (q (w 0x189c4b288150b76 0xff421e88ef11d6 0xd6c2548739000a 0xc5647b83b707ba) (w 0xc5417286150cf5 0xc5647b84a90e72 0x26941adc4050c3d 0xc5618a8005123a))))) (q (q (q (q (w 0x10f60a98215140d 0x23dc18a8ab1028d 0x101441646158e72 0x23dc1dc80050c2a) (w 0x41c28988ca8c2b 0x97417f831d06c6 0xc5447b807d028e 0x179a39ec6150e72)) (q (w 0x23ac1c38a09019a 0x74426b45e7944e 0x127c2f2880509d2 0x16ec4b285e70c1a) (w 0x12a41e983dd102a 0x132c1b181070ebe 0x97417f831d0e7a 0x23dc1db82a5028e))) (q (q (w 0x141fe8739062a 0x23ac30f43158c2a 0xc5400284050d9a 0x3cc32243158c2a) (w 0x78407c865e893f 0xd4c19b44d78e06 0x16ee2cc859f1386 0xdfe1bc837f0289)) (q (w 0x584127851f04a1 0x179e20785ee8a3f 0x18561db84130ed1 0x19160ba816d08f1) (w 0xe9e1d3839f0325 0x17e20b0c1b302c1 0x5f40a4465f939a 0xe4524414982fe)))) (q (q (q (w 0x5fe1dd84d682fb 0x586127816104a5 0xeea1e3c01f078d 0x58628f816102a2) (w 0x7720d2c1a504a1 0x291442841c7838e 0x260c05589f30896 0xc1c4fe44d78156)) (q (w 0xc1c57985628a3f 0x81409489fd0ab6 0x63400e860502e6 0x288c0fe895902f6) (w 0x1c0e05581c50e3e 0x269c120c2410e41 0x2542f447398222 0xce4122851e8e7b))) (q (q (w 0x147e05589bb134e 0x8ee10d823b03c1 0x1ce61c780ab0e71 0x12f426585010c4d) (w 0x18543a585328a03 0x12ac309861b0a02 0x18723afc3150c2e 0x3ac3af48058c2a)) (q (w 0x1d7e37f86110e3e 0x1dce1c786f90ee5 0x7f4416c0410679 0xe0c32448cb815e) (w 0x13c58446498956 0x23ae05e833d0e42 0x1a3a477c0a91495 0x9144fe80410222))))))) (q (q (q (q (q (q (w 0x2ac511899503fa 0x13ec47548f7838a 0x15ac585817908e6 0x1c24291879503b6) (w 0x90c34a811d0822 0x288c4ca81fd048a 0x2140e280ab11ee 0x1dca475c3dd00fe)) (q (w 0x1dce20b867b047e 0xf6c560811d10b5 0x196c40981b903fe 0x8fc05583150ee6) (w 0x1dce3af88eb0ce6 0x36607980ed01b1 0x2ac4d3882d0a3d 0x3660e280d88a3f))) (q (q (w 0x192626587bd0c91 0x148c4fe83bb141d 0x7f411e80bd0c0a 0x1b3c34787bd9446) (w 0x2141ee80ab038a 0x1ef2416c75f00fe 0xf7434d80ab038a 0x1bb43af807f010a)) (q (w 0x63424847bd8ee6 0x7640a1813d009e 0x18144fe48eb84a6 0x23de05e81fd047a) (w 0xce419d838d02f9 0x21640a4844682fb 0xa4413389e3045a 0x12ac196874301ba)))) (q (q (q (w 0xa5c20b83830996 0xe0c255832d0e86 0x21640c180d48293 0x4ac12a822d018e) (w 0x5241378267000e 0x132c255832d01ba 0x1d5417e80d58706 0x2f4025841702fa)) (q (w 0x1f4055820107ba 0x280a0a4c07f010a 0x206c39941838c0a 0x13c12985250426) (w 0x27340c1888b0372 0xbf418280dd0f3e 0xe0c25580bd02fa 0x1fc042807d0156))) (q (q (w 0x2ac3cc85f482fb 0x5240be865d052f 0x1d7c41684cb07ba 0x11140b441498f7a) (w 0x23ac12840c98192 0x104403f80850372 0x111e0558a4e82fb 0x111c4fe817d0d15)) (q (w 0x71451181fd031a 0xc540a486b50156 0x1d7c03f808507ba 0xb5e16b88b28293) (w 0x8dc223c6890be5 0x1d0e25b845b0a22 0x1c13780cf0bd1 0xc3406e832d06c2))))) (q (q (q (q (w 0x1e1d387430326 0x12843bb869d1399 0x105c06a80070be6 0xe0c317867b0996) (w 0x1e642f940078ce6 0x80405580070cb6 0x1cd433b875f00fa 0x5243b98687062a)) (q (w 0x33e1828338800f 0x1c30d43938726 0x145c29d808e874f 0x23c01181da811f) (w 0xf6c28088cb0cae 0x1d7c28981c5047e 0xe3c30883150c2e 0xe9e0038627074e))) (q (q (w 0x140607580f31009 0x184a29dc30714a9 0x1dea1d3c007074e 0x9fa32bc245022e) (w 0x164419c833b071a 0x2804294830700de 0x4f40a1803700ae 0x16464e681b91582)) (q (w 0x1406307878f0a02 0x25943a587771371 0x17ac250830d139a 0x132c255860d01aa) (w 0xf741008501082e 0x185c255875f00fa 0x186c1d384cb062a 0x1c30980070c22)))) (q (q (q (w 0x6e40de85f081ab 0xb2c17380108a03 0xb9e057886a8597 0x1d0e07987d70d51) (w 0x18dc355c07d0d55 0x1aa23aac4ab093e 0x72442b475f838a 0x71449f477383c2)) (q (w 0x18d23dec0ab0f1f 0x2ac3cc46358d56 0x1f5e1e786868d57 0x1b3229cc53907ed) (w 0x19ec33286cb14e6 0xf64014832c900b 0x21430285228053 0x8f411c856b00fe))) (q (q (w 0x288c50d80b9017a 0x15aa416c1c50156 0x64439b48578486 0x21ae1e7867290b3) (w 0x133a014c26d0051 0x714173853b0486 0xb9c45e8708899f 0x71429d84cf03b6)) (q (w 0x1d0c34844cf9172 0x19cc216879f0426 0x1d5434348bd8cba 0x19a2465c6df0ce2) (w 0x1a42475c7df074e 0x143a49fc2130eaa 0x13f4475893f074e 0x127425e88cb071e)))))) (q (q (q (q (q (w 0x12ac45e870709d6 0xe0c119879f0426 0x12ac31a849e917b 0x21aa31ac7d7093f) (w 0x13bc216849d093e 0xe0c34884ab09e2 0x127e3cf88bd0cba 0x127c109850104a5)) (q (w 0x21ae255864c8faf 0xd8c27784bd0e59 0x19c43e588bd875a 0x232e255833110d6) (w 0x127426586350dbd 0x12ac27884ef085a 0x44c58c87368c6b 0x1e7c1c1863491d7))) (q (q (w 0x12ac45e46359196 0x1f5c31a88bd871e 0x2764047449f893e 0x71417387bd023e) (w 0x18cc32486928c6b 0x5ec46b86348c93 0x8cc3394635823e 0xc5431a86488faf)) (q (w 0x23a324c4110426 0x19243eb48cb8a76 0x12dc34946498d36 0x21ac324865c927f) (w 0xe3c26746498d36 0x1f5c324865d0426 0xbe40dd8478899f 0xe9c25e871690d7)))) (q (q (q (w 0x12ac1c183cf09de 0x1924267838f09ee 0x8e40d98938874f 0x94c042807f047a) (w 0x2e40e28a230cd2 0x2ac335865b01aa 0x84c1d383cf0c1e 0x133e10983a71062)) (q (w 0x1926255864d0ce1 0xd8c23985ed0759 0x132c39384ef085a 0x1a1c3de86e68bdb) (w 0x17b431383cf000e 0x6e42558251046e 0x17b626783a70c92 0x13bc1db896506fd))) (q (q (w 0x1f9420284cb0f6a 0x12ac2f683fd0822 0x1d321bfc4cf093e 0x22f41bf449f8372) (w 0x1b321bfc3a7099e 0x8dc2258a430c6a 0xf3c33d824d08e6 0x238c18a8707085a)) (q (w 0x1a3c0dc84cb0426 0xe0c1bf86650daa 0x126c24e8028874f 0x12ac3fd842d09d6) (w 0x1d0c24e88d08053 0x1b32267c4ab0eaa 0x133c36580d50052 0x238c1e782350cf6))))) (q (q (q (q (w 0x1a3c0dc83a70426 0x1b32014c37f0cca 0xe0c014423581aa 0x12ac32686d48053) (w 0x284a1d3c37f0052 0xdfc34744cf889a 0x10b43fd823489d7 0x199427581b9074e)) (q (w 0xdfc1c183cf09e2 0x6cc09040298052 0x254211ac253049e 0xebc1778377060a) (w 0xc5426a89fb075a 0x27342f8437f8cd6 0x1e7c275c4cb074f 0xa4255865d0a26))) (q (q (w 0x1aa43b986368bdb 0x14c54f463581e6 0x192602987c88c6f 0x193622782790e19) (w 0xc5426a885d0759 0x2ac30947078d2a 0x1c1c38bc3050672 0x18d2383c9fb0492)) (q (w 0x252c2fa46358426 0xe3418a885d0e4f 0x1c1c26a86950712 0x1d0e43c84788e0f) (w 0x1e7c38382f30862 0x1bb23aac6910bda 0xf942c847739172 0x11cc3c180f30bde)))) (q (q (q (w 0x20e22c8c40f0372 0x206407789550b76 0x10b423981950b22 0xcdc19c84f3007e) (w 0x9441828213040a 0x13541b183771062 0x16460dc840f062a 0xeea2ddc4310ed9)) (q (w 0xcea2f7c783031a 0x20e654f8525060e 0x22ba352c1b70d49 0x2942c78a491152) (w 0xce454f842d007e 0xc1446e84f3066e 0xd8c42e85910426 0x13541d683af1062))) (q (q (w 0x12ac0dc840f062a 0x132c27b85ed1116 0x164601487550a26 0x16442ddc2f30b75) (w 0x17b420787550492 0x89c21989048b23 0x16242b985ef1152 0xe3451085650b3e)) (q (w 0x17ac46e82050712 0x6e441882510762 0x132c25589cd10ba 0xe3420780290a26) (w 0xe242f687551116 0x16ec26a83150b22 0x16463aa85ed081e 0x132c25589cd0bfd)))))))) (q (q (q (q (q (q (q (w 0x1e7c3aa80290a26 0x1c5c1bb45918b22 0x213414d45bb85de 0x9b430a841301d6) (w 0xec416487428bdb 0x104432e870705e6 0x104c1e845ef8cba 0xdfe1bf860e8e0f)) (q (w 0x740b98ab700ad 0x187c1f28141027a 0x65405582770bda 0xcdc216803f08e6) (w 0x81418284f30672 0x20c412883770426 0x132c1bf81b91116 0xbb417c82ef0a26))) (q (q (w 0xeb41d789fb06c6 0xa4255831509aa 0x1f2a02bc5ef0b22 0x17bc255833109d6) (w 0x47c4ed437780ae 0x5e42ee813d08e6 0x814475859f02e6 0x84c265873305e6)) (q (w 0x222c418851304a2 0xe341c483770372 0x12ac26a8057071e 0x17bc2c883b90052) (w 0x129c0f180dc80af 0xc34008825883c7 0x1cbc27381e3061e 0x3543bb83d112ca)))) (q (q (q (w 0x132c1db84b70c2a 0x101428987b504da 0xff42c880290956 0x1ada02bc0570fce) (w 0xcd429c40ad815a 0x158400141e384ee 0xeb44fd85ba866b 0xdde18a84d5075e)) (q (w 0xf840a683c30e29 0x2f40fe804b022a 0x184c10086930156 0xb0c23c8471033a) (w 0x13541d8885d0592 0x53606a8133062a 0x2f4042807f0305 0xbe430980ab0172))) (q (q (w 0xddc1c68389029a 0x75402b81330d2a 0x1fc292414d838a 0x24fc2884183810a) (w 0xb24238844b07ca 0x132c26a83b11166 0xddc1d4872686ef 0xe1c1c68389046e)) (q (w 0x14ec4ec88450676 0x181434a885b060e 0xc5405c80bd0036 0x5360a686130156) (w 0x53425584cb0a65 0x18144e68a0286ef 0x2e405e808500fe 0x4cc25583770156))))) (q (q (q (q (w 0xdfe0a684cb00ae 0xf8600d853b10b5 0x206c1f281b30e21 0x156430180030ac6) (w 0x16429585290a62 0x211419d818d0472 0x273442d830713b2 0x181400d83e10712)) (q (w 0xddc05580b9017a 0x15c09984ab062a 0x5361bf814d0996 0xe0c04e82330ea1) (w 0x27ec18282d686ef 0xcf419c83af075a 0xe3c34d42d78ee6 0x2f4302801b05ae))) (q (q (w 0x135430980ab0172 0x21438142d7829a 0x10416f83e51492 0xdfe2cc855e85bf) (w 0x187c06a8985079d 0x1be4281833707ca 0x189c1c7823f0dfa 0x94a1f0c2d7029a)) (q (w 0x27f449c83bb0856 0x7f421e823d0a46 0x7144168a2300fe 0x144c1e7442b8156) (w 0x181400d842b0d0e 0x2e403b80bd0dda 0x53416b83e10156 0x291a0a6c0570266)))) (q (q (q (w 0xce419e801b0072 0xf1a16bc0bd0172 0x1d3a1e3c7c901f2 0x25541e180eb04ba) (w 0xecc25584f3085a 0x10ae20c876887c3 0x10f600e801f0795 0x532273c1070c29)) (q (w 0x35430f44eb880a 0x1014349452989d6 0x53429480070a57 0x21403f88f68a73) (w 0x2ac0e28703065e 0x1c202867f0b23 0x15c09985390a52 0x82c4ad4007829a))) (q (q (w 0xe3442d83070006 0x2f416b801b0c0a 0x1a42105c0ab0172 0x14a60a682d78816) (w 0x15c29484e70a55 0x82a273c007029a 0x2ab2105c6d707ba 0x10409483050ac2)) (q (w 0x269c19e8339047a 0x1d2a294c0ab1376 0x15c09983150416 0x7b2105c1d5029a) (w 0x1b9c03e822b09d2 0x14a41c3838f0172 0xd6c05584eb0dc2 0xf542a984a301d2)))))) (q (q (q (q (q (w 0x4cc255826d0856 0x82c083814d07fa 0x82c083861500ae 0x1e00384e700ae) (w 0x15e1d689fb10b9 0x53607180e90855 0x82e30a810701a9 0xf84075849d0fdd)) (q (w 0x2741d984ab0f82 0x139e00386648457 0x13ca275c0070c35 0x201421684310c6a) (w 0x8aa294c6cb0cf6 0x12ac18a85290466 0x1b2c28984cb1516 0xa4003840509ce))) (q (q (w 0x1c347422b8706 0x14e618680ca8a53 0x282402582ed1121 0xc3412c81430eda) (w 0xf342168441061e 0x13cc06e80eb021e 0x19ec119809d116a 0x6e428984cb0f7a)) (q (w 0xa432184ab0a52 0xe0c1368405000e 0x1b3427384eb0456 0x13e42d34029800e) (w 0x2b449b422b93e6 0x8e409085670a46 0xc360b687fa815b 0x2ac11f8adb10a1)))) (q (q (q (w 0x139e18389b0879b 0xf822d3c6cf1059 0x19ec1c18233013a 0x1c36a84cb0b4e) (w 0x1b2c36b852909d6 0x14a427583cd000e 0x11cc16f895a879b 0xbf41e881b3085a)) (q (w 0x21419689f9015a 0x106437f807d00fe 0x288c49a81fd04da 0x1b3c25580ab038a) (w 0x1c09985290706 0x2b41bb867a815b 0xcf2056c405000e 0x2ac42887dd09f6))) (q (q (w 0xf3405684ea85bf 0xa600386cd0052 0x17f2056ca631031 0x35445a80eb0d4a) (w 0x1c01486650c36 0x35401443778a52 0x157c502876e879b 0x216c183800312b6)) (q (w 0x1bfc05e86050036 0x1b5426584f3085a 0xa41ee84ab062a 0x8cc1c181d50266) (w 0xddc1e6861b0156 0xf341e78985000e 0xf3611f84d686ef 0xdde00387f506ed))))) (q (q (q (q (w 0x17f21f0c06f011d 0x1994471861b0d4e 0x185410580eb000e 0x19c2003c3770052) (w 0x8540ed4029847e 0x27f42ad80f90ac6 0x7ec0578a1b0252 0x3e60e2877b07b6)) (q (w 0xd8c1b680db0d69 0x2182105c6e90b5a 0xfda1bbc6d901e6 0x1382275c287082e) (w 0x250434a452986da 0x107c4e745a78d02 0x123c1a045bb8842 0x45e08b8aa28bdb))) (q (q (w 0x11ca2f7c8430f39 0x7f231ac42f081a 0x1fc0428117103a 0x12541da46a5838a) (w 0x1c34644958912 0x2fa37cc68b0d6f 0x3a42534715806a 0xc5433c471781ce)) (q (w 0xc542e747338cee 0xc544d44743800e 0x12841fd474f91f2 0x17b624485ec8ea3) (w 0x1d561c884530a05 0x26ba29cc37b0a71 0x2e23b7c45b051a 0x293200dc0bd0036)))) (q (q (q (w 0x159a13dc12704f6 0x228a3b9c88d112a 0x24f405c80bf006a 0x13cc26585128f3b) (w 0x88443847dd89e2 0x1fbe1b382ac8fcf 0xc7c01a801f0461 0x201605c80bf0646)) (q (w 0x2f401b803907d5 0xdc4ff45198a32 0x7fc00d80bd0396 0x20b6422892b03f6) (w 0x213612b82590681 0xd8c1b680df0b9d 0x2176002868c81bf 0x175421f48618df2))) (q (q (w 0xbcc41248718ada 0x130c2608542904b 0xc5400386ae90f3 0x39407483f69123) (w 0x22a631f84bb050e 0x1cce33c80070e65 0x5b413e85950acd 0x22d64aa87fb140a)) (q (w 0x3bc1f981710279 0x3a407287f881df 0xc2c255871681cb 0x1fe625981ec87e7) (w 0xfca164c2c9142d 0x8fc4f943f38996 0x18d2468c0a1117b 0xa1c07248e38372))))))) (q (q (q (q (q (q (w 0xc9c1b184e481cb 0xae2475c25d0782 0x12e41f948f78746 0x9a422083d887e7) (w 0x241625480e901c6 0x714041808b0161 0x24fe181831e8163 0x23da4a2c57b0449)) (q (w 0x2743fc48f7873a 0x93c4d182130c5e 0x1d0c2e786550c66 0x240738013000a) (w 0x1fe611b80e3001e 0x112407480e30fa9 0x3a4071815f07a6 0x251e01b81288fab))) (q (q (w 0x20f24a4c8b3151d 0x22ca072c0e505d2 0x11c42e6838b0862 0x2e400d83af0762) (w 0x49c31582f9029a 0x28450884cf002e 0x101422688f70686 0xa0407285e30c1a)) (q (w 0x260426a864f05aa 0x17841f98659069a 0x3c00980090e86 0x36c289867481cb) (w 0x39415c8379099a 0x17844c084ab07e6 0x3c00980090e86 0x1d0c3ba85e081cb)))) (q (q (q (w 0x53600780130012 0x22c21f9c64f1251 0x131432788b5114a 0x1043ae86d1098e) (w 0x113427e847b07ce 0x1bba267c4050c46 0x16542cd85a103d6 0x241415c82d504fa)) (q (w 0xf9c02084cf0c8e 0x188c23d847d098a 0x3c3a1864f09fa 0x101430680090026) (w 0x27aa0a6c14d089a 0x4c00b82f9109e 0x133e26a800f0012 0x20943f1804107e5))) (q (q (w 0xe2c1c884cf0c5a 0x1d0c32c844d029a 0x101400780130012 0x15a40f58956829b) (w 0xb7413e85930b36 0x1c3441287e30082 0x18ba1f9c60d0c9e 0x39c03e8089118a)) (q (w 0xdac4f544cf81c6 0x133c18f89570752 0xbf418882b905aa 0x191c48284a90e2e) (w 0x242f084d507e6 0xfce306800f0026 0xdac16a8ad31001 0xc4418f83210572))))) (q (q (q (q (w 0x2414254871705fa 0x12e4306864f0772 0x4c00487430bc2 0xae60a684cb001e) (w 0x188e1f4893107cd 0x191c25484cf0571 0x16842ca86230766 0xebc177884f0c9e)) (q (w 0x12e426583f30c1a 0x1d0c20285e1029a 0xd940048013001e 0x12e420283f3075a) (w 0x1d0c2f0814d0996 0xae600780130012 0x22426784ad0c5d 0x1641dc851c87e7))) (q (q (w 0x2734190801f1002 0x12b438b85d105fa 0xd41b284cb0972 0x21d429880bf0172) (w 0x53442783f3100a 0x243a185e10c1a 0x193c202800f0026 0x210a0a6c2b9089e)) (q (w 0x183411d83bb09ea 0x193c227859f08a2 0xd940a685e90c66 0xae422783f3100a) (w 0x24327860d109e 0x17a20a6c00f0026 0x17141f9851d1076 0x22a420985cd082e)))) (q (q (q (w 0x4c0a6864b0e86 0x18ec306800f0012 0x15b445340e581ca 0x139452c836d06de) (w 0x1eb40c481b3004a 0x193c2e8824f04a6 0x3c00980090816 0x5360728655085e)) (q (w 0x15342e881650a41 0x5cc26e80fb0986 0x14043888f0a3a 0x7b4259863b06da) (w 0x39c317814d0426 0x183403e864f01c6 0x4c004840b0772 0x39432a842f001e))) (q (q (w 0xae65108338829b 0x163c2c4863f153e 0x12041938263069a 0xf141b1836f04ba) (w 0x173c32788090796 0xeee00780130012 0x18fc2c480a90571 0xdbc443834d04c6)) (q (w 0x1fa427288eb08fa 0x173c1dd81d90f5a 0x534044808500fe 0x1954327840b085e) (w 0x3c009800901ca 0x247a054c60d00fa 0x245c156814d86ce 0xb4c06e82fd0de6)))))) (q (q (q (q (q (w 0xf6421684490576 0x12bc136863f0bc6 0x1fc2e789cb0c2a 0x4c0af8089010a) (w 0x3a4071800f0012 0xae603e86550c9e 0x125c3fc85150a11 0x12fc23180dd0cb2)) (q (w 0x137c15782d3097a 0x18fc1ec842d0892 0x3a40af89cb04da 0x104c1fe865502c6) (w 0x12c40f682130faa 0x1eba0b1c0e301ce 0x58c31d836d033e 0x18bc25881ed0426))) (q (q (w 0x183405486470572 0x3a407180e700fa 0x1372054c0e50caa 0xc8c23e825d0bee) (w 0x3a4071836d063e 0x173c04e816281cf 0x39432a84b101ce 0x2a400780130012)) (q (w 0x36c3de863e81cf 0x17141ec844905a6 0x12bc215826d0bc6 0x3a4071815f0c2a) (w 0x2407385e901ca 0x1dfa06dc00f0026 0x16242e283ab1616 0x9941fe841905de)))) (q (q (q (w 0x97401383d51002 0x1e5c18f83230602 0x1e8c10c864f01c6 0xdb43d58435085a) (w 0x39c2f480db0c76 0x4c00480a90c8e 0x18340728655001e 0x38e1b687aa81b7)) (q (w 0x179c31786ff0a39 0x10bc30683b90b8a 0x39432a80a901b6 0x2600780130012) (w 0x10f42e180a31405 0x183405c80bf006a 0x2a406d840b085e 0x2409980e50caa))) (q (q (w 0x16dc1b940098c66 0x260048642801f 0x482009c3a50695 0x5a054c235043e) (w 0x23fc40d40db8d12 0x1f1c1d8884f04ca 0xd342c685cf0036 0x190405484bd0ada)) (q (w 0x135406f85150a16 0xacc50482550b0a 0x8f411b82b70562 0x179442680a10472) (w 0x96412b83a50696 0x2a606d84b90012 0x1f8423984050bc5 0x8d40b581b302f2))))) (q (q (q (q (w 0xdc04085230ad6 0x6c05c80bd022a 0x95c2c2825b03fa 0xd342e740df8012) (w 0x70c0e7844b01be 0x132c25684a70a22 0x2842f280a90bb2 0x8e41d2834b109a)) (q (w 0x96412b825b047a 0x36c11b80090972 0x37e21a84dc8153 0x12f4466836309c1) (w 0x142c2e7807d0916 0x179428a8a710172 0x8741d2834b0142 0x96412b825509aa))) (q (q (w 0xac41598a090972 0x36c11b8009056e 0x213206dc0a90bd2 0x39600484b9069a) (w 0x394073c6f50b9d 0x39a072c0a90bd2 0xfdc2f140e78956 0x95c12d83fd080a)) (q (w 0xcac2e740e98012 0x39c05c807d0112 0x95405080e5067e 0x36c2ec800904b2) (w 0x95c00980a90bd2 0x179425c800904b2 0x140c3e18a088027 0xb7413e40a9870e)))) (q (q (q (w 0x11ec2b583e70b32 0x11343ae870111da 0xd2c25d85e3080a 0x20b405080a70152) (w 0x8fc12881b3034e 0xacc12b82b70b0a 0xcc400482590562 0xadc4dc80130bb6)) (q (w 0x4e00482b10566 0xb1431184810639 0x20404385228153 0xacc009886681b7) (w 0x4e00482b1056e 0xfdc1f8819908c9 0x39e25f87c681cb 0x57e2d085950c45))) (q (q (w 0xff420583b511b1 0x58c25888d882c7 0x10bc2f3419f8816 0xae64a5801684af) (w 0x3cc46c80dd06c6 0x142e78a0904b2 0xac4159801311f2 0x3762088009056e)) (q (w 0x104406e86a7002d 0x262c00b40dd8bca 0x3762f280dd00fa 0x12bc20c87430769) (w 0xe3439b42d384b6 0xebc1b381a9036a 0xbe44a5869708f2 0x17642178a93002e))))))))) (q (q (q (q (q (q (q (q (w 0xf7a00bc40b0e86 0x6d63e7822101ee 0x23e42c280171411 0xac415982b70026) (w 0x95416985cd0012 0xacc15b801311f2 0x3742e280090562 0x7f405589b8802f)) (q (w 0x140748115038a 0x173c12a88d9092a 0x4c00b874f11f2 0x2415982b1056e) (w 0x1425a816281bb 0x173c47c825504b6 0xac415b80130e9e 0x3741dc80090566))) (q (q (w 0x1206ec01703aa 0x4c47c80dd07fa 0x2415882b3056e 0x238200bc0170b9e) (w 0x96415c84b306c6 0x67c00285cf1412 0x96c12a80170bd2 0xadc00988f90e86)) (q (w 0x4e00482b10566 0x3ec2a6853f0a41 0x253a00bc02714c6 0x1fc28d40dd846e) (w 0xf6c511885a81d3 0xecc368892e82c7 0x9561b686f0833f 0x232212cc36f0761)))) (q (q (q (w 0x11fc3f4425b8372 0x98e2c482628567 0xae605980b50bb5 0x1a1a169c1c51331) (w 0x272c07588bb013a 0x1dc4493433f8d76 0xe041bd800a876b 0x1b9c47287528777)) (q (w 0x1b7c18580eb0e36 0xd3401682b904ba 0x1bc2016c6bb067e 0xd8c25583f1938e) (w 0xfc21f9c3270656 0x3ac19283630706 0x1f43ec43f18616 0x1a1c378842f07e6))) (q (q (w 0x3ac1f884b30956 0x1b7c016869f0616 0x1aec1a686bb067e 0x5e40b88252805b) (w 0x21410c8116867f 0x1c7c3b587e700fe 0xbea1f8c1c503fa 0x11cc23b84351442)) (q (w 0x16542ee85ab08b2 0x4e416e87290b32 0x27640c6833b023e 0x216c0b184e7060e) (w 0x13e029804f0156 0xfc435381b90286 0x1c37880ab0d36 0xb436486ed01d6))))) (q (q (q (q (w 0x1b2405580b90d76 0x4e609987e5005a 0x1a1c23d810710dd 0x50e075876b09be) (w 0x18144ac80030121 0x15042ad818b0002 0x8e40fe81210ac6 0x24605581fb047a)) (q (w 0x167c39b81211255 0xf2453082c3043e 0x1b7c37682e109be 0x3ac1698687020e) (w 0x120c23f81390ce2 0x121419d82dd0396 0x1c37880ab0e0a 0x1a6c01686c90d76))) (q (q (w 0x1a1c083869e85f7 0x1c378869b05a6 0x3ac01686c90d76 0x1b7a1e4c1390ce2) (w 0xb4c3438107085e 0x1b2400386f10d36 0x4e433880eb005a 0x87c04843f38d76)) (q (w 0x1bb41f9814312aa 0xb4c34381070dbe 0x1aec00386f10d36 0x19c4075802d0d92) (w 0xbea048c3c90272 0x41c36f8091085e 0x4e433882d30d0e 0x1aec00386f101d6)))) (q (q (q (w 0xb634d802d0d92 0x189a048c59d03f5 0x209c1d8402d805a 0xa04005413986da) (w 0x1ec409d41438b16 0x12ec15284eb0bd2 0x12a41db8815143a 0xff434e8813123a)) (q (w 0x27843f6833c8277 0x13143ef42a58156 0x164c2ca85691216 0x213c452815e85f7) (w 0x6cc0d3881882bf 0xf26128824f12a6 0x284419983e30455 0x1fec0b689548457))) (q (q (w 0x18b433f43338866 0x45a1f9c277050e 0xbbc387442b8396 0x90c12284c888c7) (w 0xbee17d8622892b 0xc92196c0950659 0xa4c19344978702 0x125611f84948527)) (q (w 0x24da253c3b30c71 0xe8c0c944b39136 0x2cc2f44193873a 0x4ee09d8732896b) (w 0x12f622588c70a1d 0xbe4427884b13d5 0x1ccc25e83b90276 0x28dc18f44cf89aa)))))) (q (q (q (q (q (w 0x27ac24083a9063a 0x234c27e884f02be 0x57e425815f08f6 0x39416a84cf0be5) (w 0x12ec14383b70826 0x1a0427b815f0cfe 0x19dc09d83b90662 0x1354399867b069a)) (q (w 0x133e4e685f282bf 0x4ec33d84eb8996 0x1a1c284c4a90ce6 0x13ac343415f82be) (w 0x1ccc33d815f097a 0x57e33984a90276 0x19ec26584a9099d 0x4ec39984bd0d0e))) (q (q (w 0x6641fb44cf8ce6 0x12ec14383b70826 0xd0a230c46108ca 0x8fc28144eb91a2) (w 0x19fc11f81668a83 0xe1c2758277050e 0x133c28486870a82 0x4ec399867302be)) (q (w 0x9de275873282bf 0x2a940b28a7704a1 0xe2c1c8884f047e 0x9dc1a6867b0cee) (w 0xfcc1c387330d02 0x15040af867d0e66 0x196c12f86e284ef 0x22c420b86770786)))) (q (q (q (w 0x13141fa88df0342 0x1cb408a80a108f6 0x1a0437e8901117e 0x114c22a844b0cfa) (w 0x1ccc13b850f050e 0x97e0af813b047e 0x12841fd81150791 0x12ec22586810696)) (q (w 0x1ccc13b850f050e 0x97c1c384d5047e 0x196c0dc825084bf 0x7fc08a83f5082e) (w 0x112c11f825f0142 0x1ccc13b850f050e 0x9de0de85f284bf 0x11cc12984331031))) (q (q (w 0x8e411e85110896 0x12e433e8681046e 0x97c34384cb0e66 0x111c26a813b02be) (w 0x97c3438733074a 0x12d209dc67304ee 0x1c720afc3430e56 0x1c2c10284dd030a)) (q (w 0x295a0c2c4bf03de 0xa3c4b5425f810e 0x9b4187832c84ef 0x99c24b430f895e) (w 0xd1c1a184890326 0x2d4185834d0512 0xd1e04d873c865b 0x12d21e4c3810325))))) (q (q (q (q (w 0x5cc1e543f3816a 0xf2439881928797 0xd141af807a8327 0x17a40af83f30286) (w 0xc2c317832d04de 0x9bc1f9407b8326 0x1ec1948489068a 0x61203dc1930616)) (q (w 0x72c42c415f92ee 0x26cc39281fb03fe 0x57c1c8815f0716 0x1e1405081790876) (w 0xd14342867d0e16 0x122425584af06c6 0x19ec03d832b064e 0x1ee0c9830b0d02))) (q (q (w 0x9bc1b08079056d 0xfca03cc30b0286 0x12241a2832704e6 0xc2c03d82cf0326) (w 0xd1a03dc07b0702 0xd8203dc07b065a 0x942015c3250056 0x20b44a1815f82de)) (q (w 0xd3403d4185847e 0x122c133807880f7 0xd041a38329064e 0x18bc1a6887b065a) (w 0x1ec34384b90616 0xd8c03d8687074a 0x64e0b7882c80f3 0x27fa0e5c13b0d09)))) (q (q (q (w 0x9be1d9889d0a32 0x1c7a074c08501d1 0xade3e48085003a 0x4341e9818103d9) (w 0xc443c541818962 0x24c04c8012859f 0xc041b480748127 0x624160873680eb)) (q (w 0x2254129824f09ca 0x8140314325911a 0xe401b87c480c7 0x9fc1bf818a8657) (w 0x7a40e8801286bf 0xd860f284b1021e 0x7fc00d804102c5 0xdfe05588510dfe))) (q (q (w 0x62e0fd818b03f9 0x1ed212fc25f0645 0x2741a343c9880a 0xfce2548776868f) (w 0x18a1fdc41d10e1 0x1041af4063883a 0x111e2048a9686bf 0x24aa077c40301dd)) (q (w 0x20fc3b94403847a 0x125e20085188917 0x9ba192c83f0649 0x1044337426f8802) (w 0x12d620286e48943 0x46618a81190c49 0x133e31280890d09 0x266a162c2c51265))))))) (q (q (q (q (q (q (w 0xc6c1538425085a 0x602212c21d04ba 0x1f4043808108be 0x9a408c84490156) (w 0x12c4083814707a6 0x1014374862507fa 0xc5435084b5076e 0x133c08c4147800a)) (q (w 0x10742d34119828e 0x60610f81b0828f 0x1daa134c00b0025 0x117e1108a7502ea) (w 0x16c42a183730f09 0xd4427044eb8aca 0xc5435843518982 0x2f405381ea8a13))) (q (q (w 0x9c41eb4519817e 0x81c47445418826 0xedc2098718840f 0x1c35945858976) (w 0x1a222c5c6c1062a 0xb744c8458f847e 0x37e16180de8b3b 0x169e33780070cc1)) (q (w 0x20b22d5c3e50e41 0x16c60ad81530472 0x1437481190941 0x13441cf850a8233) (w 0xcae01a832a8943 0x12ec1ce83b50695 0x12422dbc3b70622 0x6e44fe45cd856e)))) (q (q (q (w 0x1d441a545cf814e 0x173c00c85d9051e 0x2a4408a83870896 0x206441b8953160a) (w 0x1ba40b7823f108a 0x1a1405086e50976 0x1b1c0c280a70b9a 0x8fc42289430dd2)) (q (w 0xa3e03b874d101a 0xa0c00a80111249 0x124c24e84cd0c7a 0x1cd41d8836309de) (w 0xaec427881b0a26 0x642ad85610ad2 0x239c08a89fd0252 0xa3c40c820912a6))) (q (q (w 0x5bc3ac821309ee 0x20340c280a70b9a 0x250c11f88450e9a 0xdbc26e420987ba) (w 0x85c47387370a86 0x1d644068209097e 0x250c3a6816f047e 0x1d340de86008413)) (q (w 0x100445742098412 0x2e431b80be8507 0x6ae0d58920851f 0xe24156881b04b1) (w 0x272a12cca99071a 0xcb619682bb868e 0x177422c819504a1 0x10bc340814d0b3e))))) (q (q (q (q (w 0x72c40182db0372 0x15944034347881a 0x65437183c48b9b 0x1fa4126847b0982) (w 0x6e431a82db14b2 0x1034217876d1006 0x13dc1a3867a8b9f 0x10bc3b681b90c6a)) (q (w 0x19ea1a3c40d0396 0x834401873706ce 0x2b8450c80e70eda 0xd1c34384bf058e) (w 0x72c217840d0d02 0x29b2106c6730372 0xaf42b587370b1a 0x10bc0a6881a858f))) (q (q (w 0x87c163876c868f 0x103414185cf042e 0x1a04228844f085e 0x83430881b911ba) (w 0x18d40e58673081a 0x83633981b90396 0x9cc19342c78cfa 0x1e1403184e084e7)) (q (w 0xfbc2884063897e 0x132c28a43278696 0xeb41b681ca87df 0x143e2878628881b) (w 0x1372192c3250761 0xeae1b783ab0582 0x12040fe891b07d5 0x14821f5c48505fa)))) (q (q (q (w 0x9413244dd847a 0x206c47f89570b1b 0x1904245856d0b12 0x59442783ad0762) (w 0x1a141b688950b9f 0x19ec10686810276 0x83632d86770ce6 0x1aac05c804f0179)) (q (w 0x19e418b86810156 0xb1c32d8611065a 0x19ca027c65b041a 0x1ec33c82c792fe) (w 0x204c106867b009e 0x1842027c13b0d0a 0x1a1428784170e72 0x1ec33c867b0276))) (q (q (w 0xb1c33d407b809e 0x18a106c13b0d0a 0x18e1b6823f048a 0x1a1407384bd0cf9) (w 0x19e403187250276 0x1ec33b836d041a 0x18e33d813b0d0a 0x18440558aed0679)) (q (w 0x149203dc67b071a 0xc141d582ad0036 0xcf419c804108fa 0x1ec34089a70a76) (w 0x1a1433d86110156 0x121a073c3310e66 0xf8c0c6847110f2 0x7344a6840507ca)))))) (q (q (q (q (q (w 0x216c183800313b2 0x2e400d855f0656 0xea42cf837f017a 0x4cc340836d06de) (w 0x1844055807b009e 0xe2419887330d0a 0x19ea001c67b01ce 0x16203dc0030762)) (q (w 0x2f400d85310656 0xc4a5807b1036 0x4cc34080e70712 0x19ec30880ab009e) (w 0x19dc03c83ac8007 0xc33c867b081a 0x19f42b68346809f 0x2254446832d02ca))) (q (q (w 0x1e41d8813b0d0a 0xc33c86810cee 0x122a03cc67b0ce6 0x23fc0b2842f0b6a) (w 0x2014387808714d6 0xdb409c888305b2 0x13c00180630d02 0x19ec33980790c22)) (q (w 0x4542c240038396 0x18e16e83e6809f 0x24e203cc0b7027d 0x942e6407b8146) (w 0x4ee003850881cf 0x4fe1d1839d11b1 0x1ae20e5c1cd0855 0x4a106c6c70232)))) (q (q (q (w 0xd22163c09b012a 0x224496432d8136 0x1c2403c871e8693 0x1e3c12180a3014e) (w 0xc4a03cc11f0ef6 0x254063887b0932 0x248c1dd40c78166 0x4c19689610912)) (q (w 0xd34185872b018e 0x4943d48196818f 0xc4e122818f08ae 0x65a1f2c2b71039) (w 0x115c09283e7901a 0x1cea206c245031e 0x13441cd80cd819a 0x21451f82468737))) (q (q (w 0xeac2cf85a90b02 0xcf423e830504f2 0x494511833909ce 0xc160e280ab03fa) (w 0xfc2215c2191069 0x6342e443f181e6 0x115e0fe81fb040e 0x16ba24cc0311265)) (q (w 0x71419781fd031a 0x1346432879c897b 0x1e5a284c1c914a1 0x9744cd450f8112) (w 0x5d40f0455f885a 0x16d61108a750b5f 0x1af22ecc1430695 0x4ec35f45db9122))))) (q (q (q (q (w 0x17860428a848277 0x250227ac21509e9 0x24240b045e388fe 0x9de05a82768bcb) (w 0x7722f4c21f0ad9 0x8a40f445e38bc6 0x17ce29282588453 0xd2a147c28f04b1)) (q (w 0xa146c28d0746 0x1f4114451d8a3a 0x17de41387368453 0x183618a892d0231) (w 0x9ca067c389019d 0x46a005c00b0776 0xb2c14f411b8472 0x3e2139c29d07ea))) (q (q (w 0x8c29140f9830e 0x77450d8121015e 0x1dec0fe89d903b6 0xf405840af838a) (w 0x2c60e281fb03f2 0x1e1c05081151159 0x8f444441f9932a 0x72c0ff429f847e)) (q (w 0x217c1d741cb83f6 0x10c02282728597 0x5400882688087 0x1a2c18a868c802b) (w 0x9a62298542808b 0x52139c93304bd 0xcba1bec37d070a 0x8740bd4453903a)))) (q (q (q (w 0x5ec35285668c23 0x1392316c1c50fce 0xacc3d681dd0636 0x2d42e842b3885e) (w 0xbfc4ce431b8166 0x96e08f825a8ba3 0x258226ec23909b9 0xac194462f8706)) (q (w 0xae26683790956 0x11c423c8451037d 0xd0c05985c48653 0xde61a6809f0e56) (w 0x11343ef822b05bd 0x914275422b8156 0x1c9455286eb072a 0xb7e25f89f10e3a))) (q (q (w 0x120c24085830f65 0x1433144518112 0x22440244cd8cc2 0x18ce04d89be8b07) (w 0x18de40d82f91451 0xa31dc2f90be1 0x34c06b409d813a 0x35e1d1814481a7)) (q (w 0x744001435d86ba 0x11542eb847683a3 0x1ba400386b48c7b 0x1c8427c822a8c7f) (w 0x1acc05587f113e6 0xc543598405062a 0xff41e680448457 0x612115c22b0662)))))))) (q (q (q (q (q (q (w 0x8ac43080ab0d6a 0x61600383150662 0xf7a115c01d017d 0xcfc129894102da) (w 0x8bc00143cd8436 0x4060808002845f 0xa0f3c1e70005 0x7a4001410b8216)) (q (w 0x7b60f6800283d3 0xa0f2c1e50005 0x25c00140998132 0xf7e2568002812f) (w 0xa256c4b10005 0x73c0014105820a 0x41e0838002839f 0xa086c10d0005))) (q (q (w 0x754100410f821e 0x8ce11980028403 0x1e9a258c7410005 0x1fdc001464183aa) (w 0x191e41b80028c87 0xa325c7c10005 0x21a4001464f916e 0x196640b80028cab)) (q (w 0xa04fc09f0005 0x75417243cf879e 0xaae155800285cb 0xa0fac1f50005) (w 0x272400142d185a2 0x19ce39780028cb7 0x3520a4c1d50291 0x7540a340d583aa)))) (q (q (q (w 0x7560ea84ce828f 0xa049c0930005 0x8a4001436186c2 0xe1bc80028453) (w 0xde6130875b11e1 0x7419084850f65 0x29c55c44cf803e 0x15061db85408ceb)) (q (w 0x1de233bc81d0175 0x153c0f04679912e 0xe0400a454f8116 0x195c541467b86f6) (w 0x233a33ec1c503fa 0x90c33e467f810a 0x19f607880ed0ef6 0x1f4a340caa51271))) (q (q (w 0x11cc53082050bae 0x1c743928a751432 0x1432342c4bf0dd6 0xfbe25b851107de) (w 0x3fa2f4c2170bd1 0x3fe217843714d2 0xcb41dd82810bd9 0xa06185834d12c2)) (q (w 0xe86185834d0741 0x2564b080950561 0x9064d382410679 0x902068c1cf01a1) (w 0x90605584d709f6 0x17e2158c62905bd 0x46216fc23f0d12 0x15ec2ea4119862a))))) (q (q (q (q (w 0x15ee469873689af 0x1dac046c4dd0119 0x26da26ec08b0162 0xdb43cd821d084a) (w 0x6440ca877a884b 0x130c21785c08bab 0x17b627082eb09ca 0x15fe0ae857f048d)) (q (w 0x10440d185d508ed 0x1a60d180688d0f 0x278408885ab0a3d 0x16ae042838f0156) (w 0x113c13c87db066d 0x6c2f94279871a 0x169e08c85a6866f 0x9222f9c63b075d))) (q (q (w 0x149234ec665071a 0xcf400d80bd0072 0x27ec1b382ad0156 0x169c33584e7075a) (w 0x7b201cc69d0cca 0x24e40e0433d821a 0x7143df83cd00fe 0x16234fc4030b62)) (q (w 0x48439b852f0d2e 0x22341b78a2a8a5f 0x100c1bf852f0302 0x6c05e86050b62) (w 0x19742d383170cd6 0x199401c83890d3a 0x17a40d840398156 0xe601c860e8303)))) (q (q (q (w 0x199a297c2390cb9 0x6c4b6806d04de 0x19a405086330b8a 0x20f4140887b008e) (w 0x198c1a6830b0cd6 0xe1c54c40478072 0xf34297856d008e 0x183c4d182530312)) (q (w 0x19c425c865d043a 0xe433186650cd6 0x5c446a857a808f 0x314129836f06ce) (w 0x12fc10e870b1282 0x1994023865d00db 0x175427f40478cd6 0x35e1ce80d6818b))) (q (q (w 0xe433183810cb1 0x35c0a1800284df 0xe4331862b04de 0xdec32c4003808e) (w 0x11c01c86630006 0xc1c1866e8007 0x35c39589be808f 0x218c02387fd12ba)) (q (w 0xc33784ab069a 0xe01c86630616 0x6cc0ed817508e5 0x17cc33240398436) (w 0x35e0b6876a808f 0x9be14384130b6d 0x1dbc3158513072d 0x104c1db83f3028a)))))) (q (q (q (q (q (w 0x9bc2c288c70332 0xbf41148a24828b 0xed4101834b094a 0x19bc1b68641095a) (w 0x664332860f028a 0x104c4638585050e 0xedc02383870c56 0x51600186610976)) (q (w 0x8a60448ad50a1d 0x2a52058c0890161 0x27a4283426f8606 0x93a140c44d0c7a) (w 0xdb4332415f82be 0x1992181c0030cc2 0x814122856b1212 0x19ac22686eb1312))) (q (q (w 0x1e1425f84e102f2 0x51433480470606 0x164c49885068607 0x23b42b184ff02ce) (w 0x175c0c3850682cf 0x164c30580a8830f 0x2a62b1856d07f6 0x11c40df82f90cc9)) (q (w 0x158c054856f0ff6 0xc330844d154a 0x59c014866b0662 0x113427b83310cd6) (w 0x11c455283fa8153 0x113405482a105b2 0xb64557877e8153 0xc742c6831e8707)))) (q (q (q (w 0x242c17d85890902 0x199417dc44d0752 0x19ac21c81710e22 0x198422683830662) (w 0xbcc17d41718006 0xe0c0b884710cca 0xc33083310cd6 0x91427f4171889a)) (q (w 0x1fec160811306b2 0x2a4140818705b2 0x11c1dc844d02e2 0xf2418181450cd2) (w 0xf241d340a9828a 0x19c4441866f0996 0x19740a280030cc2 0x199431d86650152))) (q (q (w 0x21c24c85c48153 0x201432388ff0102 0x198433585830e1e 0x19ba0a2c3310006) (w 0x2a425684a914e2 0xc33086650c1e 0x101426640a98cba 0x78c4d641718006)) (q (w 0xf4421689e705c2 0x5c433483b7096e 0x109412e8025095a 0xdb432e85d10c1a) (w 0x13341fe86650f96 0x2a43318119008e 0x1322023c0030cc2 0x29c10381ff0246))))) (q (q (q (q (w 0x1dec01e832e8153 0x71417584dc8247 0x1220b8c21d0f36 0xaf454e404980ce) (w 0x2012033c31d063e 0x17c20c3c323057a 0x7ec01e825f05ea 0x61c18c80290eca)) (q (w 0xeb41c88067090a 0xee433583b11096 0x198427b804706c6 0x2152014c60f0006) (w 0x79432183d90466 0x12b4138810f0216 0x7ac47e410b808e 0x17140a280310546))) (q (q (w 0xeb41dc86470216 0x1f4331804706c6 0xb640c380030cc2 0x183c10188f3075a) (w 0xa402383630cd6 0xd8c1d880030cc2 0x2240c34029808e 0x19ac1d882d90c1e)) (q (w 0xc330804706c6 0x11c1b183ad0052 0x19ba014c6650cba 0x13644db404790fe) (w 0x42e1b6821d054e 0x1dfc0ca82051161 0x944129847908ee 0x25520a2c501075e)))) (q (q (w 0x166c075862308d2 0x160c03e81eb0c96 0x213c33583b1100a 0xc33083b3092e) (w 0x78e30780290cce 0xbf40af89671031 0x1f342ec81f7046a 0x2e40bf827d0142)) (q (w 0x15a42cf81eb0b26 0x125c0f1836510ea 0x18ac33583b3033e 0x213c19880290cce) (w 0x183c32e80030cc2 0xb5415a82af09aa 0x2ff 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,14295564328),(2,6980034645),(3,16980287575),(4,163),(5,8043753310768690528389),(7,14942295096402295554124),(8,119860593524871),(9,9798992004),(10,14631420108),(11,144297005627761395100104789517003166908453),(13,1677901829),(20,15369306152),(21,5131999341297973902823682334802054),(22,139649050722388),(23,7231902889799566033029),(28,4058752106315032969261),(33,70126220915314025257164935),(34,139102583947328),(35,76168525313743088939343912),(36,7637843850511506276487),(39,127008962699303),(43,37480611554697977782763598),(47,1076486761557073944),(48,30829305680793252013350916),(49,4058752127208774164559),(51,2150183033803548788914180938383385),(52,468430991464456233),(54,4686036002956273786933),(56,1148555359436914863),(58,563001636575420442),(59,572010484829003801),(60,38387305950939092374331417),(61,2150190451166439119284305637072900),(70,262473513872351464558688509956),(71,3099161102320341663748),(72,38085074315868360040349718),(73,10000318516),(74,66498890031623878579757190),(75,117107988783156),(76,10000310324),(78,14295408692),(79,118211795263540),(84,262462633429285465652918951943),(86,2515281265576933626857288125284398),(87,32040260853939468195242022),(88,387356301359226901),(98,572024227046531119),(99,14899929301),(100,5132068671379934140420398895186082),(101,140202498285778),(102,619037123143232548330211131524),(103,53332421566486),(104,9224358429639392583732),(105,999903580948439182),(106,139103723774005),(107,32988906004525),(108,2150150837085292667578302660231172),(109,1824004580007124998),(110,9445881521099732934719),(111,68727664648261),(112,60480052568102),(113,563009333559468052),(114,76775866388575340004491462),(115,32039855012066195602448405),(116,1769943792292634630),(119,463926289976598566),(122,47834259169287),(124,17614340000019892256938101782004170791),(125,10773132750418941878276),(126,10773348923201055662084),(127,309517956960900548364993863684),(128,95119098552372),(130,92919806599220),(131,125905424130100),(133,4612140935321771057205),(134,125905692565556),(135,125905155432500),(136,572010484829044761),(137,37480722248671019093557292),(139,32038674240281149647765508),(140,8322211925),(141,8389140539),(144,1819512527936544812),(145,4161183751),(148,10847144907794660253702),(152,95668787273862),(156,68725986992205),(157,139103523487844),(159,1026943325017047140),(161,981902929958592674),(162,50778721801498651643215937),(163,68727664894005),(164,1139537705156648985),(166,68726725288027),(174,1806001728584532012),(175,4362584109),(176,1819524075560116277),(177,26297235908859489956184068),(178,532527),(179,21103725760616665366321801553984733228),(180,102266259734690),(184,20771337617173113915336937560414158872),(187,4612172457768235868181),(189,4026966036),(190,3911002506742013829141),(191,344406633588087419984438339913242957848616),(192,123617277219031558218162193),(193,1842001386330562566),(194,139096744452121),(195,32039928803547739469324308),(197,10847144909993683369990),(199,3355828239),(201,32038932575773970661580822),(205,16040902799),(207,468430992873889839),(208,257522057164271571864060805156),(210,35738289037329),(213,68723839180841),(214,68723436593188),(215,13745371881479),(216,35738154803217),(218,68726255165485),(224,262474118076930293647676858374),(227,32989308690452),(229,3910988990995329368068),(231,12550823988),(232,12013690932),(233,76473634987712128386293907),(234,1134975281522974741),(235,31435797993673398306627605),(242,846777896022474804),(243,9002857885867223318580),(244,9002857885867223187508),(245,1842018978516606982),(246,9002857882567748780084),(247,69827377741886),(249,140200551743650),(250,1112492474402766900),(252,574474001885821943895133003829),(256,1515573),(259,4094124054),(260,38387305941928595390005273),(261,1135033014608027745),(262,138552828133500),(264,37480611392548597437677605),(276,4612176957519572533273),(277,20342642999301),(278,139100905914530),(279,12684992564),(280,32039670540121858879045636),(281,16980090932),(282,222108462882876),(285,35737685041172),(288,8560329651541592694809),(292,6510329935),(298,9372080965826292457557),(299,563005482315620372),(300,1837537374558232663),(301,56629211242532),(303,262471096758649569837196713990),(305,1787975236655292420),(308,38388006958742391746936878),(311,67076786659347),(313,17614299412917160263228982540718096388),(314,8560320698775009263749),(315,1040450275608510599),(316,468430992605634639),(317,56630687506439),(321,59380540940356),(326,9076838533990616522902),(327,37782843009597783496925204),(329,8117540287063730061449),(330,2028401911310838193864330094723078),(331,47833051111449),(335,274854729019061316246774956076),(338,74357498236005660521848857),(339,563009333223759925),(341,1148513574035144756),(342,1837526928123871308),(344,38388006954237143791886420),(345,4612154448319676383285),(347,3556974597),(348,1144032512986611838),(349,1031442526463115316),(354,4021840605965778468868),(355,14295408774),(356,32947139726638968994431054),(357,307041169856081327097968705612),(359,76473634987712128990503090),(360,139102516609076),(361,68723839246372),(363,15301681216),(367,116556756058177),(370,52782262820885),(371,47832111587335),(373,563000534513369133),(376,53332622827537),(386,20937876497287303204485386083366248473),(388,14647120165776485146642),(390,572016533216534565),(391,125908847075475),(393,572014334193319983),(394,16979255381),(397,118207634505792),(402,37782510945688110338940988),(403,42374213577181429352227435052864430230),(404,6166119945994465150602042826620944),(405,5838544903),(406,1098997070630109317),(407,4161183766),(409,69825901404205),(410,1842028328526348307),(411,309517049934625033610516905990),(414,73752924452052736723288116),(415,7315398701),(417,999917878962077846),(419,15053106172381310492753),(420,4612122915425703338009),(423,69827176153135),(424,68725852823612),(426,441403896880578610),(429,15435898904),(430,8228243270603300470824),(431,3763487110844574400551),(432,8449455563653923258420),(442,68726724984883),(443,1026879545892315177),(444,454910295165534213),(446,16980353230),(447,47834393460761),(457,69825095983126),(461,77077138554231571340345476),(464,140202162692303),(467,626473226744896103311150161960),(469,563017030140936269),(477,121510330744965),(478,4501496501875354517541),(483,3837377684773577891845),(485,3984965149812410785837),(486,68723839246381),(487,140754468642868),(490,1062977070777794724),(493,5838979091),(495,16980549684),(496,3099161103420054618116),(498,218256615088151),(499,4685968424769251753998),(501,74357129228999522687541286),(503,1148548762367148222),(504,37782843027593490308734998),(505,1139538264443338957),(506,1071984270166769830),(508,88255274563517779733061636),(509,37480722248663321169739820),(513,4362461206),(518,69825900986415),(525,119989724911358835788398615),(530,70126146709437536547643445),(531,69825901084731),(532,562985691710398505),(533,68725651234869),(542,486445941138726917),(543,13429788191944442740780),(547,60480052314153),(548,138554371571884),(552,454917993894682649),(553,1787963140483522564),(555,37480611406061045452939286),(556,13503584176538181550126),(559,69827377405997),(560,1144045712361316558),(561,311992930013231858695757504588),(562,139654017433774),(581,1783494178090000430),(584,262462935623810849065494691844),(586,4685950410921437724716),(587,463926293533237255),(591,8523358249),(592,1153061708849963198),(595,68726389776452),(598,16443547700),(600,1153060609606778932),(601,468430992672440327),(602,138553901154409),(606,262474420308416722501153996804),(612,32038895677780574549164076),(614,963886879764971560),(615,3136185197056112009221),(616,32040260898990309553414164),(617,1148555905367113890),(619,2990397),(625,30225949706237499448532996),(627,51682885181459),(629,21104029996758301810114578389641150510),(632,1153060608667254972),(634,382841706414252057),(644,549493036447866899),(646,1153061708313116862),(647,414377898519330841),(651,213856219611140),(652,224855832338440),(653,216055242866692),(654,8412152194057900466201),(655,38387158331941709458644996),(656,1751958533056086060),(657,222652312633348),(658,224851335888900),(659,4612154448320481894468),(660,563017030140862524),(661,15435898944),(662,3252489),(664,3350793),(665,76473782561597640269111320),(666,572024230133956655),(667,77380661402821424854696098),(668,17114554581),(669,6308945939),(670,463924093772226582),(671,57181517660207),(672,1099005318040682629),(673,4612176960270029504558),(674,468418345805676589),(677,59380607868976),(679,46733271146501),(680,3252517),(681,1112516666678870180),(683,3350821),(684,3186983),(686,3252519),(687,1044961014946766885),(688,3350823),(690,1751958535203831884),(691,1783483730447679532),(692,1769972933713313868),(693,1819512527466643500),(694,1842030525603495980),(696,3350833),(698,3219773),(703,38085074315869460088864812),(705,32039928803546090067894297),(706,127008962699430),(708,3252549),(709,139103657705574),(711,8523358225),(712,3763527639942014763033),(714,3252551),(715,38085074315869460290175015),(716,3318087),(718,69827377619015),(719,1824016129241759820),(720,1783483732595425356),(721,218259904036963),(722,20937491084451323974811396770854281238),(724,262474421489161483201370275844),(725,38386973832957083273863189),(726,16912310364),(727,490925348289355796),(729,495453140125351953),(730,572025875709927444),(733,58830784634918),(735,722987208486467894123423760388),(736,262473513614020486333089488900),(737,486445940870750225),(739,75564874335436931207626914),(740,37480611406061045989883941),(741,37480611406062145702838309),(742,32039855012066195602448388),(743,309517050045350570886915694650),(744,563003285574426692),(745,1643868844672458756),(746,7449518127),(748,609133602755144512689226924182),(749,16980295776),(752,262470492037476325644151463942),(753,4612172442925298786324),(754,38387305919409498479927349),(755,486444288650321940),(756,15089999660526313381934),(758,20771337597356400662571190830609244164),(759,144297005627753965042275678904631154589700),(763,2535563670948754556267826742935596),(770,47830433603591),(773,1837528577726980174),(774,53332153114644),(776,68723839246356),(778,127008962683044),(785,98531513050719486512644174),(788,572025879535558743),(790,309517048569435383161589932057),(791,139102718173317),(792,68726255427661),(794,563010433339228201),(795,262472608100405019864473845764),(796,68726255534148),(798,572024229865324591),(799,68176902283348),(802,57179973722149),(803,14429610036),(804,29139809804293),(806,468430992874070095),(807,77380587498732847335899188),(808,37480611406061045989883948),(809,9408974522152426127550),(810,1139542110049198132),(811,69822545518633),(813,9335097462319832473652),(815,626473226745094261694754619457),(822,38085074460002242498494535),(825,1044961022799028276),(826,22541666254855),(827,1787942797303676932),(828,309517956887257701553426268201),(829,14832804046),(830,38387305721221425511309337),(831,238718270792998917),(832,21103725760616361179331863404202835972),(833,2150175607069896729350563697115180),(834,4686036005156035575912),(835,43984022265897),(836,4362584081),(843,68725986926609),(847,20771337530505522441248381282453340164),(848,138553766936681),(849,125358553505876),(850,982956429866872753465600450581),(851,468396903651024913),(852,454896551270432809),(853,47831507476497),(859,139102583955520),(866,57181517570055),(872,468430992672546863),(875,15436906601),(877,292768064666509353),(890,46732801155094),(891,563009333223923780),(892,139102582898752),(893,46733271146521),(895,5838675988),(897,3763527633344072458260),(899,9003074084491283415236),(901,69827377725500),(902,495453140528439366),(903,38085074455495893823635532),(904,60480052396080),(905,7932847631706153353351),(906,13745439014919),(911,3557064724),(913,9003002018649834406093),(914,69827377872958),(915,6510313536),(917,122060287959175),(923,32039854985043497118449708),(925,968383332164452484),(927,563005482785480745),(930,1153060607593439420),(931,1108004270019068039),(932,118761551667347),(933,15301681176),(934,8523358256),(937,468430992873914404),(938,69825498570814),(939,563007134804648013),(940,69825498669118),(943,55529364168745),(944,3837377684226439815245),(945,118761551667348),(947,4362567697),(948,1044961022799683748),(949,4026966052),(950,486445939729899561),(951,9408884439714182652111),(954,16980336855),(957,4161183782),(958,7181320245),(959,57180980633648),(960,3837377660034230853670),(961,454899300049428518),(962,69827377856604),(963,69823350874150),(964,54431530385428),(966,68723839246384),(967,56628405936150),(968,68727664549933),(969,6510329873),(970,218254266122244),(972,22541666271249),(975,15302197353),(976,46732801245209),(977,563000534983155732),(978,4612100396326712680473),(987,9408965512754617868478),(988,2751668231),(989,12027628455864977121286),(990,463918593932075033),(991,3557081110),(995,68727664844892),(998,56631627399206),(999,68727664451629),(1000,35738154770449),(1003,139100905013300),(1006,1139544861982818492),(1011,562979093835259945),(1012,68727664844860),(1013,563007134804508708),(1015,123315045764145496264917068),(1017,69827377815646),(1018,15301681248),(1023,3288670232),(1024,32040223973969267557703684),(1025,563007134804615245),(1026,32039928803546090067664916),(1028,4612172464368527310884),(1029,6510313549),(1030,8523227183),(1031,9076766467046702309459),(1032,382843355748802580),(1036,37480611392548597437677612),(1037,1837526928593731665),(1038,218254736023556),(1039,139102651064468),(1040,1071984270166843558),(1041,69826371133531),(1042,495453140394188877),(1044,5839167529),(1045,3837206520499141812232),(1047,1515561),(1048,4362567721),(1049,7181500464),(1052,15089828503946579197956),(1053,55528894308372),(1054,127008492937429),(1055,8389484636),(1056,9408965508355497582782),(1057,4095641104608263618604),(1058,4160954387),(1059,6778708053),(1060,53332421550148),(1061,69825498669141),(1063,6510256205),(1064,47833453936665),(1065,572010484829167641),(1067,14905541226988338266156),(1069,3099287203109908037636),(1070,117654724190272),(1077,486445940870553617),(1078,130299510718544),(1081,7181500496),(1082,15053020599040051159118),(1083,1148538315932745878),(1084,563017580701925422),(1086,572016533284118608),(1088,572004985794371609),(1089,68725986992208),(1090,69827377799228),(1091,418872699906048006),(1092,311994441502579288907440308268),(1093,7181180969),(1094,68725651284013),(1095,4612154448320481894436),(1096,16979329111),(1097,38085074315869460290191404),(1098,68725651284027),(1099,468412297619251205),(1100,122609975935040),(1103,46731995848709),(1104,56628070391816),(1105,262473817100029646078455365636),(1106,468430992672825423),(1109,1135029716073300092),(1110,70126220933327874010955926),(1112,4021845121114304888878),(1116,8523702366),(1118,69826370871318),(1120,4685972933314735030276),(1121,495453137709432877),(1123,130857387729111),(1125,28412966872728175315566596),(1129,69827176439887),(1131,468396903785209861),(1133,56631627259945),(1135,127008023158934),(1137,563010433339367465),(1142,69826370846779),(1143,47831507476487),(1144,454892702778163205),(1145,436899747228983321),(1146,68725987065941),(1149,9408843900169905340502),(1153,1153060608063275196),(1155,633902378211985201893505482950),(1156,14942434715138039472204),(1157,14610393321811267543116),(1158,12913288357382778961998),(1159,1004420928631717972),(1160,70126220825214540153864254),(1161,122609976574016),(1162,906210193905181372407999758382),(1164,53332018831377),(1169,1108004270019068111),(1177,3689691126247949647876),(1178,56629211316271),(1180,2150190451166439119284305637031940),(1181,1148538315999994054),(1182,454914145603756037),(1183,50583239294995),(1185,8523358268),(1186,15089995133836673368108),(1187,10847144907794660253705),(1188,65965454572088702174555909054271635460),(1189,6510313489),(1190,47833453633555),(1193,4094124070),(1194,59380540940324),(1196,47830433693704),(1197,47834259308569),(1200,120960776315013),(1202,1148545463832297679),(1203,53881573187643),(1204,1071984270166999255),(1207,3099395315889713774598),(1208,70125593703468927250366550),(1209,1062977070777933988),(1210,35738288988177),(1212,562996687028002841),(1213,9076798001593970114695),(1215,572025878663061569),(1216,139102651064525),(1219,118761685901447),(1220,69827377815614),(1221,22541666254865),(1223,69823350931504),(1225,69823350849558),(1226,69823350874134),(1227,495453138984640553),(1228,562985691106394148),(1231,9076870068535266394247),(1232,10133848102),(1233,68723839320117),(1235,51682885287958),(1248,47834259144711),(1253,125908511531156),(1254,76473782561597640269111313),(1257,38085074460002242498510924),(1260,5838782483),(1265,9408884439712303276198),(1268,57179973738535),(1276,1022438075987951764),(1278,30829305680793252013326340),(1280,885524789128048197636),(1281,1475820599486753849348),(1284,119860593524832),(1287,1819512527936520233),(1289,495453140527947798),(1290,69825901010991),(1291,32040076413534074370113612),(1292,572024230133956687),(1293,454899300049502253),(1297,47832916992025),(1298,563003285440184340),(1302,32040297760945562395926534),(1303,56629010014249),(1306,382835107062530056),(1311,68723436593172),(1319,47830433710087),(1327,10773132750418941878293),(1329,468429893160902701),(1330,15089914069593136472110),(1331,309517049676330112222369390638),(1333,68726725238869),(1338,69827377856572),(1340,69827377815617),(1341,382843355748802585),(1343,17614360175956376107124712985208201220),(1344,2150190451166549817764247190577173),(1345,32038674249289997230465028),(1348,68725584339012),(1353,68726724976693),(1355,495453140528185385),(1357,32040076413534074370138190),(1360,139103590605013),(1362,8523726907),(1363,262472608100405039658971807788),(1364,68723839320109),(1376,468400752277233669),(1378,69827176546369),(1380,15052980064443844640832),(1382,30226281806164425760096260),(1391,5922721126019523290836145675747332),(1392,68726725025851),(1401,7181320242),(1404,292763115857453076),(1406,46732801286149),(1410,8523595835)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2749055 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd41b286370289 0x1bd41e380bf09a2 0x199c335808908a2 0x51600186610052) (w 0x51426583df074d 0x197433280290f3e 0x53423141e38c1e 0x213c217888311ea)) (q (w 0x7ec0f1866e83f7 0x199c33584f70cca 0xcc400186610052 0x1e7c2e185f083c7) (w 0x5fc10441fb8052 0xe141be849306ba 0x8cc1ef84f109da 0x144c014879f0c1e))) (q (q (w 0x10b433581e30ce2 0xa43cf814503f6 0xc33080470c1e 0x78c33880290cce) (w 0xde2023c6650cba 0x5e41e541458116 0x78e26d832282ff 0xa4023879f0999)) (q (w 0x8e425e40038006 0x2ac511807f0b16 0xc5426a863f0292 0x11e10a81168053) (w 0x17aa062c2450189 0x5264218473037a 0x7ee2f587ff0b65 0x80e05180a70a2d)))) (q (q (q (w 0x1efc51a80370315 0xfe42a685590406 0x91422f88568317 0x1aec18a86c884e3) (w 0x62e0e2818a8503 0x1442151c0891315 0xa157c7b711f6 0x128c0f4414f829e)) (q (w 0x41c00141e9891a 0xad61c38b04820f 0xa160c5d10231 0x21e448a414b8296) (w 0x177c09a8487097e 0x159c2b689d90b46 0x3cc07881c501b2 0x8f411c8a8281b3))) (q (q (w 0x3e607c877a826b 0x2822170c20511d9 0x50a17ac3a3073a 0xa2418589810056) (w 0x28c0538a028057 0xd3a17dc0b9017e 0x10d443e4303848a 0xc7e01183e08633)) (q (w 0xd7621d80df0505 0x18fa1bcc2ef04f9 0xffc32643838232 0x51e2118146870b) (w 0x2a1a4c3490231 0x107c444400b8136 0x1a620380688137 0x9a214fc41f053d))))) (q (q (q (q (w 0x8742f1426988aa 0x3fe20e80fe872f 0x133a193c4b7064d 0xecc24b43a7810e) (w 0x4060808002876b 0xa1e4c4150005 0x105c00143cb8832 0x16e02d800287a3)) (q (w 0xa082c1050005 0x4b4001412b8256 0x40e0818002825b 0xa084c1090005) (w 0x4cc098400380ba 0x4c600282b080bb 0x4ce1288193049d 0x64e256810707ad))) (q (q (w 0x179a039c073011d 0x29ea047c0f30452 0x22411483c103c6 0x8a625783d883c7) (w 0xec416c83510649 0x5343c2870e8563 0x67c3ca848a864b 0xeb21a8c081076a)) (q (w 0x740ef42b18562 0xfba05dc0850176 0x148a125c24b08ba 0xd121ecc0db127e) (w 0x1cda148c34b0522 0xdbc1c883a90c7a 0xdb41534345897e 0x256c1f187be854f)))) (q (q (q (w 0x8a21d4c4810156 0x1c30b422993f2 0x3542c543e18c4a 0x8c07e43e38662) (w 0xeee1dd896087f3 0xeec49d837b0735 0x272c357437b8742 0xfd21cdc07d0112)) (q (w 0x9d21ffc28b025a 0x9d61e483b70212 0x274a203c8910da5 0x3e414a42bf857e) (w 0x48c12683db126a 0x3e611e81c50db6 0x68c31a81910f01 0x9c012871e8323))) (q (q (w 0x6d4549857e804b 0xb7419c424d885e 0x40c1e942958676 0x1a2a081c4a90886) (w 0x5bc2a2433b90ba 0x42c1b6817087b7 0x21c1328a888217 0x5c616e870c810f)) (q (w 0xac610e836d0561 0x24d416ec23b00f5 0x105627a86f5056e 0xac431286e503aa) (w 0xd4c1aa41d5838a 0x38c2af832286ab 0x105e1b680890a1e 0x228a20cc1bd0b65)))))) (q (q (q (q (q (w 0xecc25988a510ea 0x52221cc1c50b7e 0x940a2884907f6 0x29942b385510872) (w 0x42c0bd823b042a 0x71449a83310c42 0x10642f5410b909e 0x2c411b88410896)) (q (w 0x132c08583a50662 0x42e310861f03aa 0x8ec0a4c1650acd 0x75420e85c283ab) (w 0x13d405c82fb103a 0x42e0858089056e 0x1b8409041d586b6 0x16fc0ce840104a2))) (q (q (w 0x12c2a68523029e 0x80c07580a70146 0x1e8437a823b017e 0xff40ea8089056e) (w 0x42e10081c50216 0x21d4171817101f9 0x14944a587930a9a 0xd405182fb0406)) (q (w 0x22405f80b9056e 0x5c637d87a102e6 0x184c29586950d26 0xf9405c410b8216) (w 0x105211dc56703ab 0x1b34347861b05ca 0x42e0e2810b0d9e 0xdc40ba83c109c5)))) (q (q (q (w 0xe5c2a781e11022 0xe5e044821d0f4a 0x5ec11c81b314fd 0x5940e2824f04a6) (w 0x1fc0ea41b3856e 0x86c10a89390ace 0x7140b282b70366 0x1a2c35a86170367)) (q (w 0x1862085c10b0d66 0x1af436086c302e2 0x10943724171800a 0x1b5c20286cd0b16) (w 0x186a0b8c17107fa 0xe5e2ed86d3072e 0xcea0b8c10b02e1 0x42c0b88693080a))) (q (q (w 0x86c0d88a0282e3 0xadc05e802900fe 0x1acc05586c50dfe 0xadc34f40298d5a) (w 0x1ae405586110d8a 0x1acc35a86170052 0x42c0b8868b0d5a 0xa60b886b3080a)) (q (w 0x24c085c28912f5 0x5c60f381e5094a 0x36c11a89670ad5 0x98421982fb0462) (w 0x5941d9875312aa 0x7417d41b1876a 0x3342ec41e7817e 0xd8c19082fd0696))))) (q (q (q (q (w 0xbec4028019003e 0x11043ee4019817e 0x201405083630032 0x4a00cc0090172) (w 0x19cc1f985d9016a 0x2292066c4a3094a 0xbec00c801f0f12 0x660f6807d017e)) (q (w 0x241e58107019a 0x1dd4323823307be 0xe942f585ff109e 0xf7c26589cd0972) (w 0x4c05a8290819b 0x12940e881930ce6 0x620c9c3cb0946 0x660c9810707be))) (q (q (w 0x155411a8a6314bd 0xed40d881e701b6 0xecc2f5884f114a 0xf7c26589cd019a) (w 0x89c12740cd8052 0x15d40f580b903ee 0x188c09385930b36 0x107c210862107d2)) (q (w 0x14154815b02aa 0x5e41b281128363 0x170c4a58767089e 0x2b20e8c6070832) (w 0x2b63b386890472 0x213c0e883b30c0e 0xa40d880cd02ca 0xbdc0bc83fa819b)))) (q (q (q (w 0x2104225871108e6 0x6f40b282370472 0x132c2fe87670d12 0x2b20d8c3a50da6) (w 0x6c42fe83b30a7e 0x2b601480cd0d9e 0x132c1ef89cd0c01 0xa405686cd0dca)) (q (w 0x13542d685ce815b 0x18e2066c36d112a 0x122a00bc3b3002e 0x87c07d855102ca) (w 0x10bc2728527004e 0x6c61b680cd111e 0x24c0cd80b501a5 0x84c11b81ed0a1a))) (q (q (w 0x17f41d287670d12 0x41c25683a50326 0x135428a81b10972 0x5c3b385fc81a7) (w 0x1b2c2178ae112aa 0x6c436786cd01a6 0x2b3200bc029015a 0x28c028834b05fa)) (q (w 0x21b43ee40ad816a 0xd8c1b2870f05c6 0x252c17c8793016b 0x1442788990032) (w 0x1a5434787d707be 0x6626584b909ee 0x10b43c9843d00b1 0x1f7438785310a32))))))) (q (q (q (q (q (q (w 0x141b183651592 0x1a3c42787d707be 0xed445287270d2a 0x1a441d9868f09ee) (w 0x1a4c34c86130032 0x641b687268033 0x5e01480170d1e 0xf7c00cc9cd0bf5)) (q (w 0xc92069c0050996 0x23d406682ef085e 0x34c106836d1106 0x1b0c19d8029109e) (w 0x5e00b80050d7a 0x29ac2a585f708f1 0x1cec01880ac819b 0x26404980b9017e))) (q (q (w 0x8cc0f6860100fa 0x191c25681070012 0x2b61d284b90326 0x12d41b6894b0c01) (w 0x1b3436b840b015a 0x5c014835b080a 0x34e202858a815b 0x1b34360836d11e5)) (q (w 0x34c106835b080a 0x197a00bc0ad002e 0x1d9a056c4ad0996 0x17e42e1894b09b6) (w 0x101401480ad0d72 0x5c34586af0d66 0x132c1ef865e815b 0x1014345802901a7)))) (q (q (q (w 0x17e2014c0170d66 0xa435c842f0b86 0x101434580ad0d62 0x5e00b86af0d66) (w 0x10bc44781d901c5 0xa6312861d0566 0x1c7c51f82210b81 0xdbc40540ad82f6)) (q (w 0xebc05a83b08327 0x70c4d040b5909e 0x12a400a82cf10ee 0x186c212862507e6) (w 0x4c08485408337 0x540b4831103a6 0xf441f984a90206 0x1614095812d076e))) (q (q (w 0x1c7c115818a8213 0x4540cd81b18112 0xee41db858512ca 0xa1c1e884b707ba) (w 0x13cc28280c88337 0xfd424684a31206 0x8b426584b707ee 0x129406484f283a3)) (q (w 0x8dc0508327091e 0x74408a877b0f7e 0xe94265837d002a 0x14ca064c775045a) (w 0x92c064876f091a 0x1d2c01484cb074a 0x66c14383d10c36 0x66e02580be8053))))) (q (q (q (q (w 0x8f40ea88330acd 0x53c08a819d0ef6 0x5cc075819b0296 0xf4427a86fb0e3e) (w 0x102c0c5419b8112 0x2240cd80bf074e 0xa61ee82010052 0x105c4b281090d31)) (q (w 0x184c1e884b7076e 0x22b4001831a8337 0x52e14383d10296 0x15dc23981e30449) (w 0x224c40e85d50312 0x4543bd87bf12a6 0xb5c34888f10296 0x5cc07588990336))) (q (q (w 0x8040e286fb0e3e 0x184c044869509ee 0x5c00480290d1e 0x129411685c68053) (w 0x32c1cf824b03e6 0x40c1f9837d002a 0x10944b2820d0996 0x5c1e88009076e)) (q (w 0xb12065c029072e 0xa9c07a80830116 0x46417f860d0582 0x18620a5c40b0d7e) (w 0x59411d419b800a 0x71404484f51436 0x14361819b0d7e 0xa41cb80cb0296)))) (q (q (q (w 0x20c42789328197 0x3d418e80250c1a 0x102c34c836d05fe 0x1a3c19d80450d1a) (w 0x38a014c0290196 0x259408440cb8112 0x52e1e884b7076e 0xf5c216825d0ded)) (q (w 0xedc08384ad07a6 0x16c00180128337 0x8d44a3895280b7 0x167c39b85610a32) (w 0xa6c12e88491036 0x92c155816b00b6 0xbb417783a50c8e 0x17ac0b2884f016a))) (q (q (w 0xcc41ee84f70466 0x132c4e6828707a2 0xa4004801707be 0xf7c26589cd0c06) (w 0x111415541d18052 0x92c3ee82d5002a 0xd941c3870f0eea 0x1e4c427821306c6)) (q (w 0x1b642ff87671296 0xcc427b81d10816 0x5c0a5802907be 0xbe405a41d18012) (w 0xb5c3eb80b58bea 0xcc427b81d10d2a 0x5c0a5802907be 0x8e440c41d18012)))))) (q (q (q (q (q (w 0x5ac3b3868902ca 0x92c01482ab0bfa 0x1a3c3678009074a 0x4a0e8c01703a2) (w 0x12b42a081d3825a 0x6f430341d58b0a 0xebc1b2870f0efe 0x78e42786e90762)) (q (w 0x1a840f182f90c0d 0x191c29b810103aa 0x1a6436988ab0496 0x2427b81d10a2a) (w 0xcc40148017096e 0x66e1e4819a83a3 0x159429081a70a95 0x139453180fb0a9a))) (q (q (w 0x10bc1df802714d6 0x1d2c3ab888f0a4e 0xdb42d688950c3a 0xd1c04341e389aa) (w 0x15b40c387370b12 0x4e444682ef0916 0x22540f1888302ca 0x66c26a836d0b5a)) (q (w 0xdb40148017010f 0x88c2a885768273 0x38c2618a6314be 0x10bc3e383bf09ca) (w 0x1a4416b888f0a4e 0x5c1b681390336 0x75209cc1d10052 0x12dc48341e38c8e)))) (q (q (q (w 0x11cc0de85fc83cf 0x1fd421781e70896 0x14dc08081e30d96 0xf4414383a50496) (w 0x135428a81390d1e 0x5c25b800903a2 0x117415741398052 0x40c1f981f30556)) (q (w 0xf4426584b7076e 0x1afc20580188207 0x1a3426583df0206 0x5c0048119041a) (w 0x21a081c1390052 0x66c16b408786da 0x40c1b680870676 0x21e09c8029002e))) (q (q (w 0xdc44ad866d0549 0x1fd41db819b06d2 0x1b4c00282ff07fa 0x1b3c35e85db0c36) (w 0x5c25b84f7010e 0x52014c1390052 0x240a5408792ca 0x40e01486b9002e)) (q (w 0x3244b2848d0cbd 0xf44143890f0496 0x1abc00b800909ee 0x1a8c35c84cb0d16) (w 0x17e2064c0290206 0x1a2c064821d0ece 0xcfc14f40c98052 0x10641d7877f0472))))) (q (q (q (q (w 0x6f417c86890b86 0x26c30584748207 0x8e410d8a65071a 0x59412983af0762) (w 0x17e40de82f90d12 0x1ad400b83dd09ee 0x1a2c35780c90d5a 0x10bc1fc409b8052)) (q (w 0x15b457081ad147e 0x9641e681a70aae 0x702064c21d04a6 0x2bc549847d01ea) (w 0x87421781b50fd2 0x2360e28999011a 0xf7c0a586a30cbd 0x26c00b80090996))) (q (q (w 0x11c2057c0290d5e 0x20940a68ae1154e 0x1ac4351844b085e 0xf4414381d503ce) (w 0x191c155816b0202 0x1ae40b2890f0496 0x2427b80af0a2a 0x1abc04d86b5002e)) (q (w 0x2be014868b0052 0x34e014809b01a5 0x1c427480d102d1 0x540f9839f0942) (w 0xfcc4b283d30cb6 0x34c35183b7020e 0x132c25b800907a2 0x1abc00b809b07be)))) (q (q (q (w 0x5e014868b0052 0x94c1c6838914cd 0xbe434b8165075e 0x1abc35a85f9037a) (w 0x5c35c80af0d5a 0x5e014868b0052 0x227c40e8af90291 0xa604484f50dea)) (q (w 0x17d2038c21d1061 0x24fa04dc6130546 0x68c09e40af8106 0x1c7a068c5971126) (w 0x20c02340d3826e 0x1d7c0a287831436 0x224a023c1c51076 0x130c29440f587b6))) (q (q (w 0x12a429941018432 0x222c01480470c3a 0x26c26580170822 0xa434c4047802e) (w 0x5c02386250dd2 0xd42c18a008053 0x50417782f305f2 0xac42bf81a30d0e)) (q (w 0x2bc08b877b0f7e 0xdb408087e7107e 0x71420884f70052 0x17f2014c01715fa) (w 0xa430d82e51316 0x104c1f94029802e 0x135c1134035876e 0x112c2398179087e)))))))) (q (q (q (q (q (q (q (w 0x94411b82051082 0x11e0dc8831109e 0x26e0b880eb04b5 0xee4420851d00bd) (w 0xcc41288047046e 0xa400b84110372 0x20bc04d40478996 0xf7c00b84b90466)) (q (w 0xe9402386cd0052 0x10fc2e98848808f 0x11cc17781790226 0x22ac286405f8e22) (w 0x213c11b805f0896 0x94c128889f0772 0x189437285150a3a 0x13dc0dc80470da6))) (q (q (w 0x5c20883310052 0x104427b80b4808f 0x1a5400b833107be 0x11c02fc0290fae) (w 0x25ea04dc0470d1e 0x1a6205ac0130e76 0x13ca023c0470136 0x116c239842d06fa)) (q (w 0x8dc04dc3ef0896 0x11c41882510426 0xf7c00b84110372 0xe9402f84cb0052) (w 0x84c265809a80bf 0x6e412882371062 0x11c00b83a50822 0x17c347802907be)))) (q (q (q (w 0x194c0b584d280bf 0x814455824b1032 0x9441298165046e 0x11c00484f70372) (w 0x5c02f86e90052 0x332023c05f0d32 0x130c421405f81fe 0x20043e380e101de)) (q (w 0x2dc500409b907e 0x2a5c450806f007e 0x29ac234846f1426 0x289418e88d70136) (w 0xdb4208811f07d6 0x9ca01fc2f905e6 0x227c3dc80810772 0xfc30f851d100a))) (q (q (w 0xec416c82f3107e 0xdb425c8331075a 0xe9400b8029008e 0xc8c2378678807f) (w 0x1be208836d01c6 0x18741db84ad0e0d 0x29ac12e842d085e 0xb64179870f1512)) (q (w 0x13dc31083ad0762 0x11c01f836d0662 0x10b4383409b8052 0x1c3c5448a6b04ba) (w 0xbbc179883f075a 0x14741d883b7095a 0xcc401484f70136 0xfc023836d002e))))) (q (q (q (q (w 0x2894180806e807f 0x85c02f406f85de 0x10444188165043e 0x2405a405f8372) (w 0x33426d83d88137 0x94410f82170242 0x1ee40dc81651062 0x1a3c05ac411113e)) (q (w 0x186c00b86cf008e 0x8bc19e403f807e 0x24c1b04047895a 0x228400e805e8127) (w 0x84200ec25b0372 0x74129816512a6 0x1b0c01481b904b6 0x5c08f8829007e))) (q (q (w 0x20a401f86c10d1a 0xfc30c401d802e 0x278a02fc0171052 0xaac209828b025e) (w 0x814049881902d6 0x20bc0b280b50426 0x17c28e825304a2 0x1b0c01480090372)) (q (w 0x5c414803f0d7a 0x5c414868d003a 0x1a9405c401d807e 0x159c1dc881d0a3a) (w 0x265c0bc82f307f6 0x1444029844b08e6 0x8dc11c823d1056 0x185c1298251121e)))) (q (q (q (w 0x1ad427b86b90996 0x1abc25c83310822 0xa600b801d0372 0x142c049849d0215) (w 0x1e3410982370a3a 0x185c417825304a2 0xa426a8515121e 0x12e419884f70372)) (q (w 0x1a2c00e86af002e 0x1e3c06c4029803a 0xc7c07c8239071a 0x10a401188cb00e6) (w 0x104430882d3043a 0xfe0e287e705ce 0x5c30b86ab0bf1 0x5e014801d0d5a))) (q (q (w 0x6540c688e315bd 0x87c2ab85e91582 0x9441298259051e 0x20e200ec4110372) (w 0xbbc179881b145a 0x139415f83388053 0x11f4260876d0a96 0x6e410f8791086e)) (q (w 0x1ce0fb841a80bf 0x14e0298ac112b1 0x14ec4a6877f04fd 0x6e408f811d022e) (w 0x17c09085990472 0xcac29140b58156 0x48405a89d90282 0x6e402980ab00be)))))) (q (q (q (q (q (w 0x17c02981cb0822 0x17e05584110372 0x2d62918581048d 0x2e2066c1c50fcd) (w 0x36629180db0146 0x18b206dc6770acd 0x38e11e8239043a 0x33c2cf838d05e1)) (q (w 0x8f4090856700e6 0x1f444ba8697042e 0x2e2039c1ab036e 0x8540e2893505ba) (w 0xec2077c2b702f6 0x1d240a140f98596 0xd341dd837b0e76 0xd341a080090742))) (q (q (w 0x42e40e87be81ff 0x5c18584b901fd 0x38e071842881ff 0x3fa08ec82f05a1) (w 0x25414940ff874a 0xa7414c8043059a 0x99c1a6828711be 0x17240bd40438012)) (q (w 0x107c56240958e3e 0x1754281412f8846 0xb843284139848a 0x77c0768224827b) (w 0x48c248414383ba 0x52632b823f0db6 0x52e0ee85cb03bd 0x1a620b5c39d0029)))) (q (q (q (w 0x11da0b8c68f06da 0x95435d41958352 0x63c4f483e6834f 0x8842b3418f848a) (w 0x6d640e81a98432 0xaaa0b4c00902d1 0x242ec41b78012 0xae004802a837b)) (q (w 0xc62004c0090211 0x4261c589091036 0x1732008c9870021 0x7142d241cb804e) (w 0x142449c41d18156 0x126142804883ab 0x269c29d8b05022d 0x78e22d882083bf))) (q (q (w 0x44405d80cf0b51 0xe3c27381c50156 0x1aec1a486d48223 0x5de0bb880883cf) (w 0x1c0a0f9c9790231 0x4a44a942118b56 0x146c112855b02ae 0x115c10180a30ae6)) (q (w 0x704085421782e6 0x17540c7410b8ace 0x48c0e0418f838a 0x4bc3a6880d0383) (w 0x151a111c23f0f0e 0xe2c19780c3103a 0x131c5828243041e 0x77403f876b0046))))) (q (q (q (q (w 0x5d418640c3838a 0x8c03f893902eb 0x8e0e2876b03ba 0x1fca107c16f1185) (w 0x10cc1e241098212 0x6fc2b8859a844f 0x8ae061862c837f 0x1b92005c00b0025)) (q (w 0x3fc35b422d8b16 0x159c2bf8452845f 0x8de0e2842b05d6 0x9164ca80a30291) (w 0x1bc206dca3f01b5 0xdd40ee424b800e 0x1b9c07f86c084ab 0x1bc407f86c684c3))) (q (q (w 0x107c31486ce84cf 0x2a4c164842a84e7 0x1a6c07f868c84ff 0xa2607f86d4850b) (w 0x864061428b8d7a 0xa460e28a80851f 0x93a0e3c215038d 0xc4c11f81230922)) (q (w 0xa4e03f8085038a 0x1ee0e2893500f5 0xa6636180ff0dd9 0x2ac38f845702f5) (w 0x16bc12a429d838a 0x16ec03c42218442 0x5cc38f4079823e 0x35c4c7411f82f6)))) (q (q (q (w 0xfe40bd40d78436 0xbcc089429f8ed6 0x63c262839108e6 0x11540628139101a) (w 0x52c09182168227 0x71438f817b11e2 0x1dec09189fc8273 0x1efc01b80bc8247)) (q (w 0x52e2b3810b103a 0x21403f81230486 0x1c5405c41398272 0xa8e1de81da831f) (w 0x6520ebc48303ad 0x8940ee419585f2 0x1d642cf847f0af2 0xa960ab8755069e))) (q (q (w 0xa9e4788483078d 0x14b405f818f00b1 0x251440d418f9216 0x13f423f84c503ba) (w 0x62423b82a7031e 0x6544128157054a 0xec0cb418f88aa 0xcc0cb403b807a)) (q (w 0x11bc01d80bd006e 0xab41e1818301f2 0xd3c3ac80e708f6 0x22422a88250eaa) (w 0xa8c27c80568067 0x15e418481d7044a 0x2242cf85a101ce 0x11dc177882300fe))))))) (q (q (q (q (q (q (w 0x63c019818908e6 0xce22a8157104a 0xee364881f0d75 0xf605f82b71405) (w 0x231c225813d02f5 0x39e142868d0d26 0xa1407381390d21 0x3e640f868a81cf)) (q (w 0x1a34073807d0112 0xcc08940e78d32 0xce142868f01ce 0x71c11f81c10f0d) (w 0x1fc11f812281cf 0x8ea073c0e7010a 0x12ac00c4113838e 0x5c07f84cb0033))) (q (q (w 0x44c03e80890076 0xec07f86bc8247 0x48c089807d0112 0x1b7c07f86be8227) (w 0x9d418780128247 0x39c08982668273 0x52019c03302ca 0x39e1d1839d0ec6)) (q (w 0x44e41e898105e9 0x55e11e81a51405 0x1efc51a80bb00c1 0xd2c35a80a104de) (w 0xbf427e8387107a 0x71414384bb090e 0x108437086c30532 0xcc2118159083e)))) (q (q (q (w 0x167c2f282488067 0x2a84359884b109e 0x1a4c36681610dae 0x4fa030c0330dca) (w 0x4fe3df81150b0a 0x237c41e89810142 0x6c434541618816 0x1ae20b0c1610816)) (q (w 0x118417481b1107a 0x102c0b086a1118e 0x10c00a416181fe 0x10e41e83a3073a) (w 0x58603081610065 0x30e11182150185 0xad4328416182c2 0x11f417e83030696))) (q (q (w 0x9405d83210142 0x1abc04486fb0316 0xa1c25d81c50226 0x2442089c6d30816) (w 0x1e1c0fc8115070e 0xa1c0898189847e 0xcc1fe806102c2 0xd2c05086f480c3)) (q (w 0x2bcc41e82fd0d6a 0x12ec0e28287070e 0x18603086e11172 0xd417e83a30379) (w 0x9409183210012 0x2840538217028a 0x1bec3d080910eea 0x71402186bb0112))))) (q (q (q (q (w 0x99c14c803307fa 0x18413084bb01fe 0x42c0ab80be8013 0x22427a80a70146) (w 0x10c35d86f5056e 0x2407f829904c2 0x26030803307fa 0x2435e80c30d1a)) (q (w 0xedc01a8086804b 0xff429c840b0246 0x1b1c01286c9002e 0x2601980090d82) (w 0x1a62012c8810d31 0x27f2019c00907c6 0x16440194035949e 0x207c35940098012))) (q (q (w 0x47c019c07d0112 0xf4402140618dca 0xec0c4868b010f 0xcc408f807d0112) (w 0x18414383d101fe 0x10c35c40bf8012 0x2fc1e8811f0112 0x25c2021c00900c2)) (q (w 0x86c50d876b01d6 0x47c04486ad0d1a 0x8b406a83d10012 0x89a030c1c50086) (w 0x4e436e80f70d42 0xc44e0867b0902 0x1efc08a89fd03c6 0x1c0c055808500fe)))) (q (q (q (w 0x8341e88151038a 0x1b1c11680250de2 0x26004804300c2 0x1c7c07882450d25) (w 0xcc437082610066 0x71433f8244804b 0x2c1432886a88067 0x2841c3813f1172)) (q (w 0x71446f883d1302 0xbf404d40438cae 0x19f402e877d001a 0x39408a819905d2) (w 0x161446385410826 0x12ec07f83b70952 0x2b32006c0eb050e 0x2840518b05101e))) (q (q (w 0x1b6435884570ca2 0x1c7c33a81dd001a 0x195c14384bb1076 0x3602181c50cfe) (w 0x10c00680890d15 0xdda006c009004a 0x62401983fd0826 0x24012800d050e)) (q (w 0x12ac19682b8801b 0x10e18588df069a 0x1aec044898b0c11 0x24012800d0086) (w 0xcc07c400d81fe 0x55408f807d0112 0xea012c00d0012 0x1c7c021c07d0112)))))) (q (q (q (q (q (w 0x2400680ed004a 0x2a006c0ff0662 0x9dc49180b3073a 0xc2c46f883d069a) (w 0x13c36e400b8976 0x2243d0883b0cfa 0x99c374800b0d72 0x3400486e50662)) (q (w 0x3607586148017 0x9641d871f0d7e 0x1540dd82f900d5 0x24019868c809f) (w 0x2c11680d50d86 0x1b0c0be80248067 0x354364868d002e 0x2c11680090066))) (q (q (w 0x1efc0698958804b 0x185436e40338156 0x1563b5875f01d6 0x45a02ec0250d31) (w 0x1efc11c807f0436 0x2ac51180b900aa 0x83402e86490dd2 0x2411680250d8e)) (q (w 0x83c09e40098016 0xc4c2268aa50046 0x1dd4008400b838a 0x3fc005803b058e) (w 0x10144c0834d062e 0x188c17c81be8023 0x107c21088731066 0x44154815502b2)))) (q (q (q (w 0xf2008c009080a 0x9bc259808905f2 0x108c21086b510e6 0x240e284050016) (w 0x4634682850022 0x1c00b81850501 0x48a008c0110662 0x236c03c86c91542)) (q (w 0x2411780070812 0x8140a140238022 0x80c04486fb0ae6 0x1e3c03c867f0d76) (w 0x5c20481c5145e 0x4600480110046 0x35c127821500f5 0x8e097823f132a))) (q (q (w 0x8c14c804301dd 0x2407f8331056e 0xe0c36140238022 0x4400480230366) (w 0x2cc31780128023 0xbd4015872b0686 0x4f2011c981069a 0x1bec08f840d089a)) (q (w 0x8c3578089038a 0xcc414285db0d9e 0x11ec03140238bb6 0x4bc56281670a06) (w 0xc4c2268025847e 0x8c19881c501ae 0xae1cd86ca8047 0x176c00480110045))))) (q (q (q (q (w 0x8e00484050022 0x1b5201dc2890bb5 0x8c01d403d802e 0x12d400540118022) (w 0x4400486e907ba 0x2c37481b28017 0x252a005c0110012 0x10c41418329110e)) (q (w 0x91c07a8153053e 0x9e440d82ad00fe 0x33c1d48a230da2 0x3a42be856f0306) (w 0x2ac05d85230aaa 0xa7403f86c5038a 0xf7425a82670dd2 0x6cc00880090016))) (q (q (w 0x1b4c00480110dd2 0x99c00487bd0022 0x1b0a004c0110016 0x1efa005c6e1010e) (w 0x42c06d881d006e 0x460bd81a9147e 0x16d40058023856e 0xde00484bf018a)) (q (w 0x8c20e80cb0d69 0x16d425f80c5006e 0xd143c240238012 0x1c940f7875904d2) (w 0xee1d1816a806f 0x10e1a680e7018d 0xa3c22f800b0295 0x8c04284bf018a)))) (q (q (q (w 0x8c044868b0012 0x51c036400b8422 0xa14005c0090016 0xadc09a80bc8047) (w 0x5b40a7804b1346 0x80412980eb033a 0x8c004821d05a6 0x2c14c826107a2)) (q (w 0x1efc0c680348017 0x288c055808500fe 0x1aea005c00b0e06 0x51c0644023802e) (w 0x15ac2028108806b 0x117c0e2840d0ada 0x12e1428147051e 0x2202ac3cb12e5))) (q (q (w 0x6ca025c00b0096 0x24025805d828e 0xeac088404b8016 0x18625f8273071e) (w 0x108c0ad85090169 0xdbc2f086fe80c7 0x18c1828237071a 0x2ec06783a91446)) (q (w 0x1efc0928127038a 0x1fba030c0610156 0x184025406386de 0x2c02e80090016) (w 0x314008400b8012 0xadc0048221097e 0x21c3574011850a 0x2c025c6cd0d7a))))))))) (q (q (q (q (q (q (q (w 0x9f2008c0110112 0x16640fb83ed0b3a 0x2b413880010176 0x10bc4c481c5081a) (w 0xa14202844d0d0a 0x71450a86808003 0x21425f844d0f9e 0x44004800100fe)) (q (w 0xd8c09c4001850a 0xc42a187f50f0a 0xe4c08583950262 0x314121851f0482) (w 0x1abc1e88a230156 0x1c0c04280890d9a 0x2c00084bf0f9e 0x3c2aa40118012))) (q (q (w 0x1dac26f80fd086a 0xd4c23e87cf03a2 0x27f412682371382 0x288c05587bf031a) (w 0x2140448011038a 0x2c000870300fe 0x2ec0ea400f8012 0xea450a845f0486)) (q (w 0x12fc0e28a230156 0x8840e8817a8023 0xdcc150827e8063 0x60c2be85b9048e) (w 0xd54018808901d2 0x1efc0938125046e 0x288c05583a90176 0x40078011038a)))) (q (q (q (w 0x634a800b0012 0x27f43e7847d1381 0x8f40e28147011a 0xd542278a9a801f) (w 0xea414880390c8a 0x17b403f800f080a 0x8e411e87bf0176 0x288c05581f30c22)) (q (w 0x51c10e81c505a6 0x3e00480010016 0xac02584010525 0x22436786bd0516) (w 0x2e00780010016 0x2c00486110001 0x2e35281a88003 0x3e06d81370cf9))) (q (q (w 0xd8c075842d0451 0x4621581ad1526 0x19fc1f881b50ebd 0xa3c0054031838a) (w 0x3c38f400b8456 0x71433f845f0cae 0x2c01586bc801f 0x117c32b8031001e)) (q (w 0x1b3c10586c28017 0x1354208800b06ee 0x3e044808e8017 0x2e004800b0001) (w 0x2ac09884fb03bd 0x9cc01980851446 0x2c25f87cf0822 0x98a005c0010012))))) (q (q (q (q (w 0x6a40bb80850586 0x64421782570fd6 0xae208873f01e6 0x72430a85ef04c1) (w 0x3c421a83670906 0x9543d181dd01d6 0xa640f08221147e 0x2dc0a040318822)) (q (w 0x18b408b81a30f7e 0x1f4042807f0022 0x104406682990062 0xde4223401184da) (w 0x9842cd85d50d0e 0x207430a85250ace 0x24433f80eb0146 0xa640e2871f0cea))) (q (q (w 0x34408b877a8063 0xc4042807f03b2 0xac09180110432 0x3340388299062e) (w 0x1a413040118822 0x1bc2c384130a42 0x3c412e826507aa 0x10b421a812301d6)) (q (w 0x3c287842b0646 0x1aec0d380890196 0xa2c0668011002e 0x400484d50532) (w 0x5c0f3400f8016 0x2407180008023 0x1dac00686928063 0xac01886910f7a)))) (q (q (q (w 0x3c0058011062e 0x742006c0090002 0x2c018800d019a 0x51c0048001001e) (w 0x122439140018012 0xe743a3867b002a 0x10c06382c70746 0x1d2004c34d0616)) (q (w 0x150c2a489090182 0x2bc0ae84350ad6 0x117c3c280c511a6 0x188425f836d0202) (w 0x624309400b8002 0x189c1e88287001b 0x3e000861901fe 0x12f2008c0d70049))) (q (q (w 0x188419980e103ee 0xa7a012c44d0002 0x2a9409e85210a9a 0x83c0ba81da8057) (w 0x20c05880250056 0x2a9400880950116 0x187c1ad844d0626 0x18840e2800b001e)) (q (w 0x2430b80ff0c4e 0x3e000861b0c32 0xd4008c0010c35 0x960008613001e) (w 0x94015c11907c1 0x185a007c001001e 0x189c00880090016 0x1892005c00101fe)))))) (q (q (q (q (q (w 0x430c800b103e 0x20c0a486128017 0x189c31081451076 0x4007861901fe) (w 0x20ec03e800b0c2e 0x32005c001001e 0xa1c005861d0826 0x430c80ff0c4e)) (q (w 0x187c22681fa8017 0x186407f86270016 0x3c20880110002 0xac01f86128017) (w 0x1884008800f1052 0x272a000c0010016 0x4363800b813a 0x8242138818801b))) (q (q (w 0x3e000823f1286 0x4600680770c49 0x15c2a9849b01b9 0x9b41e5876902c6) (w 0x14f405c801b019e 0x1bc4374831704f6 0x3405585150022 0x4600081070c4a)) (q (w 0x41c00886150459 0x46000800d0662 0x206412d802907b5 0x1ee406780eb047a) (w 0x79412882070036 0x20bc10980b900fa 0x4441884110372 0x3431286e90156)))) (q (q (q (w 0x2302006c6d30002 0x214442281ff0082 0x14c055823f117a 0x1d1a008c4110372) (w 0xaec1a683cb0aa6 0x4083830b04da 0x2e000800a804b 0x17ea006c00d0d31)) (q (w 0x1be400384050b86 0x1544b8842d0d7a 0x41c18b83b90796 0x40068007004a) (w 0xa6000811c804b 0xa32006c00d004a 0x25fc30940258976 0xce00586188063))) (q (q (w 0x184c019897f0c35 0x170c2f54033801a 0x154216861506b6 0x186c3098001020e) (w 0xe603985ea806b 0x3fc30c861b0c42 0x104400680330c4e 0x8d2019c613006a)) (q (w 0xa5412c859f0bd2 0x216c0e6830715e6 0x64c05e801b0c0a 0x2ac06780b902ca) (w 0xe0422440358002 0x135404e804713f2 0x1da400084a3001a 0x41c13683cb00aa))))) (q (q (q (q (w 0x104c4cf403f8002 0x96c0db826108ba 0x7d4075802d021a 0x27404981e503d2) (w 0xc5c3a682530426 0xfc41780010372 0x253414a87ba805b 0x16543ca830713b2)) (q (w 0x222c2b340418156 0x6c47781ab0082 0x3405584030236 0x46008805e801b) (w 0xfc019800d0059 0x2e005868d001b 0xcc0058297007d 0x8442d400b801a))) (q (q (w 0x1a9c4c588ef014a 0x360008799009e 0x8611f86890bd5 0x184c00580170c4e) (w 0x5c03b86ba805b 0x23cc42981a68067 0xce00b8033062a 0x26400a83a30135)) (q (w 0x1d1432784930882 0x1dd411984b10fba 0xfe00084ad0c8e 0xb7c35d40418a26) (w 0x4a2021c00b002e 0x254c485855d089a 0xdac40c8b05154a 0x11e000816f06da)))) (q (q (q (w 0xe440c381eb1035 0x29c02383ad0762 0x212c099824f101a 0x11e11f812f0e9a) (w 0x2c1b1803f034d 0x252c304403f8a26 0x41c02386c9007e 0x40058043002e)) (q (w 0xb6c12d8458807f 0x48410783db02e6 0x59420881b904a2 0x3642ee8a0f093e) (w 0xfc3dc889f1116 0x2c01680330086 0xcc005868a8067 0x1e5444b819a807f))) (q (q (w 0x1a4c233846b04be 0x262439280a90b42 0x234c24a88450eb2 0x1e1425f8437086a) (w 0x1a6c0b886990e16 0x400580170d2a 0xe4411880668087 0x212c1d683b1109e)) (q (w 0x10a025c89f0f72 0x10e016803f0066 0x10600580410089 0x41c005801706c6) (w 0x26a027c7270002 0x43c32384931226 0x10427787450882 0x12b402285130fba))))))) (q (q (q (q (q (q (w 0xd8c00087d70016 0x12a020c00b002e 0x10c02780410772 0x1a540168033007e) (w 0x2c00b869b0066 0x974544402d8066 0xfe00081ec8067 0x3ea020c001012d)) (q (w 0x41ef40438002 0x12e00081ce808b 0x191a027c0010465 0x440c40538002) (w 0x15e000885a80ab 0x147202ec0010ca9 0x404f405f8002 0x19e00083ce80c3))) (q (q (w 0x1252034c0010991 0x404c406b8002 0x1be000810480db 0x17f2000c0010039) (w 0x1a3c016801d8b1e 0x12c01f4071805a 0x12e02e812b02d2 0xf202ec0170c4d)) (q (w 0x2e038802d0016 0x1841a6872b0025 0x207c4c080410076 0x1a34004868a805b) (w 0x1af400486ae8077 0x2aa45708036807b 0x29e41044037885e 0x17c0af8165001e)))) (q (q (q (w 0x1ad411f8617001f 0x1892004c00b0012 0x102c361803700ce 0x3c005823f0d7e) (w 0x2435686c3047e 0xf400584f70a26 0xdac3b040098076 0x2c02f8046801f)) (q (w 0xee1c882f0806f 0x2401080370039 0x2522010c613003b 0x168428c804d00a2) (w 0xd942fa803b10ea 0x1a54347836d06d6 0xee1d6868e806f 0x242c40e81af0f29))) (q (q (w 0x134404085f51232 0xdc01d8691127a 0x8400586950d1e 0x1892004c009003a) (w 0x1a6200ec009000e 0x1dc0044021800e 0x24010801d006f 0x1a2c01b802a803b)) (q (w 0x760048119003a 0xae005813b0db9 0x29d42408a6300d5 0x10bc20581ef0672) (w 0x25fc05586910d2a 0x74004838f0062 0x101c004401d8016 0x264c0344031803a))))) (q (q (q (q (w 0x37c31c817f0906 0x2ac1c9820709d6 0x286436783170c36 0x242178535110a) (w 0x12fc00e86cb0816 0x1aba018c00b0062 0x743658031108e 0x10a004c00b0012)) (q (w 0x187200ec5210a9a 0xd436540318016 0x3fc18b802b0062 0x2c36f8123002e) (w 0x3fc313402b8012 0x1c018c0090c32 0xde004805d0c4a 0x1b2426584010031))) (q (q (w 0x99c004802d0bb6 0xaf42e640198012 0x22c400e82830c8a 0x4cc00d82390342) (w 0xecc067819f114a 0x2ac2008383062e 0xac00c80070da6 0x20428d4019806e)) (q (w 0x15a41b284d1127a 0x243c98608805b 0x7c423682508077 0xd5c48684870762) (w 0x1f3401d839906b2 0x164c2de862304fa 0x3c1da88a5005a 0xac20083b30516)))) (q (q (q (w 0x46401b80090dda 0x2400c80170046 0x25bc00f85cc801f 0x10bc31c8193029a) (w 0x22941da8299062e 0x6600484010766 0xdb4268893d06a1 0x64011401f8802)) (q (w 0xc414c800f003e 0x2414580090056 0x7e11e81a48033 0xd9c03181810e6d) (w 0xeb44468682805b 0x67c4528697005a 0xb620083b30236 0x173400e82f30c89))) (q (q (w 0x2b843108031804e 0x18e44aa853f029a 0x141d9842f070a 0xac007861b0802) (w 0x18c24540378032 0xb402c85310a5a 0x15c0e6830715e6 0x2e40cf80bd0036)) (q (w 0x2ac00283b3114a 0x285a016c40104f6 0x191427284c11006 0x2b8400e821f0f22) (w 0x14fc01386cf085e 0x10bc31c8955070a 0xb420080050766 0x64015800f006e)))))) (q (q (q (q (q (w 0x1240328464801f 0x16c096871307fe 0xae41e880530026 0x3c37380090d92) (w 0x9400a40138012 0xbc0fe826b0142 0x25a41fb804b022a 0xfc0e184a3094a)) (q (w 0xa1c027877500da 0x11425d800307a2 0x3c373801300de 0x237a009c0090d92) (w 0x3c37380610572 0x22b200ac0090d92 0x23d41c3805303a6 0x241e882870516))) (q (q (w 0x1b2400786e70572 0x6600480150046 0xb6414d80330e1d 0xa2c47a888305da) (w 0x1bb400183d1050e 0x24364800f0dce 0x8a001c6310032 0x1bc200ac009002a)) (q (w 0x5436f80130006 0x189a001c00b0012 0x211c36f40138012 0x1b5200ac00b0012) (w 0x1c3788015006a 0x5401180130012 0x17aa001c0090006 0x3c3a5861b0206)))) (q (q (q (w 0x8e402a40158016 0x1a243b3842f02f2 0x17ec00f840b0b86 0x24091829901fe) (w 0x24001828b0016 0x276414a835e8033 0xcac02b8307129a 0x2e405e801b06fe)) (q (w 0x3c00b83170156 0xe00a80030032 0x2552007c0090d36 0x10bc25383850396) (w 0xd742618030802b 0xe1400a828312aa 0x10bc0a683b30a7e 0x96419a8336802b))) (q (q (w 0x2ac00a85f5035e 0x1a5401082d70c26 0x8c001868d0d22 0x24005800f01fe) (w 0x54001868e802b 0xc18b80168007 0xd41254003801e 0xc004801300be)) (q (w 0x3e00486d50016 0x189200ac0ff0c31 0x104444580070072 0x3c00a80030c36) (w 0x43558606801f 0x2c445805f0052 0x4420340018006 0xc44580010516))))) (q (q (q (w 0x104400140018012 0x2400780228023 0x2c02f828a801f 0x3a00ac0090006) (w 0x600480230002 0x186c008886b0be9 0x18640038625085e 0x1a44011801301fe)) (q (w 0x2400580030002 0x1a3c00685f4800f 0x1c00a80110002 0x1e18b80018006) (w 0x103c00280150025 0xc00480010dbe 0x380170016 0x0))) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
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
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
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
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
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
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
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
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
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
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h14 h15 h27 h28 h33 h44 h56 h58 h59 h60 h64 h78 h79 h80 h91 h100 h120 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u76 := (R u80 (R u79 (R u78 Z804 78) 79) 80)
  have u72 := (R u80 (R u79 (R u78 Z805 78) 79) 80)
  have u96 := (R u80 (R u79 (R u78 Z806 78) 79) 80)
  have u112 := (R u80 (R u79 (R u78 Z807 78) 79) 80)
  have u21 := Z1042
  have u85 := Z1043
  have u36 := (R u100 Z1818 100)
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2749055 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R (R (R Z1443 u76 76) u91 91) u96 96) u124 124),(R u60 Z2649 60),(R Z3911 u72 72)⟩,⟨Z463,(R u100 Z1796 100),(R u57 Z2926 57),Z4044⟩,⟨Z920,(R u57 Z2070 57),(R (R (R Z3234 u59 59) u64 64) u191 191),Z920⟩,⟨(R u85 Z1111 85),(R u78 Z2373 78),Z3611,(R u85 Z1111 85)⟩⟩,⟨⟨(R u1 Z41 1),Z1518,(R u37 (R u21 Z2719 21) 37),(R Z3934 u76 76)⟩,⟨Z512,(R u37 Z1873 37),(R u121 Z2942 121),(R Z4086 u112 112)⟩,⟨Z946,(R (R (R Z2141 u44 44) u58 58) u170 170),Z3323,Z946⟩,⟨Z1188,Z2425,Z3665,Z1188⟩⟩,⟨⟨(R u1 Z104 1),Z1562,Z2796,(R Z3999 u112 112)⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),(R u37 Z1908 37),(R u57 Z3111 57),Z4126⟩,⟨(R (R Z1014 u28 28) u148 148),Z2217,Z3418,(R (R Z1014 u28 28) u148 148)⟩,⟨(R (R (R Z1232 u72 72) u96 96) u120 120),Z2560,Z3754,(R (R (R Z1232 u72 72) u96 96) u120 120)⟩⟩,⟨⟨(R u78 Z290 78),Z1732,(R Z2853 u120 120),Z4023⟩,⟨(R u21 (R u1 Z849 1) 21),(R u37 Z1971 37),(R (R (R Z3181 u58 58) u64 64) u190 190),Z4148⟩,⟨(R u85 Z1064 85),Z2325,Z3506,(R u85 Z1064 85)⟩,⟨(R (R (R Z1314 u28 28) u58 58) u154 154),Z2607,Z3854,(R (R (R Z1314 u28 28) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u21 Z1456 21),(R u60 Z2656 60),(R Z3917 u72 72)⟩,⟨Z475,(R u100 Z1800 100),(R u121 Z2930 121),(R Z4066 u96 96)⟩,⟨Z925,(R Z2086 u33 33),Z3259,Z925⟩,⟨(R u21 Z1131 21),Z2383,Z3635,(R u21 Z1131 21)⟩⟩,⟨⟨(R u65 Z69 65),(R u78 Z1532 78),(R u101 (R u85 Z2745 85) 101),Z3981⟩,⟨Z521,(R u37 Z1880 37),(R u121 Z2977 121),Z4100⟩,⟨Z959,Z2166,Z3351,Z959⟩,⟨(R u56 Z1192 56),Z2437,Z3689,(R u56 Z1192 56)⟩⟩,⟨⟨Z139,(R u79 Z1595 79),(R Z2803 u120 120),Z4003⟩,⟨(R u79 (R u78 Z647 78) 79),(R u37 Z1913 37),Z3129,Z4132⟩,⟨Z1038,Z2221,Z3446,Z1038⟩,⟨(R u57 Z1245 57),(R (R Z2566 u58 58) u178 178),Z3765,(R u57 Z1245 57)⟩⟩,⟨⟨(R (R Z377 u16 16) u136 136),(R u100 Z1750 100),(R u56 Z2862 56),Z4027⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 Z1998 101),Z3199,Z4158⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2335,Z3522,(R u85 (R Z1075 u69 69) 85)⟩,⟨Z1337,(R (R Z2616 u59 59) u179 179),Z3871,Z1337⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1496,(R u60 (R u56 Z2665 56) 60),(R Z3923 u76 76)⟩,⟨(R Z484 u14 14),(R u100 Z1846 100),(R u121 Z2934 121),(R Z4071 u96 96)⟩,⟨Z930,(R u121 Z2102 121),Z3263,Z930⟩,⟨(R u21 Z1142 21),Z2390,Z3642,(R u21 Z1142 21)⟩⟩,⟨⟨Z88,Z1544,(R u56 Z2765 56),(R Z3987 u96 96)⟩,⟨(R Z534 u15 15),(R u101 Z1890 101),(R u121 Z2981 121),Z4116⟩,⟨(R Z983 u91 91),Z2170,Z3359,(R Z983 u91 91)⟩,⟨Z1196,(R (R (R (R Z2461 u16 16) u44 44) u64 64) u176 176),Z3742,Z1196⟩⟩,⟨⟨Z152,(R (R (R (R Z1631 u16 16) u28 28) u64 64) u160 160),(R u56 Z2813 56),Z4008⟩,⟨(R u79 Z660 79),(R u101 Z1937 101),(R u121 Z3143 121),(R Z4136 u112 112)⟩,⟨(R u21 Z1044 21),(R u37 Z2278 37),Z3491,(R u21 Z1044 21)⟩,⟨(R u121 Z1271 121),Z2588,Z3774,(R u121 Z1271 121)⟩⟩,⟨⟨(R u1 Z414 1),(R u100 Z1754 100),(R (R (R u56 Z2880 56) u64 64) u184 184),Z4033⟩,⟨Z897,Z2020,Z3208,Z4167⟩,⟨(R u21 Z1080 21),Z2346,Z3551,(R u21 Z1080 21)⟩,⟨(R u27 Z1352 27),Z2641,(R Z3900 u72 72),(R u27 Z1352 27)⟩⟩⟩,⟨⟨⟨Z35,Z1507,(R u100 Z2689 100),(R Z3930 u76 76)⟩,⟨(R u78 Z502 78),(R u100 Z1865 100),(R u121 Z2938 121),(R Z4077 u96 96)⟩,⟨Z942,Z2126,Z3318,Z942⟩,⟨(R u85 Z1168 85),(R Z2408 u15 15),Z3649,(R u85 Z1168 85)⟩⟩,⟨⟨(R u1 Z92 1),(R u27 Z1554 27),(R u56 Z2769 56),Z3995⟩,⟨(R (R (R (R Z588 u16 16) u28 28) u44 44) u140 140),(R u101 (R Z1904 u69 69) 101),(R u121 Z3037 121),Z4122⟩,⟨Z995,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3385,Z995⟩,⟨(R u56 Z1200 56),Z2541,Z3749,(R u56 Z1200 56)⟩⟩,⟨⟨(R Z164 u36 36),(R u101 (R u65 Z1703 65) 101),Z2832,Z4016⟩,⟨Z830,(R u37 Z1960 37),Z3168,Z4142⟩,⟨(R u21 Z1052 21),(R u37 Z2290 37),Z3498,(R u21 Z1052 21)⟩,⟨Z1305,Z2592,Z3822,Z1305⟩⟩,⟨⟨(R u65 Z443 65),Z1782,(R (R (R u56 Z2885 56) u64 64) u184 184),Z4040⟩,⟨Z903,(R u56 Z2031 56),Z3227,Z903⟩,⟨(R u21 Z1085 21),Z2361,Z3603,(R u21 Z1085 21)⟩,⟨(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),Z2645,(R Z3907 u72 72),(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R (R (R Z1445 u76 76) u91 91) u96 96) u124 124),Z2651,(R Z3912 u72 72)⟩,⟨Z469,(R u100 Z1797 100),(R u57 Z2927 57),Z4045⟩,⟨Z922,(R u57 Z2074 57),(R (R (R Z3236 u59 59) u64 64) u191 191),Z922⟩,⟨(R u85 Z1112 85),(R u78 Z2374 78),Z3612,(R u85 Z1112 85)⟩⟩,⟨⟨(R u1 Z43 1),(R Z1521 u14 14),(R u37 (R u21 Z2720 21) 37),(R Z3935 u76 76)⟩,⟨(R u27 Z515 27),(R u37 Z1875 37),(R u121 Z2943 121),Z4088⟩,⟨(R u27 Z953 27),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3325,(R u27 Z953 27)⟩,⟨(R u56 Z1189 56),(R u79 Z2426 79),Z3666,(R u56 Z1189 56)⟩⟩,⟨⟨(R u65 Z116 65),(R u27 Z1566 27),Z2797,(R Z4000 u112 112)⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R u37 Z1910 37),(R u57 Z3112 57),Z4127⟩,⟨(R (R Z1015 u28 28) u148 148),Z2218,Z3420,(R (R Z1015 u28 28) u148 148)⟩,⟨Z1235,(R (R Z2562 u58 58) u178 178),Z3755,Z1235⟩⟩,⟨⟨(R (R Z326 u5 5) u15 15),(R (R Z1734 u33 33) u36 36),(R Z2855 u120 120),Z4024⟩,⟨(R u85 (R u65 Z862 65) 85),(R u37 Z1972 37),(R (R Z3183 u58 58) u190 190),Z4149⟩,⟨(R u85 Z1065 85),Z2329,Z3517,(R u85 Z1065 85)⟩,⟨Z1322,Z2610,Z3866,Z1322⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u21 Z1461 21),(R u60 (R u56 Z2658 56) 60),(R Z3920 u76 76)⟩,⟨Z479,(R u100 Z1801 100),(R u121 Z2931 121),(R Z4068 u96 96)⟩,⟨Z926,(R u121 Z2093 121),Z3260,Z926⟩,⟨(R u21 Z1133 21),Z2385,Z3637,(R u21 Z1133 21)⟩⟩,⟨⟨(R u65 Z70 65),Z1533,(R u101 (R u85 Z2746 85) 101),Z3982⟩,⟨(R u27 Z522 27),(R u37 Z1885 37),(R u121 Z2978 121),Z4102⟩,⟨Z969,Z2167,Z3352,Z969⟩,⟨Z1193,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3691,Z1193⟩⟩,⟨⟨Z141,(R u79 Z1599 79),Z2806,Z4004⟩,⟨(R u79 (R u78 Z648 78) 79),(R u101 Z1932 101),(R u121 Z3132 121),(R Z4133 u112 112)⟩,⟨Z1039,Z2222,Z3449,Z1039⟩,⟨(R u57 (R u27 Z1248 27) 57),(R (R Z2567 u58 58) u178 178),Z3767,(R u57 (R u27 Z1248 27) 57)⟩⟩,⟨⟨(R (R Z379 u16 16) u136 136),(R u100 Z1751 100),(R u56 Z2863 56),Z4028⟩,⟨Z883,(R u101 Z2000 101),Z3205,Z4159⟩,⟨Z1076,Z2340,Z3524,Z1076⟩,⟨Z1338,(R (R Z2618 u59 59) u179 179),(R (R Z3895 u72 72) u76 76),Z1338⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1500,(R u100 Z2676 100),(R (R Z3925 u76 76) u96 96)⟩,⟨(R u78 Z491 78),(R u100 Z1857 100),(R u121 Z2935 121),(R Z4072 u96 96)⟩,⟨Z934,(R u121 Z2106 121),(R (R (R (R Z3315 u96 96) u112 112) u120 120) u124 124),Z934⟩,⟨(R u21 Z1143 21),Z2394,Z3644,(R u21 Z1143 21)⟩⟩,⟨⟨(R u1 Z89 1),(R u78 Z1545 78),(R u56 Z2766 56),(R Z3988 u96 96)⟩,⟨(R u79 Z551 79),(R u101 Z1894 101),(R u121 Z2982 121),Z4117⟩,⟨Z989,Z2181,Z3372,Z989⟩,⟨(R u56 Z1197 56),(R u57 Z2490 57),Z3745,(R u56 Z1197 56)⟩⟩,⟨⟨Z155,(R (R (R (R Z1632 u16 16) u28 28) u64 64) u160 160),(R u56 Z2814 56),Z4013⟩,⟨(R u80 (R u78 Z698 78) 80),(R u101 Z1939 101),(R u121 Z3144 121),(R Z4139 u112 112)⟩,⟨(R u21 Z1046 21),(R u37 Z2281 37),Z3493,(R u21 Z1046 21)⟩,⟨(R u121 Z1280 121),Z2589,Z3816,(R u121 Z1280 121)⟩⟩,⟨⟨(R u1 Z415 1),Z1756,(R (R (R u56 Z2881 56) u64 64) u184 184),(R Z4035 u96 96)⟩,⟨Z898,(R u56 Z2025 56),Z3209,Z898⟩,⟨(R u21 Z1081 21),(R Z2351 u14 14),Z3598,(R u21 Z1081 21)⟩,⟨(R u27 Z1353 27),Z2642,(R Z3901 u72 72),(R u27 Z1353 27)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1511,Z2700,(R (R Z3931 u76 76) u112 112)⟩,⟨(R u78 Z503 78),(R u100 Z1867 100),(R u121 Z2939 121),(R Z4078 u96 96)⟩,⟨Z943,Z2135,Z3319,Z943⟩,⟨(R u85 Z1171 85),Z2420,Z3651,(R u85 Z1171 85)⟩⟩,⟨⟨(R u1 Z99 1),Z1557,Z2770,Z3996⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),Z1905,(R u121 Z3039 121),Z4123⟩,⟨Z1001,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3412,Z1001⟩,⟨(R u56 Z1201 56),Z2547,Z3750,(R u56 Z1201 56)⟩⟩,⟨⟨(R u100 Z177 100),(R u101 (R u65 Z1704 65) 101),Z2849,Z4017⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 Z1961 37),Z3178,Z4143⟩,⟨(R u21 Z1057 21),(R Z2299 u173 173),Z3500,(R u21 Z1057 21)⟩,⟨(R (R (R Z1310 u28 28) u58 58) u154 154),Z2593,Z3823,(R (R (R Z1310 u28 28) u58 58) u154 154)⟩⟩,⟨⟨Z455,Z1785,(R u57 Z2923 57),(R Z4041 u112 112)⟩,⟨Z904,(R Z2033 u36 36),Z3231,Z904⟩,⟨(R u85 Z1103 85),(R u78 Z2362 78),Z3604,(R u85 Z1103 85)⟩,⟨(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),Z2646,(R Z3908 u72 72),(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),(R u21 Z1449 21),(R u60 (R u56 Z2652 56) 60),(R Z3913 u72 72)⟩,⟨Z473,(R u100 Z1798 100),(R u57 Z2928 57),Z4048⟩,⟨Z923,(R u57 Z2076 57),Z3246,Z923⟩,⟨Z1129,(R u78 Z2375 78),Z3613,Z1129⟩⟩,⟨⟨(R u1 Z44 1),(R Z1524 u14 14),(R u101 (R u85 Z2736 85) 101),(R Z3938 u76 76)⟩,⟨Z516,(R u37 Z1876 37),(R u121 Z2944 121),Z4090⟩,⟨(R u27 Z954 27),Z2164,Z3327,(R u27 Z954 27)⟩,⟨Z1190,(R u79 Z2427 79),Z3668,Z1190⟩⟩,⟨⟨(R u65 Z128 65),(R u27 Z1571 27),Z2799,Z4001⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R u37 Z1911 37),(R u57 Z3117 57),Z4128⟩,⟨Z1029,Z2219,Z3427,Z1029⟩,⟨(R u57 (R u27 Z1239 27) 57),(R (R Z2563 u58 58) u178 178),Z3756,(R u57 (R u27 Z1239 27) 57)⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z1735 u33 33) u36 36),(R Z2856 u120 120),(R Z4025 u112 112)⟩,⟨(R u85 (R u65 Z868 65) 85),(R u37 Z1973 37),(R (R (R Z3184 u58 58) u64 64) u190 190),Z4152⟩,⟨(R u85 Z1068 85),Z2330,Z3519,(R u85 Z1068 85)⟩,⟨Z1335,Z2613,Z3867,Z1335⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u21 Z1462 21),(R u56 Z2660 56),(R Z3921 u76 76)⟩,⟨(R Z480 u14 14),Z1808,(R u121 Z2932 121),(R Z4069 u96 96)⟩,⟨Z927,(R u121 Z2096 121),Z3261,Z927⟩,⟨(R u21 Z1140 21),Z2387,Z3639,(R u21 Z1140 21)⟩⟩,⟨⟨(R u65 Z71 65),(R u78 Z1536 78),Z2753,Z3983⟩,⟨(R u27 Z528 27),(R u37 (R (R Z1888 u5 5) u33 33) 37),(R u121 Z2979 121),Z4114⟩,⟨Z972,Z2168,Z3353,Z972⟩,⟨Z1194,(R (R (R (R Z2458 u16 16) u44 44) u64 64) u176 176),Z3696,Z1194⟩⟩,⟨⟨Z146,(R (R (R Z1628 u28 28) u64 64) u160 160),(R u56 Z2811 56),Z4006⟩,⟨(R u78 Z651 78),(R u101 Z1933 101),(R u121 Z3137 121),(R Z4134 u112 112)⟩,⟨Z1040,(R u100 Z2251 100),Z3488,Z1040⟩,⟨(R u57 (R u27 Z1251 27) 57),Z2580,Z3769,(R u57 (R u27 Z1251 27) 57)⟩⟩,⟨⟨Z406,(R u100 Z1752 100),(R u56 Z2869 56),Z4029⟩,⟨Z894,Z2011,Z3206,Z4160⟩,⟨(R u21 Z1077 21),Z2341,Z3525,(R u21 Z1077 21)⟩,⟨Z1339,(R (R Z2619 u59 59) u179 179),(R Z3898 u72 72),Z1339⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1501,Z2677,(R Z3927 u76 76)⟩,⟨(R u78 Z492 78),(R u100 Z1858 100),(R u121 Z2936 121),(R Z4073 u96 96)⟩,⟨Z936,(R u121 Z2109 121),(R (R (R (R Z3316 u96 96) u112 112) u120 120) u124 124),Z936⟩,⟨(R u21 Z1144 21),Z2399,Z3645,(R u21 Z1144 21)⟩⟩,⟨⟨(R u1 Z90 1),(R u78 Z1546 78),(R u56 Z2767 56),Z3990⟩,⟨(R u79 Z556 79),(R u101 Z1895 101),(R Z2998 u124 124),Z4118⟩,⟨Z990,Z2188,Z3375,Z990⟩,⟨(R u56 Z1198 56),(R Z2511 u33 33),Z3746,(R u56 Z1198 56)⟩⟩,⟨⟨Z158,(R u101 (R u65 Z1692 65) 101),(R u56 Z2815 56),Z4014⟩,⟨(R u78 Z722 78),Z1958,Z3158,(R Z4140 u112 112)⟩,⟨(R u21 Z1048 21),(R u37 Z2284 37),Z3495,(R u21 Z1048 21)⟩,⟨Z1288,Z2590,Z3817,Z1288⟩⟩,⟨⟨(R Z429 u137 137),Z1758,(R (R (R u56 Z2883 56) u64 64) u184 184),Z4037⟩,⟨Z899,Z2026,Z3210,Z899⟩,⟨(R u21 Z1083 21),(R Z2353 u14 14),Z3599,(R u21 Z1083 21)⟩,⟨(R u27 Z1355 27),Z2643,(R (R Z3903 u72 72) u96 96),(R u27 Z1355 27)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1513,(R u37 (R u21 Z2710 21) 37),(R Z3932 u76 76)⟩,⟨(R u78 Z504 78),(R u100 Z1868 100),(R u121 Z2940 121),Z4082⟩,⟨(R u27 Z944 27),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3321,(R u27 Z944 27)⟩,⟨Z1182,(R u79 Z2421 79),Z3661,Z1182⟩⟩,⟨⟨(R u1 Z102 1),(R u27 Z1558 27),Z2771,Z3997⟩,⟨(R (R (R (R Z590 u16 16) u28 28) u44 44) u140 140),(R u37 Z1906 37),Z3105,(R Z4124 u112 112)⟩,⟨(R (R Z1011 u28 28) u148 148),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3415,(R (R Z1011 u28 28) u148 148)⟩,⟨(R u56 Z1202 56),Z2548,Z3752,(R u56 Z1202 56)⟩⟩,⟨⟨(R u100 Z183 100),Z1712,Z2850,(R Z4019 u96 96)⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 Z1969 37),(R (R (R Z3179 u58 58) u64 64) u190 190),Z4146⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u101 Z2304 101),Z3501,(R u21 (R Z1059 u5 5) 21)⟩,⟨(R (R (R Z1311 u28 28) u58 58) u154 154),Z2594,Z3824,(R (R (R Z1311 u28 28) u58 58) u154 154)⟩⟩,⟨⟨Z459,(R (R Z1787 u33 33) u36 36),(R u57 Z2924 57),Z4042⟩,⟨Z906,Z2064,(R (R (R Z3232 u59 59) u64 64) u191 191),Z906⟩,⟨(R u85 Z1106 85),(R u78 Z2365 78),Z3608,(R u85 Z1106 85)⟩,⟨(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),Z2647,(R (R Z3909 u72 72) u112 112),(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u21 Z1452 21),(R u56 Z2654 56),(R Z3916 u72 72)⟩,⟨Z474,(R u100 Z1799 100),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4049⟩,⟨Z924,(R u57 Z2080 57),Z3258,Z924⟩,⟨(R u21 Z1130 21),Z2382,Z3632,(R u21 Z1130 21)⟩⟩,⟨⟨(R u1 Z45 1),(R Z1525 u14 14),(R u101 (R u85 Z2742 85) 101),(R Z3939 u76 76)⟩,⟨(R u27 Z520 27),(R u37 Z1879 37),(R u121 Z2945 121),Z4093⟩,⟨(R u27 Z956 27),Z2165,Z3328,(R u27 Z956 27)⟩,⟨(R u56 Z1191 56),(R u79 Z2428 79),Z3670,(R u56 Z1191 56)⟩⟩,⟨⟨(R u65 Z129 65),(R Z1577 u15 15),(R Z2802 u120 120),Z4002⟩,⟨(R u79 (R u78 Z645 78) 79),(R u37 Z1912 37),(R u57 Z3118 57),Z4131⟩,⟨Z1030,Z2220,Z3445,Z1030⟩,⟨(R u57 Z1242 57),(R (R Z2565 u58 58) u178 178),Z3757,(R u57 Z1242 57)⟩⟩,⟨⟨(R u79 Z344 79),(R u100 Z1749 100),(R u56 Z2860 56),Z4026⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 Z1987 101),Z3198,Z4153⟩,⟨(R u85 Z1073 85),Z2332,Z3521,(R u85 Z1073 85)⟩,⟨Z1336,(R (R Z2615 u59 59) u179 179),Z3868,Z1336⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z1470 u157 157),(R u60 Z2662 60),(R Z3922 u76 76)⟩,⟨(R Z481 u14 14),Z1811,(R u121 Z2933 121),(R (R Z4070 u96 96) u112 112)⟩,⟨Z929,(R u121 Z2100 121),Z3262,Z929⟩,⟨(R u21 Z1141 21),Z2388,Z3641,(R u21 Z1141 21)⟩⟩,⟨⟨Z87,(R u78 Z1543 78),(R u56 Z2764 56),Z3984⟩,⟨(R u27 Z532 27),(R u101 Z1889 101),(R u121 Z2980 121),(R Z4115 u112 112)⟩,⟨Z981,Z2169,Z3357,Z981⟩,⟨(R u56 Z1195 56),(R (R (R (R Z2460 u16 16) u44 44) u64 64) u176 176),Z3701,(R u56 Z1195 56)⟩⟩,⟨⟨Z149,(R (R (R (R Z1629 u16 16) u28 28) u64 64) u160 160),(R u56 Z2812 56),Z4007⟩,⟨(R u79 Z657 79),(R u101 Z1936 101),(R u121 Z3138 121),(R Z4135 u112 112)⟩,⟨Z1041,(R (R (R Z2272 u76 76) u112 112) u124 124),Z3489,Z1041⟩,⟨(R u121 Z1268 121),Z2586,Z3773,(R u121 Z1268 121)⟩⟩,⟨⟨(R u1 Z408 1),(R u100 Z1753 100),(R u56 Z2875 56),Z4032⟩,⟨Z896,(R u56 Z2019 56),Z3207,Z4161⟩,⟨(R u21 Z1078 21),Z2343,Z3546,(R u21 Z1078 21)⟩,⟨Z1340,Z2639,(R Z3899 u72 72),Z1340⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1504,(R u100 Z2683 100),(R Z3929 u76 76)⟩,⟨Z495,(R u100 Z1859 100),(R u121 Z2937 121),(R Z4074 u96 96)⟩,⟨(R u27 Z941 27),Z2117,Z3317,(R u27 Z941 27)⟩,⟨(R Z1154 u151 151),(R Z2406 u15 15),Z3647,(R Z1154 u151 151)⟩⟩,⟨⟨(R u1 Z91 1),Z1553,(R u56 Z2768 56),Z3992⟩,⟨Z567,(R u101 Z1898 101),(R u121 Z3036 121),Z4119⟩,⟨Z992,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3384,Z992⟩,⟨Z1199,(R u121 Z2516 121),Z3747,Z1199⟩⟩,⟨⟨(R Z163 u36 36),(R u101 (R u65 Z1698 65) 101),Z2824,Z4015⟩,⟨(R u79 Z776 79),(R u37 Z1959 37),Z3166,Z4141⟩,⟨(R u21 Z1050 21),(R u37 Z2287 37),Z3496,(R u21 Z1050 21)⟩,⟨Z1296,Z2591,Z3820,Z1296⟩⟩,⟨⟨(R u65 Z437 65),Z1765,(R (R (R u56 Z2884 56) u64 64) u184 184),Z4039⟩,⟨Z901,(R u56 Z2027 56),Z3211,Z901⟩,⟨(R u21 Z1084 21),(R Z2354 u14 14),Z3601,(R u21 Z1084 21)⟩,⟨(R u27 Z1358 27),Z2644,(R Z3905 u72 72),(R u27 Z1358 27)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1515,(R u37 (R u21 Z2716 21) 37),(R Z3933 u76 76)⟩,⟨Z505,(R u100 Z1869 100),(R u121 Z2941 121),Z4084⟩,⟨(R u27 Z945 27),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3322,(R u27 Z945 27)⟩,⟨Z1187,(R u79 Z2424 79),Z3663,Z1187⟩⟩,⟨⟨(R u1 Z103 1),(R u27 Z1560 27),Z2778,Z3998⟩,⟨(R (R (R (R Z591 u16 16) u28 28) u44 44) u140 140),(R u37 Z1907 37),(R u57 Z3106 57),Z4125⟩,⟨(R (R Z1013 u28 28) u148 148),Z2203,Z3417,(R (R Z1013 u28 28) u148 148)⟩,⟨Z1203,Z2551,Z3753,Z1203⟩⟩,⟨⟨(R (R Z272 u5 5) u14 14),Z1729,Z2851,Z4021⟩,⟨(R u21 (R u1 Z847 1) 21),(R u37 Z1970 37),(R (R (R Z3180 u58 58) u64 64) u190 190),Z4147⟩,⟨(R u85 Z1061 85),(R u101 Z2311 101),Z3505,(R u85 Z1061 85)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z2606,Z3825,(R (R (R Z1312 u28 28) u58 58) u154 154)⟩⟩,⟨⟨Z462,(R (R Z1788 u33 33) u36 36),(R u57 Z2925 57),Z4043⟩,⟨Z908,(R u57 Z2067 57),(R (R (R Z3233 u59 59) u64 64) u191 191),Z908⟩,⟨(R u85 Z1109 85),Z2372,Z3610,(R u85 Z1109 85)⟩,⟨(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),(R u56 Z2648 56),(R Z3910 u72 72),(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
