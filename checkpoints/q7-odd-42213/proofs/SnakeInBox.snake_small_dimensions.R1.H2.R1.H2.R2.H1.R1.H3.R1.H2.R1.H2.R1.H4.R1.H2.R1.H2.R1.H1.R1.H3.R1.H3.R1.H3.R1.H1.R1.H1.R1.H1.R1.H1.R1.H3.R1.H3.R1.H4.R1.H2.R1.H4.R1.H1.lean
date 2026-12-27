import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1_H4_R1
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
private def s2720983 : Store4 := (node (node (node (node (node (lf 57349) (lf 12685025453) (lf 990910679573102740) (lf 3293533)) (node (lf 13758505101) (lf 12752183462) (lf 17114587343) (lf 1597475)) (node (lf 10256777027746147745798) (lf 35738356162593) (lf 1957999) (lf 126456722931776)) (node (lf 158333969637392) (lf 12175328519692063703106) (lf 17249050817) (lf 158333969637392))) (node (node (lf 2483101701) (lf 7449600047) (lf 16711885015) (lf 3252619)) (node (lf 114908697043081) (lf 35738221977645) (lf 486445941139456036) (lf 2064419)) (node (lf 14429905047) (lf 565315) (lf 7449976881) (lf 1925315)) (node (lf 125905692598437) (lf 7315497029) (lf 3178773) (lf 125905692598437))) (node (node (lf 1105927) (lf 11215908654132681342992) (lf 14832853205) (lf 125353990062096)) (node (lf 29138736029715) (lf 16980091053) (lf 1071984270166769830) (lf 2064552)) (node (lf 118757524668552) (lf 117111747289221) (lf 2072805) (lf 126458199326806)) (node (lf 127004935774343) (lf 5302181903) (lf 3162407) (lf 127004935774343))) (node (node (lf 1140924423) (lf 1482805) (lf 69825364418639) (lf 125354526933016)) (node (lf 14295441557) (lf 12953575607) (lf 136355080077480) (lf 12214362166)) (node (lf 120958896734348) (lf 127007486173319) (lf 69827243532351) (lf 139653412798566)) (node (lf 10994736881380318609442) (lf 663629) (lf 3326269) (lf 10994736881380318609442)))) (node (node (node (lf 286739) (lf 12684992653) (lf 51682885648454) (lf 3293535)) (node (lf 9731956871) (lf 4228358203) (lf 17248755921) (lf 14228414548)) (node (lf 118207768879251) (lf 35738289045536) (lf 8523735119) (lf 16913006656)) (node (lf 417827) (lf 1925325) (lf 3187075) (lf 417827))) (node (node (lf 4630683653) (lf 11879702671) (lf 1117012018962530456) (lf 3309947)) (node (lf 936845489248256136) (lf 12953559227) (lf 1062977070777794724) (lf 12080971828)) (node (lf 13745439023113) (lf 1614019) (lf 59380607877168) (lf 2064579)) (node (lf 8412490009117514285188) (lf 15906513101) (lf 3211543) (lf 8412490009117514285188))) (node (node (lf 2617434119) (lf 106114751766697) (lf 16980353243) (lf 16912613392)) (node (lf 46730922074117) (lf 69823350956091) (lf 7047274597) (lf 12080144436)) (node (lf 1532059) (lf 1026932878448541828) (lf 1876149) (lf 16913186902)) (node (lf 97318121824421) (lf 4058707078566841466894) (lf 3309863) (lf 97318121824421))) (node (node (lf 9739988966106397196292) (lf 32988906012692) (lf 17114587355) (lf 136349643374616)) (node (lf 14295408773) (lf 17114341567) (lf 876643) (lf 125356540198966)) (node (lf 12819030159) (lf 5436399685) (lf 69827176415294) (lf 2064619)) (node (lf 1532079) (lf 114912791199888) (lf 3342661) (lf 1532079)))) (node (node (node (lf 1335429) (lf 1433647) (lf 122610110881991) (lf 3309923)) (node (lf 13892706439) (lf 8254906427) (lf 140752388292816) (lf 15302156388)) (node (lf 100615582834823) (lf 141300197728433) (lf 140203773452495) (lf 14362001475)) (node (lf 1351717) (lf 1794243) (lf 3260675) (lf 1351717))) (node (node (lf 11074084997) (lf 12819226767) (lf 8255152219) (lf 11275468816)) (node (lf 1812111379) (lf 106115557138605) (lf 495453140528414790) (lf 1597608)) (node (lf 13745371906056) (lf 6778626117) (lf 811091) (lf 125358553464916)) (node (lf 56628540137479) (lf 15906480269) (lf 3326235) (lf 56628540137479))) (node (node (lf 11208302727) (lf 797232803100295312) (lf 16980353229) (lf 11275534360)) (node (lf 10182981044251920580612) (lf 69823216705591) (lf 860263) (lf 125356405981236)) (node (lf 12684845197) (lf 6912860231) (lf 16712016089) (lf 15772450916)) (node (lf 792726454291169416) (lf 14027448463) (lf 3244331) (lf 792726454291169416))) (node (node (lf 84122371432581) (lf 1499191) (lf 1827031) (lf 1376419)) (node (lf 30238247673875) (lf 12819292335) (lf 1941613) (lf 136351656640566)) (node (lf 104463940632718) (lf 57179973926980) (lf 140754602934462) (lf 139654620758136)) (node (lf 1053944579064430754) (lf 6107619411) (lf 3195211) (lf 1053944579064430754)))) (node (node (node (lf 1335443) (lf 4228243495) (lf 122060287959190) (lf 3342701)) (node (lf 2951695233922430500872) (lf 12819325083) (lf 1876069) (lf 1335403)) (node (lf 14429642899) (lf 1153027620231151792) (lf 1144045712696983726) (lf 15435874371)) (node (lf 10773132750418740527108) (lf 5436448837) (lf 3350935) (lf 10773132750418740527108))) (node (node (lf 11074183301) (lf 1450033) (lf 6376087579) (lf 9664225296)) (node (lf 10403094675) (lf 139101174472877) (lf 131407277777095) (lf 15436415078)) (node (lf 84122707067016) (lf 55531042086981) (lf 2072825) (lf 136353669906516)) (node (lf 100617059377319) (lf 6376005711) (lf 3326241) (lf 100617059377319))) (node (node (lf 13355901063) (lf 3557187603) (lf 16980353237) (lf 10201096216)) (node (lf 12147925139) (lf 106115691405495) (lf 8121032805) (lf 136351522422836)) (node (lf 103364428988556) (lf 56630687883271) (lf 13946306040904549089338) (lf 15435915366)) (node (lf 385069) (lf 16040714383) (lf 3211569) (lf 385069))) (node (node (lf 1155085) (lf 30239925518358) (lf 14967070935) (lf 12215148598)) (node (lf 47832447000599) (lf 9371810785588751548590) (lf 139104127590605) (lf 13087801408)) (node (lf 122058542596238) (lf 57179973910536) (lf 141304359002305) (lf 122058542596238)) (node (lf 7315267629) (lf 50583239802948) (lf 3342667) (lf 7315267629))))) (node (node (node (node (lf 155653) (lf 11879686285) (lf 1761367) (lf 3342685)) (node (lf 918828891648401540) (lf 12752183446) (lf 14967054545) (lf 1335363)) (node (lf 10256777044238822162438) (lf 35738221944865) (lf 8523735143) (lf 12885778496)) (node (lf 1335331) (lf 1695949) (lf 17249018049) (lf 1335331))) (node (node (lf 4630585349) (lf 4058562945784431820814) (lf 14564384921) (lf 3162491)) (node (lf 792713258540826760) (lf 1423172670715281452) (lf 3984965149814424109092) (lf 2064547)) (node (lf 118209782145159) (lf 581699) (lf 60480388137040) (lf 16643981379)) (node (lf 99517145063557) (lf 7315628109) (lf 3195157) (lf 99517145063557))) (node (node (lf 1543577607) (lf 106114751783081) (lf 16980353243) (lf 126453501706256)) (node (lf 46730922074131) (lf 9298023808194401697964) (lf 127558852591782) (lf 17047027838)) (node (lf 155037179535378) (lf 125908377182341) (lf 2072789) (lf 14362173526)) (node (lf 127005875364007) (lf 7449862223) (lf 3211559) (lf 127005875364007))) (node (node (lf 1677795335) (lf 29140480991253) (lf 1576312102422495310) (lf 126454038577176)) (node (lf 117108257235077) (lf 140200686117047) (lf 1925227) (lf 13087719478)) (node (lf 10403111055) (lf 127008023044231) (lf 69826438225983) (lf 16643981419)) (node (lf 1433773) (lf 663569) (lf 3211583) (lf 1433773)))) (node (node (node (lf 9518817198302440767492) (lf 15906349229) (lf 51682885648406) (lf 3318163)) (node (lf 113809185431687) (lf 4094124083) (lf 122060556402896) (lf 14362001443)) (node (lf 10268893319) (lf 35738154827808) (lf 8523735087) (lf 139650862661696)) (node (lf 811043) (lf 1695939) (lf 3195139) (lf 811043))) (node (node (lf 4630814725) (lf 16040468655) (lf 1794139) (lf 3342715)) (node (lf 936845489248239752) (lf 139101174472891) (lf 1892455) (lf 12215189558)) (node (lf 18143619768329) (lf 1630403) (lf 1007715) (lf 17046683715)) (node (lf 8412526040113556504708) (lf 14027432077) (lf 3277079) (lf 8412526040113556504708))) (node (node (lf 4764917767) (lf 97318390276241) (lf 14832804045) (lf 139647641436176)) (node (lf 46732801155093) (lf 35738356211759) (lf 66527500755045) (lf 13087703092)) (node (lf 1794203) (lf 1026937276495052932) (lf 1745077) (lf 139652339056726)) (node (lf 128104984289447) (lf 14027448519) (lf 3326247) (lf 128104984289447))) (node (node (lf 84122371432583) (lf 29140413874196) (lf 1827035) (lf 16912678936)) (node (lf 14295670933) (lf 12819325111) (lf 1007723) (lf 126456051843126)) (node (lf 14966513807) (lf 4765294601) (lf 69826371108926) (lf 17046683755)) (node (lf 1925295) (lf 5839167571) (lf 3211591) (lf 1925295)))) (node (node (node (lf 1597573) (lf 3288719399) (lf 122609976533143) (lf 3342691)) (node (lf 927837190414786694) (lf 4501284810151336230938) (lf 140752254075088) (lf 15435874339)) (node (lf 118207768879239) (lf 106115624304816) (lf 140203773452463) (lf 14362894422)) (node (lf 29140078338053) (lf 1925339) (lf 3293443) (lf 29140078338053))) (node (node (lf 13221568645) (lf 16040583343) (lf 6241869851) (lf 98965710602256)) (node (lf 3422724115) (lf 12953559221) (lf 495453140528414758) (lf 14228455508)) (node (lf 17593863946248) (lf 6778691653) (lf 811059) (lf 126458065109076)) (node (lf 10846928735012479320070) (lf 8707854109071898083468) (lf 3178785) (lf 10846928735012479320070))) (node (node (lf 13355786375) (lf 864788446912544912) (lf 1810637) (lf 98966247473176)) (node (lf 10268876947) (lf 69823216672815) (lf 8121032807) (lf 126455917625396)) (node (lf 12684796045) (lf 6912925767) (lf 140754200363224) (lf 136354743648356)) (node (lf 1044931881915957412) (lf 14966972615) (lf 3260715) (lf 1044931881915957412))) (node (node (lf 92918464454789) (lf 34638307581975) (lf 17114587343) (lf 12080021539)) (node (lf 47830433718291) (lf 140200551833775) (lf 7315693645) (lf 16912924726)) (node (lf 122056126677134) (lf 43985163288584) (lf 1153061708313116862) (lf 17047715966)) (node (lf 1417261) (lf 5839151123) (lf 3244363) (lf 1417261)))) (node (node (node (lf 1597587) (lf 3154436111) (lf 118761685827734) (lf 3260783)) (node (lf 2951695242168969052172) (lf 104466222637210) (lf 55531981545509) (lf 1925283)) (node (lf 118209782145171) (lf 140750441922736) (lf 1076488969238724782) (lf 15436636262)) (node (lf 10773348923200854310916) (lf 6241787981) (lf 3178761) (lf 10773348923200854310916))) (node (node (lf 13221666949) (lf 4362477615) (lf 122060556427418) (lf 13087408144)) (node (lf 10403111059) (lf 16980123837) (lf 128108608413863) (lf 1376363)) (node (lf 972861642219094152) (lf 46734412128261) (lf 2040037) (lf 16913170516)) (node (lf 127005338443943) (lf 7449747535) (lf 3178789) (lf 127005338443943))) (node (node (lf 13356032135) (lf 3959873587) (lf 16980353229) (lf 13087473688)) (node (lf 14295408787) (lf 12953575611) (lf 991337) (lf 16912908340)) (node (lf 120956615032972) (lf 98531217821735768159698950) (lf 1153060608667254972) (lf 15772467302)) (node (lf 483373) (lf 8781650092566125265038) (lf 3195187) (lf 483373))) (node (node (lf 9731940485) (lf 34088551759894) (lf 17114587355) (lf 12885426211)) (node (lf 47832446984211) (lf 1581121) (lf 139104127590573) (lf 116561118134336)) (node (lf 35736342700049) (lf 647245) (lf 17249067257) (lf 35736342700049)) (node (lf 4094009381) (lf 50583239802900) (lf 3178845) (lf 4094009381))))) (node (node (node (node (lf 155655) (lf 15906250925) (lf 52232641470487) (lf 3211615)) (node (lf 1216014781417381894) (lf 12282282134) (lf 17248805081) (lf 1597603)) (node (lf 10268893331) (lf 35738289143856) (lf 7449927759) (lf 15772155968)) (node (lf 303139) (lf 1679555) (lf 1157564759124410560) (lf 303139))) (node (node (lf 4630618117) (lf 11879702695) (lf 14564368537) (lf 3187075)) (node (lf 936828446616682632) (lf 1423171021246464044) (lf 468429893160960036) (lf 17046683683)) (node (lf 1253401) (lf 680003) (lf 60480388137008) (lf 16644595832)) (node (lf 125905424130181) (lf 6241755149) (lf 3326229) (lf 125905424130181))) (node (node (lf 2617319431) (lf 97318524493969) (lf 1810651) (lf 15771762704)) (node (lf 46732801122323) (lf 1564735) (lf 130857387475110) (lf 100067638165556)) (node (lf 155037179789339) (lf 1026937276964839618) (lf 2072757) (lf 15772336214)) (node (lf 127005875298439) (lf 6375989263) (lf 3227943) (lf 127005875298439))) (node (node (lf 1677795333) (lf 33538661720085) (lf 1576329145188302926) (lf 10201423896)) (node (lf 117110136316053) (lf 12953575599) (lf 893035) (lf 116560447045686)) (node (lf 12819062935) (lf 963883583311200390) (lf 69827176546398) (lf 16644923512)) (node (lf 1925293) (lf 14027448465) (lf 3277119) (lf 1925293)))) (node (node (node (lf 1106053) (lf 15906218125) (lf 47834259308566) (lf 3342687)) (node (lf 11745239183) (lf 8254890043) (lf 140752388325592) (lf 14362632278)) (node (lf 12282175639) (lf 106115691421873) (lf 69826438291503) (lf 14227767363)) (node (lf 1351843) (lf 1794255) (lf 3227907) (lf 1351843))) (node (node (lf 9463472261) (lf 12819226791) (lf 6376104027) (lf 83572547584016)) (node (lf 1204243) (lf 12685107381) (lf 56631493189671) (lf 12886278208)) (node (lf 18143619751945) (lf 1613893) (lf 1007699) (lf 17047249022)) (node (lf 1368103) (lf 13758931085) (lf 3293463) (lf 1368103))) (node (node (lf 4765048839) (lf 106114751766673) (lf 16980353237) (lf 10200834072)) (node (lf 46732801122309) (lf 69823350956087) (lf 7047274597) (lf 116560312827956)) (node (lf 14698111123) (lf 1630279) (lf 2039929) (lf 126459138850916)) (node (lf 128104984289445) (lf 14966989007) (lf 3162411) (lf 128104984289445))) (node (node (lf 92918464454791) (lf 32988905898004) (lf 14967038159) (lf 139648178307096)) (node (lf 7822230218758660702340) (lf 140200551866551) (lf 1941739) (lf 12214689846)) (node (lf 14966841495) (lf 5436399625) (lf 140754603065566) (lf 17047576702)) (node (lf 1532067) (lf 6107603027) (lf 3342663) (lf 1532067)))) (node (node (node (lf 1335431) (lf 4228259887) (lf 122060287959238) (lf 3260781)) (node (lf 1187857) (lf 12819341499) (lf 6913040483) (lf 15436374118)) (node (lf 118209782161559) (lf 1153027620231151792) (lf 131407143362735) (lf 15301640259)) (node (lf 55528894341157) (lf 1053962173398220994) (lf 3318163) (lf 55528894341157))) (node (node (lf 11074117765) (lf 16040452239) (lf 6376087635) (lf 100065222246416)) (node (lf 3025491222364862709779) (lf 139101174472885) (lf 468430992672604198) (lf 14362673238)) (node (lf 17593863929864) (lf 5704818693) (lf 679987) (lf 14227955796)) (node (lf 10847144907794593103878) (lf 1695823) (lf 3211553) (lf 10847144907794593103878))) (node (node (lf 13355835527) (lf 3691421747) (lf 2072797) (lf 100065759117336)) (node (lf 99516071190675) (lf 11732417495893935570990) (lf 8121032805) (lf 12080472116)) (node (lf 14832279693) (lf 5839052807) (lf 8523833435) (lf 16913301604)) (node (lf 1044928033423917192) (lf 16040714439) (lf 3309867) (lf 1044928033423917192))) (node (node (lf 92919001325701) (lf 34088551858214) (lf 1827023) (lf 12080930868)) (node (lf 30238247673863) (lf 17114325175) (lf 7315693613) (lf 139650191573046)) (node (lf 122058542629014) (lf 57179302821896) (lf 140203706269886) (lf 122058542629014)) (node (lf 3288703013) (lf 1744981) (lf 3260747) (lf 3288703013)))) (node (node (node (lf 873787397950718084) (lf 7449468967) (lf 122060220711062) (lf 3285391)) (node (lf 2951695242168969035784) (lf 1548349) (lf 59930162274341) (lf 16643981347)) (node (lf 12282159239) (lf 140750441906352) (lf 1144045712696787118) (lf 1925187)) (node (lf 99517413531813) (lf 7315529805) (lf 3211529) (lf 99517413531813))) (node (node (lf 13221798021) (lf 4362477613) (lf 1810525) (lf 116557896908816)) (node (lf 84672462880915) (lf 12685058221) (lf 130857454854342) (lf 1925288)) (node (lf 118757524684948) (lf 55531042021381) (lf 2040021) (lf 139652204838996)) (node (lf 100616656707719) (lf 6375989319) (lf 3227941) (lf 100616656707719))) (node (node (lf 7305658333200028598407) (lf 3691405331) (lf 1826911) (lf 116558433779736)) (node (lf 10268876933) (lf 140200686117051) (lf 128108608659625) (lf 139650057355316)) (node (lf 120958896783508) (lf 127008023109831) (lf 2089087) (lf 136354877866086)) (node (lf 483375) (lf 1712209) (lf 3178813) (lf 483375))) (node (node (lf 95117487743109) (lf 105015642742935) (lf 140202699579599) (lf 12886237248)) (node (lf 47832446984199) (lf 35738356260913) (lf 139104127393965) (lf 117660629778496)) (node (lf 158331889188880) (lf 745549) (lf 17249067201) (lf 158331889188880)) (node (lf 7315234853) (lf 46734747664404) (lf 3244381) (lf 7315234853))))) (node (node (node (node (lf 286727) (lf 11611185293) (lf 52232641372183) (lf 3277151)) (node (lf 1216014783430647814) (lf 104465886920854) (lf 17248788697) (lf 14227767331)) (node (lf 100615582834835) (lf 35738289143840) (lf 7449927727) (lf 136352327729216)) (node (lf 319523) (lf 1794253) (lf 3162371) (lf 319523))) (node (node (lf 2483200005) (lf 12819243183) (lf 16711884953) (lf 3219847)) (node (lf 936845489248256140) (lf 106115557187765) (lf 486445941139210276) (lf 17046986878)) (node (lf 18143619768341) (lf 811075) (lf 60480119504944) (lf 2064451)) (node (lf 99517413499013) (lf 14027432133) (lf 3162391) (lf 99517413499013))) (node (node (lf 4764803079) (lf 106114751783057) (lf 14832853205) (lf 136349106503696)) (node (lf 29138736029701) (lf 35738356244535) (lf 1908841) (lf 105565196386356)) (node (lf 1269907) (lf 954875284410613892) (lf 1876181) (lf 136353804124246)) (node (lf 8486322024707295297670) (lf 7449731087) (lf 3260711) (lf 8486322024707295297670))) (node (node (lf 1677860873) (lf 32988906012708) (lf 14967070935) (lf 15771828248)) (node (lf 12147925125) (lf 140200686117039) (lf 909419) (lf 117659958689846)) (node (lf 12819062927) (lf 1035941177349128326) (lf 69827176546366) (lf 2064491)) (node (lf 1433763) (lf 14027432081) (lf 3350935) (lf 1433763)))) (node (node (node (lf 1204357) (lf 8707709976289488437388) (lf 51682885550102) (lf 3162467)) (node (lf 13892722831) (lf 4228341787) (lf 140752388325584) (lf 15301640227)) (node (lf 14429659287) (lf 141300197744817) (lf 110621361574202983892762670) (lf 14228676692)) (node (lf 1368227) (lf 1925327) (lf 3252619) (lf 1368227))) (node (node (lf 10000343173) (lf 11745419407) (lf 6241869907) (lf 10939924496)) (node (lf 1543675923) (lf 16980091067) (lf 61029808136231) (lf 1376323)) (node (lf 17593863946260) (lf 5704884293) (lf 1007667) (lf 117661971955796)) (node (lf 56628540203047) (lf 14832738445) (lf 3195163) (lf 56628540203047))) (node (node (lf 10134560903) (lf 106114751733905) (lf 1810645) (lf 10939990040)) (node (lf 10182836929063844724740) (lf 69823350956079) (lf 8121032807) (lf 117659824472116)) (node (lf 10403094669) (lf 5839118407) (lf 17249018089) (lf 15301697636)) (node (lf 128104984289417) (lf 16040730831) (lf 3195179) (lf 128104984289417))) (node (node (lf 92919001325703) (lf 103366241058964) (lf 17114587351) (lf 1376291)) (node (lf 1237015) (lf 17114325179) (lf 1958123) (lf 15772074038)) (node (lf 14966841487) (lf 5436383241) (lf 140754603065534) (lf 16913465464)) (node (lf 1925307) (lf 5704933395) (lf 3162443) (lf 1925307)))) (node (node (node (lf 1597575) (lf 7449485359) (lf 999917878962077846) (lf 3309933)) (node (lf 26940249612297) (lf 12685107355) (lf 106993846205060452603936802) (lf 876579)) (node (lf 12282159251) (lf 140750441922748) (lf 1144045712696983758) (lf 15302418532)) (node (lf 55528894275589) (lf 1679437) (lf 3326211) (lf 55528894275589))) (node (node (lf 13221601413) (lf 8781505959783715618958) (lf 8255168603) (lf 105562780467216)) (node (lf 10134659219) (lf 12953559213) (lf 495453140528185382) (lf 15302197348)) (node (lf 84122774184073) (lf 6778560517) (lf 67076786634802) (lf 15772319828)) (node (lf 10847144912192639614982) (lf 5436465223) (lf 3244321) (lf 10847144912192639614982))) (node (node (lf 11208417415) (lf 3959857203) (lf 14832804045) (lf 105563317338136)) (node (lf 117108257235091) (lf 11732696719070832541742) (lf 860261) (lf 15772057652)) (node (lf 14832607373) (lf 6912794631) (lf 8523833403) (lf 139653278580836)) (node (lf 1044931881915941000) (lf 13893165199) (lf 3326251) (lf 1044931881915941000))) (node (node (lf 92919001391241) (lf 34088551858198) (lf 2089183) (lf 12214255651)) (node (lf 47830433718279) (lf 17114325167) (lf 13429720636300764741676) (lf 12885450816)) (node (lf 122058542629006) (lf 57179973926920) (lf 17249067261) (lf 122058542629006)) (node (lf 4094042157) (lf 51132995510293) (lf 3293515) (lf 4094042157)))) (node (node (node (lf 1409359877) (lf 4228243471) (lf 14564384981) (lf 3342703)) (node (lf 97316511015049) (lf 35738222026805) (lf 486445941139456068) (lf 16644333688)) (node (lf 14429642887) (lf 1597507) (lf 7449976913) (lf 1597547)) (node (lf 95119098552453) (lf 6241755205) (lf 3244303) (lf 95119098552453))) (node (node (lf 7231862348606289805445) (lf 4362477585) (lf 191321265094732) (lf 117657408552976)) (node (lf 1220629) (lf 16980091061) (lf 130857454854310) (lf 16644374648)) (node (lf 118757524684936) (lf 97926681115943859833552900) (lf 2039989) (lf 125358687682646)) (node (lf 127005875314855) (lf 7449731143) (lf 3309861) (lf 127005875314855))) (node (node (lf 1122313) (lf 92484965266054652776169490) (lf 69825364451415) (lf 117657945423896)) (node (lf 12147957909) (lf 106115691372719) (lf 136904835915945) (lf 105565330604086)) (node (lf 120958896783500) (lf 118211393151111) (lf 69827243663455) (lf 16913317990)) (node (lf 483363) (lf 663631) (lf 3277117) (lf 483363))) (node (node (lf 11611021453) (lf 104465886920854) (lf 17114587351) (lf 548899)) (node (lf 10256632912558071889926) (lf 35738356260897) (lf 1067481769849749676) (lf 125357211287616)) (node (lf 158333969637400) (lf 745551) (lf 17249050873) (lf 158333969637400)) (node (lf 7315365933) (lf 50583239688212) (lf 3277149) (lf 7315365933))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10222acc4eb0ab1 0x32c097477586a6 0x69c15e826e8eef 0x68c13741a781ce) (w 0xfac205477981ce 0xb7417381f08ef7 0x1df6296856885bb 0x11d40bc805907b5)) (q (w 0x9a23bfc2270456 0x1e0e12a87818196 0x9e223ec47d0829 0x66a3c2c4b50a66) (w 0x2c2c385890b76 0x1e2628185668f0f 0x9da3c5c0670265 0x14d4205478d8a5e))) (q (q (w 0x1e4612a82768f1f 0x171a3c9c3eb07f5 0x15143b745c78c3a 0x1c223cbc53f0f2b) (w 0x7c23ccc57f0b06 0x12c216dc2db05ca 0x189c2f8479b892a 0x185630e86148f3b)) (q (w 0x10223cfc4250d65 0x133c29347a187d6 0x1e9617485708f47 0x1e9e17482e10de9) (w 0xa0a3d4c2f504fd 0x11c420c47ab85ea 0x1ebe29685648f5b 0xfac1fe47b18812)))) (q (q (q (w 0x1ed616685688f67 0x3fa2d7c6270b5d 0x9240f845a98b52 0x1ee612a826a8f6f) (w 0x86e10f821b04e9 0x14fc3ddc5390db5 0x16562ca85ac8f7b 0x16b629c85430e71)) (q (w 0x15143dfc5430d99 0x175430585f68f83 0xa123e1c1e10702 0xf1c3d847c5837a) (w 0x67413743c18782 0x1f1e1628282878f 0x175e0f085990bad 0x1723e4c2e902f1))) (q (q (w 0x38436647cb837a 0x140c2b547cd81be 0x1a7c392801c8f9f 0x36c0a380bc8e4b) (w 0x1f4e0dc827e8fa3 0xa0a176c2ed03e1 0x13c42ad47d585c2 0x1f6616683088faf)) (q (w 0xff23edc471082d 0x17540f047dd8a6a 0x5360a6843a8bab 0x19e23e4c4770f91) (w 0xc723efc18f050a 0xb3413a47e18576 0x1f9606e81408fc7 0x1f8c3f3c52f0f69))))) (q (q (q (q (w 0x1fae310858c8fd3 0x17ca3f6c00b0ba2 0x1fae1c0800b0fd6 0xdca3f7c25504cd) (w 0xccc1fc437380be 0x52c224843a8fe3 0x1fce0a5843a8893 0x9d23fac53304e9)) (q (w 0x135c1b847f784aa 0xabc16081f08ff3 0x13f401d83b28ff7 0x5cc14c82f88ffb) (w 0x16642cb47ff82f2 0x1666298849e8b2f 0xb343fb480187f2 0x20160c8826a9007))) (q (q (w 0xd92403c3330dfd 0xf4c1b248098656 0xc6c15b82da86cb 0xccc1ff43d3863a) (w 0x163c2c6800a9017 0x163e0a481748b1b 0x1ba2406c3330da1 0x6ec0f8480f8666)) (q (w 0x20460a4815e8377 0x782409c0cb0f71 0x14bc13447ed8fda 0x17462e881e0902b) (w 0x7c22f9c5f30701 0xab40f842a7854e 0xccc3fc42ad857a 0x205e23d87f28ff3)))) (q (q (q (w 0x9aa40cc23f0611 0x52414d481b8196 0x207629785688537 0x161e2c485870015) (w 0x103a2c4c0f90819 0x62440d481f81de 0x95413c4821830a 0x209606381349047)) (q (w 0x2aa413c14702b9 0xc2a414c07f0496 0x1fc053482b847e 0x1c603880a4905b) (w 0xd92417c0b902e5 0x4e21b2c32b0826 0x1e74302441380be 0x1ec038479d8702))) (q (q (w 0xa5e14b82c280e3 0x5ca418c0ef0819 0xac41534833828e 0xaa415b81f0854f) (w 0x20d621385528563 0x122a41bc3eb0b11 0x14b41fe483988e2 0x20f61f5840c9077)) (q (w 0x20fe20685310961 0x2a2420c3e306ed 0x140c2b24843811a 0x211e28981f0908b) (w 0x1052424c46d0829 0x1da4153484b88ce 0x11dc2b842a7856a 0x213640383fc856b)))))) (q (q (q (q (q (w 0xa12427c4950965 0x1472428c05900b6 0x14c425a485387aa 0x215e281884e90ab) (w 0xff242cc52b0961 0x1f7a42dc3eb101a 0x1114246485d822a 0xd34262485f88ce)) (q (w 0xa12431c50110c3 0x4f225dc41b0976 0x9ba432c13f005e 0x89418d486781be) (w 0x21ae046823690d3 0x7c242ac8550819 0xb8c140486d85b2 0x21c620f841890df))) (q (q (w 0xc6017803104dd 0x1032439c5030e65 0xf8c1bc487586a6 0x21e6115856e90ef) (w 0x124a43dc2dd0636 0x165c005487d8752 0x21fe23784168b2f 0x5e2440c353096d)) (q (w 0xbcc1764883811a 0xf8c281852685db 0x221e2378418910b 0x6b4444c2c504fd) (w 0x223628185249117 0xbc413f822f02f1 0x223e112827e845f 0xa0a448c3e30a51)))) (q (q (q (w 0x125425a489385da 0xc6a44bc353112b 0xd4c41e489985b6 0x22761f1862c9137) (w 0x7c242ec27110b9 0x21e444fc2b90556 0xb7c447831a90f3 0x228608687aa911f)) (q (w 0x228e0f882ef0ae1 0x6a2452c3330ea9 0xd60c68035040e 0x146a0d4c4ef0a2d) (w 0x13bc28c420789de 0xd9e19583668a2f 0xd1a1a2c3290689 0xca41a443478652))) (q (q (w 0xd2e194834a8693 0x14720e3c18f038d 0x13b427f451989de 0x6ae0c681aa89ff) (w 0x13da28dc4ef10a5 0x61c0db44f789ca 0x6ce0c381b2836f 0x97a0dac1870369)) (q (w 0xc8419f425f8312 0xd6e191835a867f 0x143a0ccc1850331 0x13a424b450f89ce) (w 0x66e0c2819a892f 0x215a28ec4cd112d 0x11841e048538992 0xc4618888788783))))) (q (q (q (q (w 0x2212114c2290efd 0x6143c3477f89a2 0x164e2c9800a8f0f 0x2a2c5c58b0015) (w 0x17340f0400b8b22 0x17362e781e08b23 0x97a0f0c5d303c1 0x17bc1c0425f8bb6)) (q (w 0x174e2f883808b9f 0xe022edc5f50701 0x17e41c045ef8bee 0x17c630984968703) (w 0x125a2fac611092d 0x18ac2ac44978c1e 0x17e631485588bef 0x169a2acc6230ab1))) (q (q (w 0x18942e045a78c4a 0x164631285908b83 0x125a2e7c6250b9d 0x18942ac44978c4a) (w 0x168e31385a28ab3 0x17322c5c6270b15 0x189c12f45cd8c4e 0x174e31385d284bf)) (q (w 0x17122dec6210b79 0x187430d45c58c42 0x2e30e800a8c1f 0x176a0f0c61d03c1) (w 0x182c30045db8c3a 0x182630586088c03 0x17ba2c9c60b0b25 0x179c2d845ef8c16)))) (q (q (q (w 0x172e2f385ca8b63 0x17822d2c5e70b49 0x179c2dc45e18bce 0x179e390801c8b73) (w 0x721c5c38b0039 0x1a0400e43298652 0x184638f801c8c17 0x7218fc31f0039)) (q (w 0xe1400e432b8656 0xe461c8801c870b 0x72309c6b10039 0x1c3c00e461b8e2e) (w 0x188637c801c8c3b 0x72311c7290039 0x1c4c00e46258e5a 0x18a6371801c8c4f))) (q (q (w 0x72315c71b0039 0x1b2c00e465b8cb6 0x7631d801c8d03 0xe5200dc01b0729) (w 0x4c1ca463b8d0a 0x5e00b83948027 0x179a1cac69b0c75 0x60c30545e78d36)) (q (w 0x182e34c86108307 0x17c218fc683063d 0x62c2fa45f18316 0x125e0c584968beb) (w 0x186a308c6710c25 0x1a2430e46138d22 0x187633e86208c37 0x1892310c6a30c45))))))) (q (q (q (q (q (q (w 0x1a3431346238d4e 0x189e33c86288c4b 0x196a314c6950c55 0x19d4340462b8c9e) (w 0x76317801c8c77 0x9aa188c30d0621 0x95c3f6462f8a66 0x6c392465b84b2)) (q (w 0x1a063b28013002e 0x9a2342c1bf0985 0xd4c36946b184aa 0xfcc1aa858c8d97) (w 0x1b4a371c40b081e 0xccc3ab46f98a06 0x1c4e26c87308e1f 0x224238bc4d50ea9))) (q (q (w 0x6fc25f471b89b6 0x1c8623f87a48e3f 0x227c18882e70635 0x91c126886c85cf) (w 0xc6a188c31d062e 0x227c123872985be 0xb9c18b43118622 0x9bc01a816085cf)) (q (w 0xfbc1f687ea806b 0x1e963ee82688e5b 0x1fae126824703e1 0x14923f6c0f10b19) (w 0x1122436c4e509ce 0x46405e444988f2 0x16aa23cc0d9028e 0x13da081c1030016)))) (q (q (q (w 0x9da30bc5ef0c2e 0x2216078887984ba 0xff2448c1210fa9 0x14d413b4897817e) (w 0xa940f085de914f 0x22a628184b0854b 0x6c30e48ab892a 0x9d2456c013002e)) (q (w 0x5c31148af8a5e 0xfea458c76d0026 0x139c29148b3887a 0x3d43f648b589ca) (w 0xeb401b83488fdb 0x46408f87248693 0x85410b8566916f 0xc9419083f89173))) (q (q (w 0x85410b856a9177 0x84c45788b8917b 0xbc443548af842a 0x22fe17a857090d7) (w 0x12d2460c4e90941 0xce439648c38096 0x231645d83fb07fe 0x231e1de83c30961)) (q (w 0x127a461c0491185 0xe8c25348c9892a 0x155c2b448cb873e 0x14cc24f48cd8592) (w 0x23461d1849e919f 0x230a469c54b0e75 0x139446048d5892a 0x50e2d781429183))))) (q (q (q (q (w 0x4c00d80170c25 0x234e2a288d291af 0xa1a46cc2c50ad1 0x117420b48db8242) (w 0x22b638288ac91bb 0x127a46ec34d11b9 0x159a46fc4e509d2 0x5c31248e18aae)) (q (w 0x238e3a2801b0026 0xfe216bc5e505ad 0x1f9c13b45e587da 0xcde19b83748fcf) (w 0x22c63b6801b1161 0x81a3f3c2cd0fcd 0x23962b8856d0466 0x29a473c08102c1))) (q (q (w 0x17b41ad48e9811a 0x23b645d870c91d7 0xdc2477c47f0ae9 0x6bc13a48f186a2) (w 0x6c413c48f38596 0x17442c987ed11eb 0xedc25848f78baa 0xb405343bb8776)) (q (w 0xe9c34048f98152 0x23f60dc828091f7 0xd9a47fc1fd0331 0xd9225cc4b907aa) (w 0x16ac07f436580b2 0x81412849018016 0x94617182e6840b 0x81618e82050ab5)))) (q (q (q (w 0xd9a173c33306e9 0x106420d846d00a6 0x241608787ac9207 0x135435b49078846) (w 0x9462bc82509213 0xac2485c1150835 0x12c243dc2b710f6 0x1492486c50506a2)) (q (w 0x14242b2490f8472 0x3cc07b85969223 0x244e2f983810dc6 0x14241a783c10791) (w 0x15cc11582b08783 0xf261e982e9062e 0x21da1e9c3330949 0xccc1fe491580ce))) (q (q (w 0x24660338840922f 0x128248dc59907f9 0xfea48ec4950992 0x162221ac42d086a) (w 0xff248fc3250646 0x248619083250196 0x1c423f2c0750fc9 0x2e418f4923923e)) (q (w 0x249e11a8178924b 0x38c49249298ae6 0xc8c26d8370924b 0x107c491492b8642) (w 0x24b626c87149247 0x20c2495c3dd1255 0x122a497c3250646 0xc8c206493187ba)))))) (q (q (q (q (q (w 0xdcc09d4933864a 0xc8419187b3017e 0x1004019813a86e7 0xf741b9870d124a) (w 0x1d435740338916 0x1c343d980bf0272 0x102422e8033084a 0x3bc19083250646)) (q (w 0xce48387111266 0xce0198147063d 0xc7a1b9c1c9097d 0xca492c01b0026) (w 0x10f445d4935889e 0xcc49a870d1177 0x24d602f83748067 0x22ee45d844f0e19))) (q (q (w 0x15ca49bc2bb0ab5 0x1514364493988ee 0x3bc3d6493b9242 0x196449d870c927b) (w 0xce39380330a86 0x3740b0802d0275 0x24ee1668304805b 0x4f249fc0670269)) (q (w 0x10843d64941884e 0x250e03b81388f5b 0x43c4a2c9330e21 0x160c2a9494781de) (w 0x16420c4949884e 0x47c20e494b882a 0x253e02b841a929b 0x225a4a8c5390e4d)))) (q (q (q (w 0x254e3868321064a 0x4ea4aac10b02f1 0x225e1908325112e 0x2a24abc06f0d5d) (w 0x21f42ad42298452 0x1fc12281f090fb 0x18e404480a50152 0x136c1ba805f00ce)) (q (w 0x1a0c19186af1256 0x25660a483210e3a 0x251607781131289 0x4ec44b80e10e19) (w 0x256432c894512ae 0x2fc4a2813892b7 0x109438683210f66 0x19644ad84230e22))) (q (q (w 0xcc4a8872312b2 0xcc4ac865912ae 0x4e2019c9510e46 0x151439349458216) (w 0x248c38689210d92 0x3bc20949238dc2 0xff44998375017e 0x1c4419083250646)) (q (w 0x1964212870d0846 0x2fc3d949239246 0x248e26d892292af 0x249638e80171249) (w 0x2566190832306e9 0x1c44233846d1249 0x24ac245845d0812 0x1caa492c3250646))))) (q (q (q (q (w 0x18e423b823f1276 0x24941d580810916 0x10f40ad815d053a 0x248c4a9803311da) (w 0xaec39346398dc2 0x1bdc4a9803302ba 0x1c9c2a188bb0c72 0x18e6229848a8067)) (q (w 0x9da370c08102bd 0x23b612a88bb859a 0x8fc491c3e30a4d 0x24ae222843a924b) (w 0xce01989510e45 0x254e0378075063d 0xa124adc3670829 0x1c64357895d837e))) (q (q (w 0x2586019895f89a6 0x4542a388970e19 0x254c35748978066 0x4544af895892a7) (w 0x1c8c44b805f0066 0x35c4a948978a76 0x1c44497813e81af 0x35c3864897912e)) (q (w 0xc8409e80bf07fa 0x254a06bc897064a 0xcc44b80d7020e 0x225e1ee848e81af) (w 0x4e2497c42701ad 0x17c1fe8953817e 0xc84192895912bf 0x35c212870d12c2)))) (q (q (q (w 0x35e4978723128e 0x24b246cc8d904fd 0x24b64a8872301ae 0x256402f8947027d) (w 0x251c4af492d925a 0x109438684d912b2 0x25443918321064a 0x35e49680d70e2a)) (q (w 0x242a38ac115027d 0x43409c490b80a6 0x24be237856c925b 0x22a619383231151) (w 0x5e24a3c4d30961 0x146c261495180aa 0x6c30d495f897e 0x258639b80170026))) (q (q (w 0x14624b1c2ef0535 0x90c3db422b8456 0xe8c21683808487 0xb4416987c28f6f) (w 0x12d410e81b292cb 0x177c15149678962 0x25a6110828903c2 0x1c82486c4d11219)) (q (w 0x3342cb47218afa 0x6c315496b818a 0x25b63338013002e 0xad2417c0b7105d) (w 0xbb42b7496f8aee 0x3e43c7827692e3 0x25ce14a81f08f1f 0x9a24bac10d04fd)))))))) (q (q (q (q (q (q (q (w 0x42c09d465b8cb6 0x964015890092ef 0xfdc134826d04aa 0x45421184169203) (w 0x25ee26e868492f3 0x81e11a83d9040d 0xb8c2be887b062d 0x9e4026840c90f7)) (q (w 0x34c0c1497d81fa 0x25020c1c13d10ca 0x61c13c497f817e 0x3bc08686770312) (w 0xd4c25a497f92fe 0x23f616f88fc896b 0x12d60c581870969 0xf4a3e2c1230f89))) (q (q (w 0xa124c0c18b030a 0xbc413f49838242 0x1ebe3d7840a930b 0x20224c3c5450d41) (w 0x4e24c4c4bf07aa 0x25724c5c11100de 0x134c25a498d821a 0x263e4c48684896b)) (q (w 0x26464c388210ce5 0x1eba4c0c4d91301 0x173c284846101fe 0x10fc2fd85a70ab2) (w 0xff43dc8431073e 0x614004800707f6 0x264434b867f03be 0x19cc0c581890a6e)))) (q (q (q (w 0x13fa003c3eb130e 0x1504004c3b1041a 0xa740c5c55b02c2 0x19cc0c2818904ce) (w 0x13744c441df930e 0x1a4c34781bf12f6 0x19bc4c584b51302 0x19ec35288030cee)) (q (w 0x2fc0ef85810aee 0x100c0c38455000e 0x19344c386730d42 0xfea003c69d1322) (w 0x25fc32641df8196 0x6140c4882104d6 0x1e00389870ce6 0x1a8400385430d0d))) (q (q (w 0x61623b848c800f 0x124a106c2451085 0x155429b43b1879a 0x13fe2108552896b) (w 0x21f22acc0750281 0x151c1a445a788a2 0x1a1a1a4c1610802 0x1c3458821083e)) (q (w 0x1932337c9870ce6 0x1c345866f0846 0x4fc48581828cdf 0x1c34581150cde) (w 0x1a1c2a186a08307 0x60e0c1864d1322 0x6240c3893d04f1 0x19dc003868b0cde))))) (q (q (q (q (w 0x35c32c40078306 0x60e19385f481af 0x125a0c3c3270be1 0x247c06b4189864e) (w 0x125e49080d6864f 0x213a2f8c4cb1129 0x132c46a45f58996 0x196627287b68c9b)) (q (w 0x185a337c4c91155 0x1604188461789ca 0xf7c23083c08623 0x19ce09086de8783) (w 0x156c004c00902c1 0x1444239856c8cef 0x19fe0c385368cf7 0x1fc2343c19704d5))) (q (q (w 0x15dc2b6468b87d6 0x1a4e07c877a8d1f 0x103234bc3dd06ed 0x1a761a983f301e6) (w 0x9d2350c4290919 0x12ca352c2890516 0x85e10b82150fea 0x12543dbc3530961)) (q (w 0x208607c81308feb 0x12da421c75111ad 0xd54281840d0092 0xe042f785970306) (w 0x21f600385310782 0x1dca44ac53107f5 0x22ae33586f31142 0x235608981090c45)))) (q (q (q (w 0x235e2e9860508c9 0x127a485c72b0ed6 0x14c4198891f89e6 0x3ec12e82789243) (w 0x25fe10e850e927b 0x1c2c385a1019d 0x1e841dc83769303 0x35409e4987869e)) (q (w 0x10940a040d58212 0x39607281389313 0x211a4c8c5130ae9 0x72423c4c509de) (w 0x191400b80130036 0xec61d8848c9327 0x3e407d80fd1301 0x265e237841c932b))) (q (q (w 0x2666109821d0a4d 0xad2488c52d1221 0x6fc437499b85d2 0x149c0fc8616933b) (w 0x8244b946178a46 0x5cc0ad815d0462 0x124080420982ea 0x105a118c27704ea)) (q (w 0x1f0a4b9c05700b6 0x129425083a109ea 0x117c2b2499f800e 0x1e342b349a18aaa) (w 0x269619d83fc9347 0x1e024d3c4d906e1 0xf94009478184ae 0x15dc45f49a987ce)))))) (q (q (q (q (q (w 0x161e0038586917f 0x162a005c0070015 0x1c396458b800e 0x165e00385968e5b) (w 0x164a2c6c0070b19 0x1c2ea4593800e 0x175e00385d68bab 0x16422e8c0070ba1)) (q (w 0x1c2e64591800e 0x78600381e08b9b 0x2312371c0070dc5 0x1c08148c5800e) (w 0x1f0e00387c28207 0x1fb2152c0070549 0x1c47b47ed800e 0x244e003891291ef))) (q (q (w 0x25924b4c00712d1 0x1c4804965800e 0x196e003865a9203 0x127a003c00712d5) (w 0x1dc321496b8662 0x17240da49ab8cc6 0x164c2ea49ad8b26 0x6fc26e84be935f)) (q (w 0x17442e281b29363 0x26d62cb83809367 0x1e1a0ddc18f0375 0x26de1338269004e) (w 0x13641fe8265094d 0xd3c20449b98666 0x1c0c349bb88c2 0x16a24dec35306aa)))) (q (q (q (w 0x65413345a98b16 0x26060578980937f 0x1af24e0c32f1369 0x3e413b49c389be) (w 0x6fc26249c584aa 0x272612786bc938f 0x1d424e5c0531011 0x11542ad49cd8a8e)) (q (w 0xc342768769139f 0x7341b9430d861e 0x16c25e41cd89de 0x1312187c4ef097e) (w 0xdce27781c510a2 0x1314428c1cb0d79 0x274e06f813893a3 0x1da244bc89706e1))) (q (q (w 0x275e36b89d58a8a 0x1af24ecc21d0369 0x19124edc13f00de 0x14e43b449c99392) (w 0x4c24efc76513bb 0x13bc49c49e18196 0x38e07189889273 0x24e6186857d1271)) (q (w 0x93c4c982390efd 0x1db41c48393071e 0x1d6a49cc6bd1272 0x13fa4c4c9391386) (w 0x12f418788090b06 0x1d6c1c784ef1312 0xd3426044ff9272 0x19c12786448b07))))) (q (q (q (q (w 0x1d9426d83770d7a 0x12f43ad44ff89fe 0x27224c4c4ef1272 0x13fe1a684ff07c6) (w 0xe3c1c9896d1312 0x27443ad49898712 0x13fc4c484ef1272 0xe241c7839312da)) (q (w 0xa1c1a6881e89ff 0x150c3b4481f898a 0x262601d834692db 0x12a24e1c34d0979) (w 0x1d92254c4ed039a 0x13fc4a489c989b6 0xf8c4e183709293 0x1d6c27784a9065a))) (q (q (w 0xe3c12789931272 0x1cda254c3890726 0x27463fc89c38a86 0x1d6c25e89e3869a) (w 0xf8c3b484ef1272 0x12a4421824f1326 0xe3c1c483931292 0x25a413b44a98d7a)) (q (w 0x99c05f813901de 0x252612a82fb0f72 0x252424e8861134d 0xf8c3ad84e309de) (w 0x73c0e584ff09ea 0x14a429384df0eca 0x131c127899307c6 0x1af426e88430472)))) (q (q (q (w 0xe3c1c483930952 0x20221c4c9390eb6 0x131408a83938222 0x72c1c486ef04fe) (w 0xe3c27784a90d7a 0x13fc49c875b061a 0x12a602c89508713 0x5e4049809f13a5)) (q (w 0x13fc186838f03d6 0x219406a832a813f 0x1a6c087809f0822 0x27e1c7880909fe) (w 0x27e04f83890dad 0xc343d0845d0951 0x27c1b18745069a 0x1b5a186c9390eb6))) (q (q (w 0x14c27f838901ca 0xc3439b809f00b2 0x131442884bc813f 0x24e43ad80e589de) (w 0x113c247409f813e 0xe26277871e861b 0x179a254c81d04e9 0xa7413780e701b2)) (q (w 0x13bc2ba82c5060a 0x70404f87050472 0xcaa27fc6bd0392 0x5d425e80b901ce) (w 0x9ec14e80ef04de 0x1db417c82cd1276 0x6b40e081c909fe 0x7bc0f5869b09de))))))) (q (q (q (q (q (q (w 0x1c1413886bd0472 0x229c2c441c9813e 0x72425f41ef81f2 0x6b425f41c989de) (w 0x1db227fc4ef0fee 0x13bc16282cd0aea 0x72427f86d68e3f 0x72604f87050e3e)) (q (w 0x108c09c89570e89 0xf74095848b0cce 0x1cdc19987f906ea 0x1da407784550a86) (w 0x1d12095c25504ee 0xcac333836303de 0x1a6c3bc80d901be 0x4ac36b826f069a))) (q (q (w 0x13bc0e684c5069a 0xc240e581cf098e 0xc1414e84dd0ea2 0x1c7c11c86bd0392) (w 0x1bba095c09f0e0a 0x1bbc4ae812b0242 0x20220e4c6bd0256 0x6fc26281c906e6)) (q (w 0xe3c277812b0dde 0x257435e412b8d7a 0x199c07089428393 0x1cdc0e486ef01f2) (w 0x94c204840f07d6 0x1af404f81eb03ca 0x4ac1b2834d08ba 0x17320e4c3630e8a)))) (q (q (q (w 0x6d44cf85c303f6 0x1424285852b0aaa 0x23342b587b50092 0xb3425487e71276) (w 0x12ac11c871d09c6 0x1d44263812b08ba 0x1af404f870509ba 0x73423f876c839b)) (q (w 0x11fc09541cd8256 0x73c3f4876c839f 0x4ac22e809f0e0a 0x73427784bf035a) (w 0x1bbc25d8388839b 0x7244048411039a 0x4ac35e838f06ca 0x72627789c68257))) (q (q (w 0x1eda072c12b01c9 0x4ae28187890a56 0x736072875b099e 0x140c2678353107d) (w 0x1da20e7c0e50eb6 0x24342e742538a82 0x1c74271843f0bf6 0xe8c072875b092a)) (q (w 0x9941fe83ff07da 0x125426584a5093e 0x25b439b80e50eb6 0x1d444b687370666) (w 0x23bc3b6436584a6 0x13bc4774373859a 0x12ee04483668823 0x24ec27fc8db0ddd))))) (q (q (q (q (w 0xc1416284110eda 0x27c382823906ca 0x213c27a89b286cb 0x73c281888d01ee) (w 0xb3c37789750cce 0x8e427182c9059a 0x1d6c265809f0e0a 0x15d20e7c2c501ca)) (q (w 0x73c3b6869b88ee 0x1db20e7c4ef058a 0x11542ad8577039a 0x73c182829d0ed2) (w 0x27c382823909da 0x94c3a883650e8a 0x7360138198813f 0xdca04fc09f13ad))) (q (q (w 0x12820e7c4ef058a 0x1da21b2c1fb03fe 0xdce277847f0d1e 0x25d2250c4ef125d) (w 0x434142471f858a 0x27e04f89de90a3 0x21561ac80fd10a9 0x1742430c0d30bcd)) (q (w 0xb142b748a78b7a 0xb3427f48ef89de 0x43c20b44ff858a 0x24e602d894e925f) (w 0x9f64b9827d038d 0x11bc208841f110e 0x252604f80e503d6 0x27c0d6851d1399)))) (q (q (q (w 0x25243a280e50eb6 0x151c42b87509293 0x1d6c269809f035a 0x25264a4876d01ca) (w 0x1d6a02dc05b06cd 0x1d424a7c0e509a6 0xd4c3a2425384a6 0x215c12949518846)) (q (w 0x1d6c4a7809f035a 0x25e40e3485781ca 0xd4c3a2846f12e6 0x94c2f8834d12a2) (w 0x1d6c04f81ad03d6 0x253e42b876d01ca 0x25242a683730851 0xdce4a788570eda))) (q (q (w 0x11bc208827d10fd 0x17c402d83530e8a 0x27c0d6838f03d6 0x215c3b680e50eb6) (w 0x1d6a02dc25306e6 0x27c0d680e50a3a 0x16c3b2853b0ea2 0x7ac210874483d7)) (q (w 0x72c02d87650aa6 0x214c3b641cb813e 0x16c29d876483d7 0x1d442bd81ea84a7) (w 0x3943ad81cb04a6 0x16c3b2809f035a 0x3e441f405b8d7a 0x3961a9809f8a06)))))) (q (q (q (q (q (w 0x1eca0e5c0cb122d 0x94e06581eb8666 0x9f64b385930b91 0x127a1b9c3530cdd) (w 0xb8446d45f18666 0x215e06587a490a7 0x4f243fc0770c89 0x13cc3e1494981c2)) (q (w 0x1541b3494f89ea 0x255e03287ec80ab 0x9a24b4c2e10635 0x7ec2e84973853a) (w 0x4a43f687b904d2 0x95438e84e300ca 0x129447f849e92eb 0x32c19987a491ff))) (q (q (w 0x11c420f848a8f4b 0x40a4c9c44f12f3 0x3e44b3499f84b2 0x193624a864d080e) (w 0x23823e8c1170fa1 0x244420449678592 0x142429349c7876e 0x151436b49cd8772)) (q (w 0x1bbc17a869a93a7 0x1a6e277877b01f2 0x275e07980f70b2d 0x140c3ad81bf103d) (w 0x207e35e84ef0a4e 0x10243ad834d0391 0x15541f8884513bf 0x64c13649e58d7a)))) (q (q (q (w 0x138c3e18913018e 0x207c4e383e10e3a 0xb1417f85450dae 0x199c4f282c9059e) (w 0x1d420c9c2cd0dde 0x1f0c3ad84f31362 0x149c0ff85030a12 0x1c7427184ef0a52)) (q (w 0xa844e9481f8d7a 0x279c1f087c293cf 0x64c185881f138e 0xb3c38e84e313ca) (w 0x64e16686ef0592 0x131c26783890eb5 0xb3437781930713 0x64e35e89dd0eca))) (q (q (w 0x1db4477c57711dd 0x140c4ef41938326 0x1e3c2b5877d0dde 0x1cda4e3c6670d7a) (w 0x1a6e3b685430d36 0x64e3338193138e 0x3bc07c87d50ddd 0x1c142a187370ef6)) (q (w 0x1da43338193138f 0xd344e887508327 0x140c3ad81c91362 0x1ec05583dd0a4e) (w 0x51c04485e700e6 0x5ec0ba81790c8a 0x48435e805b09de 0x199c208876d08e2))))) (q (q (q (q (w 0x13dc4f181c88c8b 0x207c281837d0eb6 0x1da435e85290a4e 0x207e27185d70c32) (w 0xb1420884ff0ed9 0x17d41ce84f689ff 0x6fc3ad8503111a 0x186440f84ff035a)) (q (w 0x191418589e70bae 0xb3c3b486bd09c6 0x1bbc208876d0592 0x27743b282c5039e) (w 0x27741c48764873b 0x1bbc1ce83898d7a 0xaec18a439d839e 0x1604208c05b062b))) (q (q (w 0x1da4162839d0e0a 0x1fe428f89b8873b 0x1db41a6877d0ad6 0x1cdc45f841d0ea2) (w 0x48423886d70a82 0x1d9418285450a86 0x142c2e844ff93ba 0x9dc343856b0fda)) (q (w 0x9543a880cb0eda 0x150439b868f053e 0x15142a184710dae 0x138c277830513ce) (w 0x13fc37786670e3a 0x10f414e855a89ff 0x1df440e83fb04d2 0x1db436b87370196)))) (q (q (q (w 0x160425089d50a86 0x1d141ce84ff0e0a 0x1da433384ed0326 0x3dc4d984b28327) (w 0x140c42287af0a56 0xf0449087c289ff 0x26c41a687510812 0x279427f875b0392)) (q (w 0x1c7427184ef0592 0xe2413886670d7a 0x23bc3b682cd0dde 0x1df427f89de8c8b) (w 0x1bbc1c484e3119a 0x1a6c33386bd0f1e 0x199c11e823b0c8a 0x13fe3b48667138e))) (q (q (w 0x1bbc322c1210505 0x1d420e7c2c5039e 0x1d6c3e189b112d6 0x155428185090a42) (w 0x15a42b588cd0a56 0x1af438e84e309de 0xe261c4823b047a 0x6d2250c5770941)) (q (w 0x1bbc254878d0092 0x140c2e685c30712 0x138c2b4856b119a 0x1db40e7823b047a) (w 0xb1420841cf8942 0x7dc3e143898b02 0x155c1348509073e 0x15ac1fe83fb0aaa))))))))) (q (q (q (q (q (q (q (q (w 0xe243be8569103a 0x1b5c39b80cb117a 0x73c38289d50a86 0x13fc3a284a10eda) (w 0x199c38e84e30326 0x8f418241938ed2 0x149c0fc8522839f 0x14864ee89c889ff)) (q (w 0x10fa34dc0cb13a5 0x11842edc5db0bfe 0x64c38e84e30f1f 0x23be277868e917b) (w 0x1ecc3c9839f1179 0x1db422f86670d36 0x64c22e876911de 0x23be1988370917b))) (q (q (w 0x22f63b488bd1385 0xe7418083890e09 0xc0c42b43898ed2 0xe6c1d1839f0a52) (w 0x8f411d85d4873b 0x173c28489cd11c2 0xe7421f85fb0c02 0x64c21a871d09c6)) (q (w 0x199c2a286d70d36 0xe643e1439d8ed2 0xa7c2858509103e 0x9a42b389e70606) (w 0xfec1ff85350a5a 0x138c2a286d7073a 0x1a6c0c984350e3a 0x1da4250876d0712)))) (q (q (q (w 0x16044b443898cce 0x1da402d83890e0a 0xee41f085ee8713 0x10743a8834d13a2) (w 0x1b5c14f85d50a82 0xc244f3823b0a8a 0x1c7427187c7060e 0x3bc0c9843508ba)) (q (w 0x199c3b4869b025e 0x160417084108327 0x1d141c481930e0a 0x1e1a0c9c769117a) (w 0xac4f38509118a 0x206c13485670092 0x14b436b827504ee 0xfec1ff85450a6a))) (q (q (w 0x138c1668885073a 0x12843b6869b0e3a 0x199c3b488bd0e8a 0x1d421c4c1930dde) (w 0x156c2a0843d1016 0xe7638285810576 0x1da434d84ed0712 0xa7c4ba43898cce)) (q (w 0xc2445785450dae 0x4bc09a82cd060e 0x199c377876d0d36 0x1a6c0c98389073a) (w 0x1d14250866709da 0x1da44e18769117a 0x64e4ee876509b6 0x170a147c28f0289))))) (q (q (q (q (w 0xe6c29443898b9a 0xee41de8370873b 0x128609088708823 0x142c1c4c3890369) (w 0xb3c16485d48ccf 0x1d9642c87888d37 0x14ac0d688890f11 0x140c4a887b7096e)) (q (w 0x72435e47c38326 0xe3c40487c30eb6 0x218409e41c98806 0x7260c981c910ca) (w 0x137403781ab03a1 0x1d6c35e81c5061e 0x64c02d81e50f86 0x7244ed800d13aa))) (q (q (w 0x16e0c9810d0326 0x5f42e883e31331 0x24ec18489e7053e 0x200c166812509c6) (w 0x6ae4ea86d70326 0x6d42e885570f11 0x170c0d5823b047a 0x161c2c5858d0b66)) (q (w 0x200c166871d09c6 0x1eca0d5c9d50dae 0x1cdc0d580cd066a 0x3ec07e8193084a) (w 0x1b5c12a82cd04ee 0x34c41341ab93aa 0x7260c9829d08aa 0x2fc11f887f0275)))) (q (q (q (w 0x3bc0c986b11276 0x79612a82cd04ee 0x17ec29b8555087d 0x1ecc2c3849b073e) (w 0x2fc34387b90f26 0x150403789770ea2 0xfac22a802d0bce 0xa744b681c90e6e)) (q (w 0x64c38e81ab03ca 0x3ec07e80ef0ed2 0x1b5c12a82cd04ee 0x16c37786bd13aa) (w 0x241c0c9402d8e0a 0x64e333856a80b7 0xb6016805b0e89 0x24da02dc3bf0701))) (q (q (w 0x13b40d5c58108aa 0x12da016c02d0ed2 0x9ea0e4c27f035a 0x11dc34741e5835a) (w 0x1db43b484ef061f 0x11540c2402d805a 0x7d4133438f8aee 0xb6290802c89c7)) (q (w 0x2114276c52b0965 0x3f42c644ef8a06 0x179e0d888548a43 0x8c6118800b0b55) (w 0x1292333c1ff0a51 0x1fc4405853104ca 0x1af6066858c84cb 0x1b5e1e183b90a4d)))))) (q (q (q (q (q (w 0x22fa377c17b1031 0x15dc2b8470588ee 0x165c1ac840c8e3b 0x10c429b473793ae) (w 0x10d4301843e8e8b 0xc84206840913ae 0xfac1fd83fd073e 0xdfe1bf843e8ea3)) (q (w 0x1b0415f84550069 0xd60f580bf0932 0x1d6e37987d50e11 0x1d442fd83bd0b9d) (w 0xff41cf8435087e 0x1a823a8c3eb07f6 0x1db62c0876988aa 0x14da3d9c2cd0acd))) (q (q (w 0x152435b47c38bf2 0xdac0984035806a 0x1f561f583fd081a 0x202e1c083550b2d) (w 0x1b1436d87050db9 0xa8c0f085de903f 0x275c1a783808bbf 0x65413648558646)) (q (w 0x10c402d48598542 0x164c34d85690ad6 0x10c43e3856880b7 0x3bc1cf86bb10aa) (w 0x20723e3c0f90d56 0xac40d826d05fe 0x1b0c1b581350f8e 0xfec1fe86ad0f56)))) (q (q (q (w 0xfac20486a90196 0x1dec07c86ab01de 0x169c1f447c7806a 0x2542c084930762) (w 0x60436084290576 0x100c1fa858b0b6a 0x3cc21e86af024a 0x4d419a82fb01ee)) (q (w 0x1dec20487c706d6 0x1aa406583fb07fa 0x1f1e2a6803507d6 0x1aac3d5878f0d85) (w 0x1abc3ea80ef01f2 0xfec1fe839f0d76 0x32c3e3843507d6 0x19aa01ac0350d52))) (q (q (w 0x1f1e329878f8a8a 0x26d240ec7050ca9 0x16a42ac335069e 0x222c3e7405b8b2e) (w 0x714261486189de 0x13ac2748536838b 0xefc2aa838090cb 0x176a43fc56b0ad2)) (q (w 0x15a42b58555077e 0x21544de84b49113 0x3141f58333065e 0x22f6285856a9117) (w 0x1d5a45fc08900b9 0x173a462c6e90e0a 0xe7c21f85fb069e 0x25461d184f6926f))))) (q (q (q (q (w 0x17da1bfc37b06fd 0x21a146c431051a 0xd5442a4087843e 0xe8c1ce421f865e) (w 0xe7636b842d0bb6 0x1c2a42ac18f0501 0x243a4b4c5770b02 0x3ec05a490f89e2)) (q (w 0x25b607d840c92d7 0x61c29b82910bed 0xa4612a87f7096e 0x17de465842d087d) (w 0x16ac1de80ff0819 0xfac003800b0702 0x2e06280cd01ae 0x21e207fc5130d1d))) (q (q (w 0x7c1bc45ab81f6 0xb7601682dc90f3 0xb6a0f8c02d03e1 0xb43fd42db805a) (w 0xab601682ac8ff7 0xbb2158c02d0561 0xb444c42ed805a 0x227e016889e9133)) (q (w 0x224a451c02d1145 0xb40094893805a 0x1fae01687ea8027 0x6a00bc02d002d) (w 0xb4128401b805a 0xf2601683c884a3 0x21ea188c02d0621 0xb44b8487b805a)))) (q (q (q (w 0x90e016824292e3 0x8224bac02d1351 0xb40dd4209805a 0x35c05785a8805b) (w 0x25de08286208377 0x169443a80af019d 0x169601480d70702 0x18ea1e4c57d0791)) (q (w 0x47413f49a98026 0x270e16585d4936b 0xc5a4e3c86f0c4d 0x259446b49c98566) (w 0x207640e866c92cb 0x18a24e6c01b0c41 0x2746009801b002e 0x27224e9c0350ca1))) (q (q (w 0x1c244e4c57d05d2 0x1b740ef866c93ab 0x25f612a897c93b7 0xd3441849dd800e) (w 0x6c00b89a89063 0xc7412482dc9353 0x32c36d49df862e 0x186030837693c7)) (q (w 0xc5a1e4c45d0791 0x5431049e585d2 0x1dcc1e480190022 0x540c789c68793) (w 0x12da4e3c0190022 0x26f40c181af0a0e 0xf261e48708937b 0x279e1bd837d08c9))))))) (q (q (q (q (q (q (w 0xc4a4f4c3f50ed9 0x18424f5c2db0486 0xc6a4f6c0130036 0xaac16ec2dd0486) (w 0x27be2bc89df0572 0x15e62bc82bb13c9 0xa6412149e58792 0x11543f0831702ba)) (q (w 0x25a435380bf0576 0xc5c16c82428533 0x90c39447e1863a 0x1ca63f082ab113e) (w 0x2794361829907f5 0x7c24f2c3c907d6 0xbdc2b849f185ee 0x2fc22a818b0ff6))) (q (q (w 0x1c2c3c9867d08ba 0xf264f283c912d2 0x279636280cb0ca9 0xfa4eec3eb13b9) (w 0x258c0f849f380f6 0xfe424c88a492c7 0x15243aa49f587d6 0x17c4c349f593ea)) (q (w 0x152445249f78272 0x4c00b89cc93f3 0x26dc0fa8304939b 0x6bc0c149fb84ce) (w 0xa842fc85d10a6e 0xa4413989fb053e 0xf0c20688a50932 0x16341f588d7077a)))) (q (q (q (w 0x183412a89e70b26 0x12b625681b48523 0x101c13b82790596 0xc2c38d817c8bf3) (w 0x99c4db81f503fa 0xa842ea49fd84aa 0x23cc4fe89ff853e 0x14dc45284990306)) (q (w 0x164c2db8291086e 0x27744be82550b1a 0x1bcc36d80cb018a 0xfec1fc80290066) (w 0xa461f583c913ea 0x6e431082ad0ef1 0x2154140811d022e 0x19aa500c2f50f56))) (q (q (w 0x1b6c1fd80cb1142 0xfac148877313ea 0x1f0a4fac5450523 0x16ac20685f9058e) (w 0x33c4ca80050166 0xd5420645f981ae 0x125425247c381fa 0x24a617b89289407)) (q (w 0x123a502c2f70569 0x15dc35043a98752 0x153420183f508aa 0x32c3304a0788ba) (w 0x276a505c6d11413 0xa441f589f5140e 0x264617b8990940f 0xfe4506c541101d))))) (q (q (q (q (w 0x1fea507c29107d6 0x11542bb818b140a 0xfec05f868b0d22 0x211a345c29107d6) (w 0xb041a686cb005a 0x26540c5840d055e 0x15dc33a80bf08aa 0x261c11f8068805b)) (q (w 0x14042b942af8dae 0x148c11d850e908f 0xa4401686a8930f 0xfec1fc80290066) (w 0xb650783eb13ea 0x27f414f82a10ba1 0x235c21b8537137a 0x18344f3858d055e))) (q (q (w 0x16cc2cd825513ba 0xfac4be85930b0e 0x126401682af818a 0xa40198a0f0d16) (w 0xfac1e483fb07f2 0xaba016ca07024a 0xb437a86dd0fe2 0xfe40148a07024a)) (q (w 0xf241f5803307f6 0x1fec0c5402d93ea 0xb43828290855f 0x1d40a386228793) (w 0x262c08681390412 0x276c1fd80bf08aa 0xb41e486c30d4e 0x11741f5829113ea)))) (q (q (q (w 0xa462a28a00805b 0x183c39b89870739 0x119438486070c1a 0xe6c1d1866b1392) (w 0x324061842d0bb6 0xef42ed839f07fa 0xfac379866b106e 0x1514019802d085a)) (q (w 0x4942a288aa8793 0x15144ea44378792 0xff443c85f88b67 0x18242d185c70b66) (w 0xe6c1cf86050c0e 0x10b41f588d708ca 0x10dc0928033005a 0x37c4fb44378792))) (q (q (w 0x10dc1de883d01de 0x151436043c98792 0xa461e48291086f 0xb721e4c23f0739) (w 0x15f44ef82a9056e 0xade04680a28553 0x1b4c43a80ef1251 0xb762bb83eb01fe)) (q (w 0x216a157c577055d 0x168e15780bf0a82 0x10f422e86db05ba 0xa461488675005a) (w 0xb761a6897b0d95 0x16342d5828f12d5 0x277413583fd0056 0x16c41f5897d04aa)))))) (q (q (q (q (q (w 0x9464e38250851f 0x1fc2d8c14903e1 0x16ce3fd816102ba 0xe7c306800707f9) (w 0x171e21688d708ca 0xdfc301828f0bf9 0xfac4be842d0b8e 0x2640fb82a2851f)) (q (w 0x17842dc818104ae 0x180c09a826b04da 0xdfc011802b004a 0x171c1fe83b9078a) (w 0xfac06587510002 0x19aa012c291005a 0x6dc1114099903a 0xbfc15085c10b22))) (q (q (w 0x17ec12b84b10606 0x9b41de83c50786 0x10fc09a826b0c5e 0x8c01580010bb6) (w 0xff40128751073e 0xfac04c80cb092e 0x6148802d085a 0x1aac012c2a90dbd)) (q (w 0x26600088a10cf2 0xde41b880470b8d 0x254429143c58822 0x17fc1e1823d0c2a) (w 0xccc21f85db073a 0x1baa2f0c42d073e 0x2fc1a982af01fe 0xf742f083fd06e2)))) (q (q (q (w 0x19e43798577091e 0x35c21e845d07d6 0xb40008099024a 0x1aaa000c0011142) (w 0x9204cc6c10e0a 0x12b429b40258cf2 0xcc147802c895b 0x6148800104e2)) (q (w 0xa3e17882eb03e1 0x4148c5450ee5 0xe6c1cf83c485d7 0xfac395842d1216) (w 0xb400082eb0dba 0x17e62a0870e8bc3 0x17841dc872b078a 0x43b982eb0dba))) (q (q (w 0x1bca000c3eb005a 0x3340dd402d9402 0x126c14685368377 0x9ac13486870b2e) (w 0x12c0dd428d87fa 0xfac1dcc40905d7 0x17860a38208878b 0xb64e985450059)) (q (w 0x1b2a2fdc5450de5 0x3bc20487a9037e 0xfac01686c50ef6 0x1f1a016c9d30002) (w 0xb6000802d0d26 0x1d403781470c75 0x17f633a81390412 0xfe42ffc54513f1))))) (q (q (q (q (w 0x1504406460787d6 0x1b6c1f583f90c1f 0x17c43b46078c0e 0x250c4fc81390c92) (w 0x151406f80ef086e 0xb6000802d0ef6 0x3bc23b89290b45 0x19d436d85770ef6)) (q (w 0x4303843d005a 0x168e15089be805b 0x102402580cb0375 0xb4000877b07d6) (w 0xa342a086608c0f 0x185633583fb092e 0x15dc2a684030d41 0x10f41fa86f308ee))) (q (q (w 0x1d7a317c3eb07f6 0xd4c345c8a512f6 0x1c141f583fd069a 0x18bc1f5840913a6) (w 0xaba303c0010c0e 0x15dc317c4551252 0x193c07780bf0cd6 0x181c349877b08ee)) (q (w 0x95407d86150002 0x102402586070d26 0xb400083eb0ef6 0x58422980168c0f) (w 0x7c43f582030126 0xac40a4814b0632 0x24a40ba857307b2 0x15f423b82e90f92)))) (q (q (q (w 0xaa2049c6710d5a 0xaba101c5790d46 0x11dc154c45501fe 0x80c33e87090e02) (w 0x3bc049840906a6 0x41f580bf0ef6 0xb8c124831a8127 0x94436042038afa)) (q (w 0x2132128c6ad0d56 0x224c10187090a82 0x943bd80ef0fbe 0x1e1a012c3eb04a2) (w 0xff401581fb051a 0x3ec3dc826907f6 0x9412a897d0ef6 0xb400083eb0126))) (q (q (w 0x96303812501ae 0x18ba049c12505d5 0x1b04101c57708ee 0x26440f842518ce2) (w 0x25fc16587f685c7 0x20a417142e98a1e 0x122424382090292 0x249432480770276)) (q (w 0x273209dc4770d46 0xbae1f282e387ce 0x8240a589250c92 0x82623b86a3091e) (w 0x1114229867b1399 0x1d7c174813b0412 0x4ee0778353069e 0x6d42ea82c70fed)))))))) (q (q (q (q (q (q (q (w 0xc1c492817c8413 0x62c2b8829d058a 0xd4c1a782e908ee 0x187c09d857708aa) (w 0x3342c585b5000e 0x31409280d70096 0x24c05f80ef04a2 0x943bd83eb0812)) (q (w 0x24e303802d0002 0x1bca09dc01713d9 0x150446242518d16 0xd341a9833304a2) (w 0x102404c83eb07fa 0x2661f580930002 0x94601582a10f0d 0x3ec3dc8269051a))) (q (q (w 0xfec1fe809904aa 0x1dec204804b0126 0x181c09280d7004a 0x9600083eb005a) (w 0x1d82016c2d903e1 0x1e9c141409386a6 0x1a4c37a877b01de 0x1c2c01280010cda)) (q (w 0x15243874099804a 0x192c02f83e306f2 0x3bc06f89430272 0x26400086dd0ef6) (w 0x227a04cc0250d86 0x1e1a146c7e1111e 0xff401581fb0666 0x25f407d87b904d2)))) (q (q (q (w 0xa6414686f504aa 0x1dec077877312d2 0x41f5870b0132 0x94353872b0d86) (w 0x3bc4ae80928133 0x102434986f50d86 0x94000877b07d6 0xa42049c0250cda)) (q (w 0x8ec184428d804a 0x168c10482918596 0xe0421885370306 0x5f4034837907c2) (w 0x17e41fc8255124a 0xd4c1a782e90ee6 0x187c2c98093024a 0x170c2da859d000e))) (q (q (w 0x102402580cd0b16 0x404c877b07d6 0xa3436e80c50e56 0x24c09283c5004a) (w 0x9414686dd0ef6 0x15043b940018002 0x9400083fd0e1e 0x8640da400187d6)) (q (w 0x24e19a8374804b 0x1c2204cc4370d51 0x6fc14042098a8a 0xa660a489ea851b) (w 0x93c04142d982ba 0xb640ac8313075e 0x68c041c29905b6 0xacc137818d033a))))) (q (q (q (q (w 0xa6610480bf031b 0x151416cc9170ea9 0x1a8a174c54907d6 0xa64174431b8a8a) (w 0x27a436d42998132 0x153420182990d8e 0xb4c256429988ba 0xba613b82790ac2)) (q (w 0x1d6a1a7c6930f1d 0xa642a2877b01de 0x1ca21a7c299069e 0x19d436d83c58b02) (w 0x194c34986c50d8e 0xa6604c8299069e 0xa6404c80df0319 0xa660378944831b))) (q (q (w 0x8221a7c1050bc1 0x92416d418d831a 0x2262104c317063a 0x82415c82ab0486) (w 0x1b6c155c5810487 0x2640c686750d8e 0xb616f802c8133 0xcec1fc823d0739)) (q (w 0x170c2e9858b0b9a 0x87412d804d036a 0x268c13b827b095e 0xdd20c6c3eb081a) (w 0x7e19a83fd003e 0x270215cc455069d 0xe6c2ed4317866a 0x10c61fc8371063b)))) (q (q (q (w 0xcec1fe83e110f1 0x6d42e185d30b16 0x15541df84af043a 0x1ed407d856b0952) (w 0xfac204804b059a 0x165a19dc0010ef6 0x1d7a1dfc0c30192 0x12b64ae84a98a8a)) (q (w 0xc2a257c5450ea9 0x4b40fd850f83ea 0xe6c46583790332 0x161c1fc83810b76) (w 0xd5410f84af077e 0x117c1f580c30192 0x1e3c2a4832308c2 0x1e3c3ea80990002))) (q (q (w 0x97a2b9c3eb081a 0x157c29b83070516 0x1e6c24a85c30ac6 0x49c25784a90c9a) (w 0x97e079840707d6 0xff4254c321062d 0x1e3c07980f704be 0x3bc2fd854912ba)) (q (w 0x10dc04c83eb0ae6 0x97e000846108be 0xc9c230845f0319 0x63600082cd0b56) (w 0x10c2257c39b06e1 0x118422f83eb062e 0x101c16685ab064e 0x2640c6800101fa)))))) (q (q (q (q (q (w 0x142c2b3425f84be 0x4e408685fa864f 0x176c1cd837900be 0xdd2218c12501ae) (w 0x158e1aa840d0086 0x118422f83f70861 0x185a218c25f0002 0x103429b83690abe)) (q (w 0x168406780af0166 0x17bc2e785a50306 0x118422f832f0666 0xa412f812501ae) (w 0xfac000843107f2 0x33e1f186348167 0xfac05985ff07f9 0xff2059c25f01be))) (q (q (w 0xfac18b801f132a 0x26400082cd0b56 0x60e0c6840701fa 0x97c09280d70166) (w 0x404c845f08c2 0x3bc25685fa8167 0xfac204877b06a6 0x97e0c384b4831b)) (q (w 0xcec059818d086d 0xfac05984090646 0x4342fe40b38132 0x17da0c6c6c50d52) (w 0x25ec11e86d10332 0xdc41a686cb073a 0x161c30183dd0b76 0x30c06483bf0916)))) (q (q (q (w 0x158c0c686530852 0x1b242a6840307ea 0x2cc22e86c50d52 0xfe421e83fd017e) (w 0x21020c6c3eb0132 0x1d431d80ad043e 0x4e44c5863300be 0x117c36480bf1286)) (q (w 0x1aa400086c5021a 0x26c2056c18d0166 0x1e4a218c97b0a36 0x1b2419780ad0bb6) (w 0x2cc000846108be 0x275c20640ad831a 0xcbc406838105ba 0x194c36483eb066a))) (q (q (w 0x117c230818d015a 0x2cc00086a90d8a 0xb142958568815b 0x1b44013827f094a) (w 0x1b2c16e8981037e 0x2cc36286a90d92 0xff4204804b01de 0x4056877b07d6)) (q (w 0x1404262418d824a 0xe6c0df89131342 0xd3436483790d96 0xefc301837f0812) (w 0x63432980c90252 0x1aa436483fd07f2 0x102402580b30d8a 0x4056877b07d6))))) (q (q (q (q (w 0x63416e880c831b 0xfac36280ad0812 0x60a056c0b30d52 0x2b419d845f08c2) (w 0x404c80b30d92 0xde402f892c8133 0xff405f800b0736 0x117c04c83eb0ac6)) (q (w 0x195a056c1250002 0xde403485810792 0xe6c2ce848d0cd6 0x314066800b0b16) (w 0x125c2b183fd0196 0x117c22e809907d6 0x100c214843d0002 0x1b7a059c3f50a9a))) (q (q (w 0xe7411f81838556 0x1bcc1bc859d00d2 0x314066839b0b16 0xfac2b183fd0016) (w 0x49406b845f0132 0x405980ad0cf2 0xde2056c3eb07f2 0x158c005839b0826)) (q (w 0x4341fe83f9017e 0x2b401a89d30d56 0x422f809907d6 0xa3c2c781f0815b) (w 0x6361cf85da8167 0xc84000846108be 0x72216ec0ad04ff 0x10c44d541c9858a)))) (q (q (q (w 0x21f41f188c30c82 0x87c02f840d06ee 0x3144a980071286 0x15741f58793017e) (w 0x49419080990002 0xcbc19a810d045e 0x117419783810666 0x118405682dd0642)) (q (w 0x60a117c00108be 0x1ec06741838cf2 0x1d40d28377007e 0x10420686270086) (w 0xfac18b821f101e 0xc84196846108be 0x26415c80c5015a 0xb743c980bf08ba))) (q (q (w 0x8bc33c80010de6 0x33e2858524807f 0x103424580430d2d 0x100c1fa821f0852) (w 0x2c190854d07d6 0x115406280ad08be 0xfac0ef87930cd6 0x1174000803f05ba)) (q (w 0x26c4331400b8132 0x282c29185010a06 0x2c19c83990742 0x405682610f26) (w 0xfac04c82dd03be 0xbc4493400b807e 0x8be34284bf0a36 0x2c32a818d03bd))))))) (q (q (q (q (q (q (w 0x117c04c83eb007e 0x2b4190800108c2 0x2343fd81608017 0xf8c318807100f6) (w 0x1844021837707ba 0xc5c10f8041081a 0x2fc06284550572 0x274c360827f07f6)) (q (w 0x2b4190800b0ce2 0xfac22e845f08c2 0x1d7a005c0990002 0x6fc0c78701078a) (w 0x33402585a8807f 0xff420480cb018a 0x2641f584970ef6 0x175c33f40ad8016))) (q (q (w 0x24042d482a104b2 0x222449b82cf0aaa 0x12c1cf832107d6 0xd4c1998335119a) (w 0xfc2aa88d8831b 0x14a201fc321126e 0xbfc180826d03fa 0x634079813500b6)) (q (w 0xcd41b4836b1112 0xe7c1fb83210002 0x1dec1f584090096 0xfa02dc0990016) (w 0xfac20480ef06a6 0x17342f182d4807f 0x1dec02d803e831b 0xfe056800b0002)))) (q (q (q (w 0x1bcc056805b0305 0xee43bd403f807e 0xfac1fd81df0016 0xff201fc099007e) (w 0xd404c805b0376 0x1dec1f584090096 0x81202dc00b007e 0x160444780ad913e)) (q (w 0x16c35686c10622 0x1dec07786ab0ce2 0x16e21e800b007e 0x26402d81bb07f5) (w 0xfac204804b006a 0x2e005803f0ef6 0x26fa01ac1fb0335 0x196429b81871372))) (q (q (w 0x8642b082d10b9a 0x9e413b85c30b96 0xfac203835305d2 0x1184138803304aa) (w 0xc5c2578380807f 0x103400f80fb0b2e 0xcc1f5897d007e 0x117c04c800b04e2)) (q (w 0x129a00fc00108c2 0x17440c384f5032a 0x155416982d10a6e 0xcc12a85db10fe) (w 0x27642b5403f84e2 0x7dc271405b8fee 0xb4404385d10136 0xde4034805b05a6))))) (q (q (q (q (w 0x5fc01f839b074a 0x167c2db859b0b86 0x27742c685870b16 0xcec12a83fd019a) (w 0x1e8400083531376 0x1dec07d83eb12fa 0x2c13880330132 0xc5c2cb825e807f)) (q (w 0xd4c01f83350666 0x25f412a80011376 0x1e84138803307d6 0x2c04c877b01f6) (w 0x7e00f800b0d26 0x422f8461062d 0x9c4019897d07f2 0xfac00f83fb018a))) (q (q (w 0x1e8201fc0990016 0xfe41fd803f1116 0xfac4be8255003e 0x26400082710066) (w 0x12cc3ac40018016 0x13a427381ad037e 0x7e2f8874e8017 0x13943db875912f6)) (q (w 0x435d84e909ce 0x21e2a4874e807f 0x21a04cc0010666 0x436a809911be) (w 0xfc4188284810f 0x14dc12a86ed0016 0x21c27483eb09d6 0x1c92000c0010d76)))) (q (q (q (w 0x1d7201fc11d022e 0x23f415340878eea 0x26e10381768133 0xacc3bc83c70105) (w 0xf941f386808107 0x60e000879482ff 0xa6409c80750e49 0x61e15f88668273)) (q (w 0x60a0ddc22702f1 0xab44b141838a7e 0x1d4037862083bf 0x87e0828612840b) (w 0x9da12fc80f07f9 0x140c3db427f919e 0xa9e02f81308533 0xae628381af0965))) (q (q (w 0xb5622284530035 0x1b6429c81830db5 0x1fea0c1c0010306 0x5ec3c542dd8466) (w 0xc0622a848c85d3 0x26a218bc5110d1d 0x1dba19dc44308a2 0x8ec06743a18002)) (q (w 0xe960318130819f 0x34c10243b981ee 0xf1e213813f1282 0x1f941e3810b12ed) (w 0xfac16c43c7884e 0xe841e3866b0196 0xd3c09c42d98306 0x144440443c78d3e)))))) (q (q (q (q (w 0x5e410385748793 0x121c242834e840f 0x19a434f813d0272 0xb6209cc0bf0196) (w 0x71a16cc3a10a76 0x71e0eb81d5044a 0x75e08b811d0c41 0x163a112c49b07f9)) (q (w 0x5ec415434f85de 0x1a041f386470743 0x124c24683b108d6 0x10c21fbc1250852) (w 0x154a204c1bf130a 0x94c0c1440d89be 0x104e49a813e84a7 0xff221bc1b1135d))) (q (q (w 0xccc1f5810d0272 0x433481830002 0x9540778276890f 0x60c252c2cd0937) (w 0x60c2c087070272 0x416c85770ee2 0x1bc419983eb07fa 0x1e2209cc001090e)) (q (w 0x12dc29581ad0e3e 0x121e28183530f6e 0xb64256c5410ea5 0x176a09cc1390002) (w 0x12d61fe83fb065e 0x162c2e182cd00b5 0x1dec07d80fd019a 0x16e1f587750306)))) (q (q (q (w 0x9a413582a10335 0x144604681f089c7 0x32c13482511035 0x118422f84b484a3) (w 0x1c8c1f585770ee2 0x4e400082d90196 0x8f418545378306 0xfac12883fc8abf)) (q (w 0x1c1c12981830196 0x3cc39182d90b02 0x3ce000813901ee 0x14bc20488450eb9) (w 0x3bc07c86f101e6 0x1dc412987530ef6 0x4e429b82d90aee 0x4341e340f38002))) (q (w 0x171a09cc45508ba 0x60c1f587f106fe 0x180c45d80010e46 0x1bc412a87c3000e) (w 0x60c1f580bf0272 0x4334872305b2 0x783d6 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,66527433515093),(3,337588190077174852147613346035342806024214),(4,1067478470777864340),(5,824251651749404776),(9,119860593524869),(11,119860593524871),(13,119860593524883),(14,657604719426961424),(15,8412201745202163761237),(18,1324114369768120326),(22,869299743725289634),(24,103366240837765),(25,1491011),(26,1315106070867517444),(31,1116993323036344440),(42,126457663250575),(45,2576123539604900380193347571474453),(48,468418346409402375),(56,936832844864536709),(65,869294245227544724),(67,9150620954451239428178),(73,468421095188398085),(76,7121294493398921978018),(77,1076486769678467226),(79,38387232159450402956697625),(86,633901772789642008872724218000),(89,8191178623127905386646),(103,572016533283807279),(106,972895729159970963),(107,548888),(113,117108257128581),(114,4685941425714160394265),(121,77682634256467102534393941),(127,1148557008704356527),(129,25994340335139282386731012),(149,572014334193623102),(157,119860593524904),(161,216060074876946),(166,122060556427411),(191,1117012568382251128),(193,57180443811892),(194,140754602918104),(195,139100368961689),(196,213861857525859),(197,1153060607593250964),(198,32038895686787773938122796),(201,2576128493783167311773546565656582),(204,1315079681447600132),(205,1315106069726666756),(211,12148121733),(212,139654017630414),(213,16980476097),(217,1324087980348203014),(218,1324114368627269638),(219,1324114369164140550),(221,999896435800588430),(226,1044962120432017543),(227,70126183859670450447646854),(228,55313890766044538136477759),(229,454910297111961625),(230,1315079681447600149),(231,35738289143853),(235,138550747259012),(239,1148517422460141730),(240,1806001728584532012),(242,91813382119446),(245,55531176370196),(247,391851654649405465),(248,102266259734690),(257,1148557004073255060),(258,1135000025098764425),(259,1148544363716395158),(260,1153027620096778402),(262,936844941103079560),(267,3837386668333064380454),(269,30239925592079),(271,8412404431376664789092),(274,3726688205987186515988),(276,62871780360216891752513671),(277,139654017433777),(279,628943666177906489928633860246),(280,1744450652739608897723787269685252),(289,1153060605781156002),(296,16617074122983433899005190939286323206),(297,468429892422901785),(303,8412534999478484516884),(306,31435797966661147397955637),(318,2109625644049131934423140899274756),(319,32644834507263269224767510),(326,127006345191593),(327,105015642783906),(328,35737819275296),(331,9298023808193998979227),(332,572014334193713239),(333,12752224443),(338,3910984495093021786156),(339,75318224404500),(340,9408979015306088562836),(341,139101174309026),(342,103915996954786),(343,9408979009255553384596),(344,106115557081250),(346,17181958334),(347,792729751416569992),(348,468430992672481327),(362,14832746643),(363,14757962747159199006766),(364,1135000021809946709),(365,106115691282594),(366,1139542110183596194),(369,1135026966892232849),(371,468429892288561160),(372,35735805804561),(373,138553096544401),(374,1148522920622260386),(384,140754468716760),(390,140752388268240),(391,17114833134),(392,1139516820879065233),(394,1153060605781328048),(395,1148557008704356559),(397,1482915),(398,3911128627875230105666),(399,80273342496835),(403,69827176153135),(404,887298196832829572),(405,896305396087570564),(411,468429891281420293),(413,1139532215585505332),(415,11953940565911115702276),(418,125358554316997),(419,116561924366468),(420,990910679573037204),(421,125358554259588),(423,140202632241302),(429,12027736550504854511622),(434,468429893160902701),(435,126457663250566),(441,69825901404247),(447,23354646607),(448,15053020595190753755202),(450,923326993851793540),(452,32040297616812779986280454),(453,932334193106534532),(455,17114833112),(456,986377388634980484),(457,7896134314484615553175),(458,119860593524899),(462,3911178170220715458608),(464,35738154639377),(466,13745371906055),(468,1153051811634708685),(472,140752254075087),(476,47830433693703),(477,468430992672694351),(479,15089819494548301324294),(480,8523538511),(482,1139516820879122594),(484,9408915964910768808070),(489,468429893161099300),(507,5192910943293129417244094654545945),(516,9371986446864738492566),(518,1153058409308422313),(520,57180980633668),(521,7969682573055865962564),(536,9371986446864738533545),(538,52232909922324),(539,17614360195764928077432756408097587204),(548,16980336855),(572,14429888659),(574,1148536666665377990),(579,6752197451546652106839),(587,5704802357),(589,83017289097269),(592,122060220833975),(594,680113367083835445),(596,32039855016569794759639046),(598,139104864895076),(599,468425493705179204),(602,32039855016571994387267604),(604,131407277514886),(605,1035941177348726927),(625,88255274473445787856699396),(630,554003234286264358),(631,572014334193680422),(635,1639370194458083372),(639,60480119504941),(647,292766964148117536),(648,837764099563724943),(651,139654017630382),(652,139654017433774),(653,139654017376430),(654,56631627538470),(656,119989097627488584571437060),(684,972870438513442949),(687,35738154803232),(705,1071984270166507591),(707,1751936540138848260),(708,391858252256043033),(709,1769950938648330244),(710,1787965337157812228),(712,1751958533056086060),(713,1823994134176776196),(714,3318039),(715,1842008532686258180),(716,486445941139333188),(721,454899300049502253),(723,1153060607324954812),(725,47832917008403),(726,16979525716),(727,3219739),(728,95669055668379),(729,9335043388883439091857),(732,3350817),(734,3252517),(736,3186983),(738,3252519),(742,1769972931565568044),(744,1783483730447679532),(745,14499618272979467206722),(746,1819512527466643500),(747,1842030525603495980),(749,3911128627875028762690),(751,3910998007541573992492),(754,50583642480708),(755,468430991934283783),(759,14942340130748496445506),(761,14610298737421724516418),(762,544996034964398118),(768,3318109),(772,3318111),(773,80273342496875),(775,1139509667476054068),(776,92368775725188),(777,1026900988382969956),(781,954843394345042004),(782,864771401797632064),(784,138548264091780),(785,1143994578694602878),(786,963850593599782998),(787,819735405523927094),(788,1035908187637710950),(789,684627416702812184),(796,122060287901901),(797,810728206269186100),(802,14429962423),(813,2150098844208105591415719610859524),(819,468418345805676589),(823,69825901404230),(825,968379483134885942),(827,9445872501804106219668),(832,1117012568181407864),(834,1044962120432017577),(835,454892702778163205),(839,140204713033950),(845,14905541226988472623148),(846,56630687506451),(848,77380403040316905037136024),(850,33539064520742),(856,32989040254996),(862,119989023840511190087385094),(875,57180980633648),(880,990904630581084305),(881,14647138180723541983236),(887,35738288857105),(892,1035926878865449012),(898,17114833079),(903,1144039658134085701),(905,1026937271394050132),(906,972895729294188680),(907,138553766912105),(909,66527701630993),(910,140204712902846),(912,17114521793),(914,1116972980930379896),(916,9445872482560169549986),(918,262468981064678267941168398340),(930,441403896880578610),(946,4685968447862754295870),(948,77380587624852331955912856),(950,76473708675602634486849688),(954,56631157776466),(955,382835107532316694),(957,51682885672982),(958,69825297276990),(959,69825900970001),(960,382838957635182617),(961,382838957366747161),(962,3837386676579804168214),(964,69827176489022),(966,67624126308374),(968,34088551882774),(971,1482872),(972,17249017920),(973,495453140528439366),(974,12950091770787864870978),(975,119308287156308),(977,544996034964226096),(978,454910295635566617),(980,140200014823574),(981,17114259606),(982,16711868566),(983,572017632124526614),(984,572017632124526662),(985,572024230267854903),(986,572024229194113079),(988,30240126828564),(989,16711581748),(990,2039860),(991,139100301197364),(992,16979230772),(994,118209782292615),(995,10200973336),(997,59848580340445931772117127),(998,84122639433780),(999,69825901346878),(1000,14295687315),(1001,855784546259771542),(1002,391859898503315476),(1003,1153060607593250925),(1004,571992890495336480),(1005,118761685827734),(1006,46733808001044),(1009,571992890495352870),(1011,572008834085085206),(1012,572008834085085222),(1013,869296994543485073),(1014,14647012062339038109700),(1015,32989040255012),(1016,55531511914578),(1017,14899970267),(1018,495453140528439383),(1019,34088551882790),(1020,55531042111558),(1021,139100905914530),(1022,626464158473250091408106291333),(1023,76774980764688875326193806),(1024,3984965149814021595204),(1025,571992890495377446),(1026,90713266470932),(1027,1026926273861558336),(1028,117661570228358),(1029,2150158273491163044394182490865668),(1030,1026919676791791668),(1031,1026920776303419446),(1032,120958897053836),(1033,382836208453320729),(1034,67623992074260),(1035,17114562779),(1036,35738288914449),(1037,382835108740366361),(1039,98964502659124),(1040,391843405828882440),(1041,30240126844950),(1042,238708374114467845),(1043,120958896734355),(1046,936845491127328910),(1047,122055791108238),(1049,122055858217102),(1050,140754200363161),(1052,120960776331472),(1053,67625669918740),(1055,4058752127208035762198),(1057,1026940575633997924),(1058,69827176489054),(1059,1153061707239112815),(1060,118761685901510),(1061,120411020517574),(1062,8412580035474758303764),(1063,495453140528439334),(1064,12282282137),(1065,118210453495974),(1066,12752183459),(1067,382843355748802585),(1068,454899300049461268),(1070,118209782243481),(1071,140752186966231),(1072,6752183940747769995358),(1073,127004733988935),(1074,7181320242),(1076,1153027620231045287),(1077,8781474434586324025489),(1078,7181500464),(1079,140200686051494),(1080,122060220833942),(1081,1035944471051493460),(1082,56630687973398),(1085,140200686051490),(1088,495453140528324646),(1089,999903582626168977),(1090,34088551653395),(1091,140202229817494),(1094,572016533284118576),(1096,14429986999),(1098,54432000286740),(1099,9445732885809825628228),(1101,56630687997974),(1102,83572548050968),(1103,1139516821281816738),(1105,9445881505701738938530),(1106,138553766617157),(1107,1319612968828518444),(1108,69825968529475),(1110,981897982156210240),(1111,69822679752751),(1112,1144034165945630846),(1113,121501739794452),(1114,7181500496),(1115,1117010915222388856),(1116,69827176046639),(1118,69825297104943),(1119,7305658333200229924999),(1120,58830852235300),(1121,468430992672219143),(1123,468430992672809039),(1124,486445941273698372),(1126,69825297129531),(1128,3837377684776262672452),(1129,1482836),(1130,9371914347487110922366),(1131,38085074455495893286748226),(1133,118210252169382),(1134,972895727079120967),(1135,58830852235332),(1136,69826370846779),(1137,981902380337037398),(1138,1153061707776245966),(1139,990904630581035153),(1140,936845491261546636),(1141,15053002578593220976646),(1142,571992890495377430),(1143,468429891953074246),(1144,468430991464718404),(1145,463906499438460975),(1146,463901001544548359),(1147,144296838723706290810476723457673614475268),(1148,936845489248256133),(1149,9150566960191495512184),(1151,88255422209552704338296836),(1153,1035946675980648585),(1154,14497276057),(1155,1761433),(1156,125355600846953),(1158,6913015887),(1159,130304007061608),(1160,69825297277007),(1161,2150168177918503742550628370685956),(1162,57179168251921),(1163,55531042127892),(1164,57179302469649),(1165,3984965149813551693844),(1166,59380540940324),(1167,468429893161033796),(1168,57181383319629),(1169,60480119242769),(1170,60480119382033),(1173,14899962010),(1175,999917878962077849),(1176,122060556402769),(1177,5839020054),(1180,118761685573767),(1181,571992890830938160),(1182,47832447107091),(1183,17593863929873),(1187,544996034964373574),(1188,118761551241366),(1189,122060287959175),(1190,122060220711047),(1191,269902968825080357342314709038),(1193,84122706968597),(1194,999903581149708423),(1195,14647012062339038109705),(1196,6979870728),(1197,8486502191785355886726),(1198,127005875314838),(1199,1144041864204501158),(1200,981901280825409620),(1202,2150170653798250262905154383044652),(1203,69826370871355),(1205,26297162090371741957390355),(1206,391858252256043027),(1207,17114833086),(1208,9445881514498435940514),(1209,103907406004244),(1210,119860794368133),(1212,120960709206224),(1213,1040457421293019305),(1217,14429905062),(1218,100617059352726),(1220,116561924366485),(1222,127005875314841),(1223,70126220897281482859790470),(1225,14430150864),(1227,140202162569366),(1228,57179973738535),(1229,17181958337),(1230,1148544911525994665),(1231,212945636025596127444004290564),(1232,69826371084375),(1233,572017629976780822),(1234,382851053470777349),(1235,544991085618315332),(1236,981897982156111924),(1238,30830043577577798159613956),(1240,1071983720276615337),(1241,32038674285319895036256262),(1242,104465886920839),(1243,247607957346947703477347958790),(1249,122105418783589787358388268),(1250,391847256133115929),(1253,117661570228361),(1254,138553096519884),(1255,140754468831420),(1256,1035947774888738918),(1264,382835107062530056),(1265,1135006067848323093),(1266,6715425574331791884309),(1271,1148557006153785506),(1272,1148522920823586978),(1273,7231862348606625349765),(1277,2028404388097684947838993942331398),(1279,14905446628856040955950),(1281,468430992873914404),(1284,8412399899736201928725),(1285,8412526029114077519893),(1286,1139510766987681846)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2720983,get4 s2720983 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2720983 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4e634f82ab0e0d 0x117422a8333112d 0xb6409c8007080e 0x1dec003c00101e6) (w 0x21e4ae80868273 0x2fc22a82bb0ced 0x21c02d86f0878f 0x1c39183eb0ee2)) (q (w 0x1e000813901de 0x16e077869f0405 0x16c00383c70e0d 0x126407982d9017e) (w 0x1e0f581390002 0x15ba02dc2c71385 0x12b2043c51305ee 0x1e00082d9000e))) (q (q (w 0x4943b4413984a6 0x156c14e83f684a7 0x11d4235868109f2 0x3cc20183f504a6) (w 0x115409c8753000e 0xb6209cc00105b2 0x4e4383869f078a 0xfd435041398002)) (q (w 0x22cc22e81250806 0x177a129c0cb07d6 0x94c3bd43c783f6 0x3cc09c86f101f2) (w 0x1e0008183000e 0x1a079c2d90afe 0x1dfa09cc2d90a72 0x136c0004183847e)))) (q (q (q (w 0xb66269800084a7 0xd640980350f05 0x20221fbc2e110a9 0xbbc4f84537823a) (w 0x25c428987fa8ac3 0x13f42ad45138582 0x26122b1c7fb03e2 0x8ec4ff41c38386)) (q (w 0x15ce29c86be8adf 0x266a2bcc4d71241 0xc94396458f8afa 0x166e267888c864b) (w 0x253a2d2c25d12d5 0x6bc10b45a989ca 0xabe22a82ae842f 0x23820c5c4550315))) (q (q (w 0x21b41ce45b585a2 0x16de26687f4873b 0x62a2d2c3f30b49 0x133409c418b8aee) (w 0x171e0bd893e8273 0x12b2117c1bf045d 0x7fc29244ad89ae 0xa3c44180b28b97)) (q (w 0x173e0a581748167 0x1ffa2f0c3e5091d 0x13a400f41bb8376 0x12b4003401f89ca) (w 0x1e29c85730ec6 0x1aaa256c2ff1029 0x94c0034573859a 0x1d5c2658760800f))))) (q (q (q (q (w 0x17c626986d28bc7 0xbb60df82ed0501 0x17de0ed829f136d 0x17522fcc25904d5) (w 0x196a2fdc69b117a 0x17f642c826d032e 0x1c2ffc5430d65 0x181e08b863a8c07)) (q (w 0x100230ac3e50915 0x15bc18446178072 0x15be34d8309860e 0x187e03d80e902c1) (w 0x52c0b189750149 0x5e2317c15b02c7 0x14a2326c475011e 0xb5a32cc1fd03ea))) (q (q (w 0x89c0f841e183c2 0x19ee0df898e85af 0x16b233ec3e10a45 0x8f434d45ad800e) (w 0x146c29b81c28cff 0x12fc34283d50e0a 0xf5630181bf0806 0x17f20b1c07b02c5)) (q (w 0x142c111453793fe 0x6dc04285370476 0x164c2c685c90b3e 0xb3c17f85fc810b) (w 0x21412c8972836f 0xc1c33f830a810b 0x6dc042815e8a6f 0x194031807b02c6)))) (q (q (q (w 0x4bc098861b00be 0xf04077811d022e 0x115431e873d12ba 0x1cd439885c70e0a) (w 0x1c2a187c10e1a 0xf5430184dd0956 0x6de2a186fa810b 0x13cc33e43d5800e)) (q (w 0x17ca2cfc9a10702 0x102c37183f10af2 0x21604283d48b93 0x2141e2c3f70789) (w 0x150c37240858c06 0x27fa1fbc00707ab 0x7662b7853703b2 0x2141fb45378b26))) (q (q (w 0x10e42d78144810b 0xf8447741458816 0xfde203845f0bde 0x101e20788630f5d) (w 0x2142b7c5430cb9 0x160c0f74085800e 0x79407c89a30a02 0x1c3e041e581f2)) (q (w 0x16940a285c28b07 0xa244d681b507e6 0x1ac410c806300ca 0x9544e282791042) (w 0x51607c82710066 0x21425580070f7e 0x169606d8826810b 0x9b22d7c3e512c1)))))) (q (q (q (q (q (w 0x5da287c2a10a1e 0xf3c1e682370b62 0xf36003856e846f 0xf320c9c8cd0325) (w 0x1641174085810a 0x8be26e897b0cf6 0x1ec22d8c4db0a45 0x25ec4d8834d0a02)) (q (w 0x3dc09385368be7 0x202a301c0c1018e 0xcc61bc83770662 0x1d3c46f836f0b61) (w 0x164c0ec84e509ce 0x98c46045b180c6 0x101430188650e9e 0x30406385b10266))) (q (q (w 0x2564094893284c7 0x18c29b426384c6 0x4b41984405825a 0x8bc1ee873104c6) (w 0x100c22e845f0916 0x1c3406080c70aba 0x8be1e084db0e6a 0x8bc2f985c90e61)) (q (w 0x31c20184290782 0x1cd438687390c06 0x1acc042800708aa 0x1c2a186e50df6) (w 0x1acc3448208845f 0x8bc00385430576 0x186a104c22f0b02 0x5740b0807b028e)))) (q (q (q (w 0x8261048582845f 0x3e400388ed036d 0x116622c87f284c7 0x16a401480270945) (w 0x14cc12d89ad0da2 0x16ac193845f09ba 0xf041aa827704f6 0x136c0f787e703ca)) (q (w 0x1e3413880330956 0x1b1c35480f9059a 0x82404282630db2 0x11742a1876c83cb) (w 0x100c4d6804d081e 0x3e413c82710066 0x31c4e282d304aa 0x8240f284ab0182))) (q (q (w 0x19d41554085810a 0x14e40f280850d52 0x1cf4214838e810b 0x21400384030a86) (w 0xf8c03040858a72 0x79604283cc80c3 0x82622f83f10815 0x35c2c385a101a1)) (q (w 0x344013826681a3 0xe3e04480a484c7 0x98e12a82630d61 0x7942a1898d0d65) (w 0x16e40be43cd800e 0x76428589250b3e 0x118406b83f713fe 0x1cd409287310e26))))) (q (q (q (q (w 0x200c39a81930a82 0x23b407e82630542 0x49439e82cd0b56 0xf3437280070956) (w 0x150c39c86cd03ca 0x1a24155417d800e 0x5f437d86b3000e 0x5f629c80070a86)) (q (w 0x7bc41f82c5108d 0x11cc18b419381f2 0x64c22e840e83df 0x14b43ba419381f2) (w 0x8840f04263908a 0x3ee07d852083c3 0x9e416582c70711 0xfcc4b643178f22))) (q (q (w 0x1e603c8160879b 0x1a42ce83cd0b15 0x179c1b883770046 0x64a034c0d706a6) (w 0x3042cb419386a6 0x79433143cd818e 0x164c07d88f487ef 0x3ee163805b0ba2)) (q (w 0xcda205c1f50b35 0x1a7413e433780ca 0xd6441f427d86a6 0x1941bb435981ee) (w 0x17da230c58b07c2 0x1941ba447384ae 0x235c23086048947 0xfc427383c308ca)))) (q (q (q (w 0x1624019883f081e 0xd4c13880f90bce 0x93c18943c38d3a 0xa961b282a488c3) (w 0x99a1b2c5730d85 0x170c0cb85cd053e 0x3f42d181b5135a 0x9543fb85ab04ee)) (q (w 0x1d644ae86ba88cb 0x14863a186ed0242 0x15ce3a181210dd9 0x1ea22c1c5410ecd) (w 0x132c37686bb0016 0x14842b985830e9e 0x252c25c45218ed6 0x15ec2a9856d082a))) (q (q (w 0x14843b1842108de 0x105225cc76b0e86 0x134c3ac4521883e 0x1aec14381bf0016) (w 0x13ac0908567058a 0x1bb43a184b909ce 0x2c29c87628017 0x139c4a3400b8ece)) (q (w 0x31c2c6428789d2 0x11ac220848a8973 0x15b623a86148aa7 0x23922b9c22d10d1) (w 0x133446445838aee 0x110c24644cd8666 0x153422486a08b2f 0x267a2cec4590886))))))) (q (q (q (q (q (q (w 0x9a4021806504aa 0x1e7a021c12f026a 0x109434486fb0486 0x11922cfc5970b3a) (w 0x1cc416287f71332 0x2540348541056a 0x35c1c3838d07d2 0x1cbc2cf8735024a)) (q (w 0x165c21284db0846 0x110c2ce848f07ba 0x234c0be40698f82 0x108c397812b0e66) (w 0x1cf416684250e7a 0x109426d859f00d2 0x1cc2034c5970b3a 0x1ccc39e854106e6))) (q (q (w 0x1b9438288d302fa 0x1094211872f00d2 0x1b42034c5970b3a 0xbe204ac80d1236) (w 0x1c36742b58466 0x16b43a343878d9a 0x150c003861a871b 0x1a7c39486be87d3)) (q (w 0x167e39486b28b3b 0x16762c085390b39 0x167e2a185810b3d 0x167e2cf85430d11) (w 0x16622d0c3331191 0xa742ad83fd09e2 0x1adc19985ad90ae 0x160432889090d52)))) (q (q (q (w 0x11542a2859d0b3e 0x2fc33b43c5878a 0x115415d83c50b3b 0x48420e43c58b02) (w 0xf162a083c48b3f 0x16c634680070d11 0x1726471800712c1 0x2b416f85730501)) (q (w 0x2b62c087290622 0xf14056885d0b61 0xd9a056c4550a86 0x4ea16fc3cb002e) (w 0x24ba188c44308a2 0x110c2c0849105be 0xc4216fc42308a2 0x24ba16fc2df08da))) (q (q (w 0xb7c188846d06ba 0x169c09d42df8846 0x119c2c083b10576 0xb7c2c08423091a) (w 0xf9c2a189608277 0xc46233859685bf 0x160421182bb0b4d 0x15cc1ca82428ae7)) (q (w 0x108c09d85810622 0x12441e5892e8277 0x1604211813b08da 0x90e22388168277) (w 0xc46091811b0651 0x1052194c46f0e39 0x1c37245738656 0x437e45978dce))))) (q (q (q (q (w 0x11ac03445a7836e 0x175c30c84f68b63 0xe1e2a1838689ef 0x1a8a2f9c5390d45) (w 0x54008801907d2 0x12be1cf84ae8bef 0x185648385f70d19 0x1a3a30cc79d08c5)) (q (w 0xb344d1467788de 0x185630a864e8cf7 0x8c21ddc3bb11e1 0x8c612a80c5019a) (w 0x15d2103c47f040d 0x1af21ecc17907b2 0xd5c25b464f818a 0xfbc1fd467d8362))) (q (q (w 0x239c00e467f818a 0x1a162a186a28d03 0x4d21b3c3cb06cd 0x189a345c12f12ae) (w 0x4400c82cd11b6 0x1a3e162818f002a 0x1a4e2e685d90481 0x21c234bc44f0801)) (q (w 0x1104246469b88de 0x1a760c789828883 0x118a350c3df0649 0x1c922ebc5d70c1a) (w 0x6400885f309b6 0x1a7431345f3802a 0x5400880190d62 0xa740c586a28d3b)))) (q (q (q (w 0x49406580ed0d3a 0xc6c31d86890c2a 0x6400885f70c4a 0x127a0c5c685002a) (w 0xffc298843d0fae 0x32c1998917053a 0x18ec2a186890f06 0x1a1600c80150022)) (q (w 0x17cc34285410d21 0x185435185810636 0x245414e86808d0b 0x17cc18d863b10ae) (w 0x1a0600a80190022 0x63c34288530c4d 0x6400885f70c4a 0x1504351418f802a))) (q (q (w 0x3b419986808d0b 0xe541f389790d12 0x7422a84490c9a 0xb3447686ef01de) (w 0x7b40f3862705f2 0x17dc312861d024a 0xc6c31d818b0d4e 0x5400c80110d46)) (q (w 0x176a00ec18f0c2a 0xfb42bc877d0822 0x32c199891707fe 0x48434788710d12) (w 0x11c43428613003a 0x17cc30e86990d06 0x62c35385f70c4a 0x64008831b0c76)))))) (q (q (q (q (q (w 0x460c78615002a 0x105200ac1210165 0x1314314401d8842 0x9ec2808503035a) (w 0x3bc09086271346 0x11c4008832b083a 0x108c08787da8317 0xabc2a280ec831f)) (q (w 0x160c07f85730846 0x150c0c5862308de 0x62e31080110716 0x4840f3c4710839) (w 0x188c166862703db 0xabe0c580110656 0xb1415783290c41 0x3bc0f3418b8316))) (q (q (w 0x44195818e83cf 0xddc0338240855f 0x25942e683bd0bb2 0x148c3d183a303f2) (w 0x133c28182d305a2 0xf7c30c41f9885a 0x10b40fc831b87c2 0x30c064859283f3)) (q (w 0x4c41b584b08187 0x18ea1cac3ff112a 0xe5405f80cb0106 0x18ec06584b48107) (w 0x182c2a185450c36 0x15544868621063e 0x7e4422852b0a5a 0x186c07786110106)))) (q (q (q (w 0x140c2388521083a 0x100c195831f0c16 0xe441c5818b115a 0xabc3158011070a) (w 0xc6411584c48107 0x1e0c13c829d035a 0x16042a2863b04aa 0x441c5832b0c42)) (q (w 0x107430d80ef0aba 0x22b419584710a42 0xe141c8838b0316 0xabc31582c50022) (w 0x6fc30841f98c4e 0x4843e9431f83f2 0x131428c82c50c22 0xe2c2ae832b063e))) (q (q (w 0x720fcc1f90022 0xc7e008832b08e2 0x20c31383c50c41 0x22b418f8725099e) (w 0xe141c8838b0316 0x7e431482af0022 0x7e62a286208107 0xabe12a81e704ed)) (q (w 0xabc31380ad0c41 0xe2c0c588ad0656 0x20c00883850722 0x22b2041c1f90c76) (w 0xe2c1c2818b0e42 0x20c31180110722 0x7e603f81588107 0x131425e81bf09c1))))) (q (q (q (q (w 0x238c1f48620855f 0xe441c2838b0106 0x109434b40838022 0x41c08886248657) (w 0x446060858a820f 0xe161f283e71161 0x9f6032806304f9 0x28a01ec03d0c2d)) (q (w 0x11821c5c0ab07a2 0x3044d643918562 0xf1606084b8872b 0x115c223838b0025) (w 0x115c22380128717 0x10561ae884887d3 0x4ca01ec3e90079 0x562230c06301ea))) (q (q (w 0x58205dc0b70176 0xcfa14bc15b052e 0xf7c18e433f8732 0x75449c81c6863b) (w 0xe661a189f283ab 0x9b2195c0e10655 0x50225cc1f703ea 0x26a22f9c105040a)) (q (w 0x127a2fbc3e707ca 0x4642b9460b901a 0x247220cc419023e 0x15ce27a859b03ea) (w 0xe9e22983a7091d 0x1632308c14902b1 0x9230ac06500c6 0x185e13c82770b86)))) (q (q (q (w 0x11f204dc09b0ae9 0x140c3b2447d8796 0x186e46188f48aeb 0x160a30ec04d1365) (w 0x1ac1c7458388de 0xde4023835a8c47 0x47c0bc462786e2 0x18ee1b1841a8c57)) (q (w 0x1b6a340c11b0509 0x111c3f946838a86 0x1a1604480a6888f 0x91c3f582b11021) (w 0xeac1d7848a848f 0xebe11985188757 0xde01b83ad068d 0xb5a088c0c70221))) (q (q (w 0x1ee2100c2950402 0xb5e41280c70042 0xd1e39385430e19 0x7121d6c3af097d) (w 0x11ac0b941c586c6 0x39c04143af8296 0x4367468f81b2 0x1d1a34bc6cd0db2)) (q (w 0x200234cc739000e 0x9413c469d8666 0xfbc48b402584ee 0x16ec2df85870186) (w 0xe02353c06300ca 0x10b41df834d095e 0xfe41fe82af0822 0x23fc29585310aca)))))))) (q (q (q (q (q (q (q (w 0x26c440686d10d4e 0x1b5403280630d52 0x5240bb42af8d92 0xe3629c838c895f) (w 0x1282083c115020d 0x116c2b144a188e2 0xb9e26c82e688b7 0xb7a1ecc48107b1)) (q (w 0x139427b42df87ca 0xe66074839889cb 0x4aa14cc4d10531 0x3042fc412b89a2) (w 0x8de1e8823689ef 0x8c2128c32104a1 0x32c2d6423181ae 0xf46269875e8643))) (q (q (w 0x123a2b1c9e30cd5 0x20a222c44508d6 0xafc0b045ad8026 0xb414045f988aa) (w 0x1bec12986fc8d7b 0xa2413b46cb8e0e 0x160418a428b8516 0xac403f815e862b)) (q (w 0x252a172c2e505b6 0xf9c4e846e388de 0x1c2a187328ddb 0x115416f89788e1b) (w 0x112438687410e66 0x1d0216fc70d0e82 0x1bb2389c0070892 0x13e41d946ed87ca)))) (q (q (q (w 0xfe43a6832d09f3 0x155428485db0fe2 0x1c642b4856b0efa 0x20e21fcc3970eb2) (w 0x1d0422a87130dda 0x11c43a04569800e 0xec3144713800e 0x16cc1d980b90112)) (q (w 0x78c27e817502f2 0xb3437580150242 0x1d0434a83f9058a 0x148a01dc081000e) (w 0x8ec11e896709ca 0xf7c36b85090666 0x17e436940b98822 0x18621fcc0bf0196))) (q (q (w 0x1c4c01d80b9086a 0x1c6426d85830ec2 0xe5c1c184550eb2 0x10843ae808107f2) (w 0x1d042b484230cc6 0x11c4247403b800e 0x115401d87010b02 0x145a01dc0070e82)) (q (w 0xd7c0bc83db0466 0x1ec2fc40b9823e 0xe0e23c80830d1e 0x584077820102f1) (w 0x29402f802f13c2 0x20ca28bc07b11f2 0x1b4c28b86290232 0x15dc04780b90706))))) (q (q (q (q (w 0xec4e8846d091e 0x198c22a86950dda 0x1c3a085690846 0xb7c00387410892) (w 0xb7e38687408077 0xc06180851788e2 0x48437782cd0dd5 0xf2c0c784170cc6)) (q (w 0x1154224848b13a2 0x1d8416f803b0c86 0xc042c087010aee 0x11b423389d08ad3) (w 0x1d322b4c2df0ad2 0xd343fc86298a82 0x150c39983dd031e 0x15a428b82df0c72))) (q (q (w 0x19c1fc8134831f 0x1ccc0c7866302f6 0x15a428b83ab0a86 0x190c18085810e02) (w 0xccc314418f8076 0xec32184db122a 0x107c39985390eba 0xb7c0c784230cc6)) (q (w 0x56410081768077 0x1b020c7c82f028e 0xcfc1ba43018bfe 0x11ec2e7433f86ee) (w 0xd2e1a583b28757 0x12421fcc46b0881 0x2732220c46f0796 0x1104246885f08a6)))) (q (q (q (w 0x11bc00e84210af6 0x110623e8490803b 0xec4249846705c5 0xfac21e8749091a) (w 0x153c2a8891707fe 0x14ec45280cb0eaa 0xb8e3de853d0e76 0x131c17189150c91)) (q (w 0x14f439d853b114a 0x1d241a9841285c7 0x14ec4528551098e 0x137c3af853d0e76) (w 0x4fa1f5c2e30cd6 0x137c2a883eb1206 0x19aa1f5c2e30cd6 0x1d22171c2e3120e))) (q (q (w 0x3bc17184139136 0x1cec26f875f07d6 0x109c2f942e38a7a 0x1e5c05f856307d7) (w 0x1b0429e873b0a9a 0x95440281d488cf 0x1bca23ec4ab04e2 0xb8c153847d0242)) (q (w 0x1cec44d87490842 0x1ef41f5866b0a7a 0xfae209873a854f 0xa9e23382a70d81) (w 0x44c18f803903a9 0x109c09b83eb022a 0x1b04171853d0cd6 0x44e15380b70956)))))) (q (q (q (q (q (w 0xfac2558121038d 0xbc01c82e30a7a 0x44c09280ed001a 0x15343cb82a7016e) (w 0x1ef201cc6c10a7a 0x44e00e877311da 0xa3209bc7990819 0x44c37981bf075a)) (q (w 0x108400e8415026e 0x7ac3a4401d85c6 0x1cec29d8755003a 0x119c01c875f0a7a) (w 0x3ca00ec7ad0d82 0x14ec3aa876709ae 0x1f5201cc53d0e76 0xe441a866b0ac6))) (q (q (w 0x1cec171854d0f2e 0x1b0400e87490a7a 0x3ce07787ac803b 0x3cc41a80390e91) (w 0x4e43af403985c6 0x19ac07c86f312ba 0x3bc07987490072 0x14f43aa873b003a)) (q (w 0x7636087670a76 0xe603d80e90c5d 0x1f62079c4a10de5 0x24aa089c17b047e) (w 0x94c3b741378296 0xa844534139803a 0x3ee47980fa838f 0x81204dc14b0135)))) (q (q (q (w 0x4e43a4814101aa 0x1d24211854b0e76 0x3562a5873b0272 0x12a20eac01d0edd) (w 0x3520f5c3ed07de 0x7ac1fd40d581be 0x42444341eb87fe 0x35436041098846)) (q (w 0x81626588c881ab 0xffc48b83a30649 0xfb42ed42a78666 0xefc47542e38736) (w 0xd061a08400863f 0x1b6a1cdc0c30ba9 0x10221d6c12503ca 0x17c05443eb8242))) (q (q (w 0xb9c115823507ba 0xd341ae851b0ff2 0x1a0c36687bb0db2 0x102605f85b287f7) (w 0x245431983fb03d9 0x1b6426d83ad0d9e 0x102404a43fb8f76 0x17c157820d0a3e)) (q (w 0x1fe4173833b07ba 0x19d4262834d06ba 0x18cc36886db037e 0x1a0c366880d122a) (w 0xfec3dd86d909b6 0x1b341f586d1101a 0x1b741d686cf0d06 0x241c329420d8d52))))) (q (q (q (q (w 0xe1c36d420d841a 0x1ea4106c20d055f 0xba436343ad837e 0x267410643eb8492) (w 0x194c31982e90d8e 0xeb4077807500e6 0x194c08a82ae85d3 0x744125863307d6)) (q (w 0x4561d680ef037e 0x45402782e90c0d 0x48c0c54115875a 0x1b1a174c2af0d02) (w 0x4540cf82e9133a 0xbb410683ad037e 0xd6a08ac20d0cea 0xdd41bc85ed076e))) (q (q (w 0x1aa20cfc129077e 0x12541524115822a 0x5e432684ba841b 0x167c1a68575058a) (w 0x11c437c89250c66 0x4843698271103e 0x1b6408a85f10d2e 0x1b3208ac7bb07ea)) (q (w 0x1b6a08ac1150d06 0x45608a86c7015a 0xa963dd84db0db1 0xba63fc834d0839) (w 0x108c36682530d9d 0xbb63dd86d9084a 0x20ea1adc677070d 0x19ec2b380f5033e)))) (q (q (q (w 0x1941bc43ad859a 0xe9607a83a487d7 0x1f04278833304fd 0x15043fd855b0da2) (w 0x136c162823308aa 0x1b6c194857706b6 0x1b6408a86c50cea 0x9fe15786dd0f76)) (q (w 0x254329812905cd 0x10742788423069a 0x8cc3fd855b110e 0x11bc33a835b08aa) (w 0x1a6c36687bb0db2 0x1b74157827f01de 0x1b6a04ac6db0da2 0x11bc2b880950a82))) (q (q (w 0x1b6a04ac6dd055e 0x23c16a427f8aee 0x1b7413f8094855f 0x2563dd86d909b6) (w 0xb140d5890f0629 0x25433d89a30d8e 0x1b6426d81150d8a 0x182c368427f8f76)) (q (w 0x6b413c85410a66 0x1b1c0d584f1098a 0x1b1413f86f90a02 0x1a0c36684db022a) (w 0x1eec36c86db012a 0x9ec0d684c4862b 0x140437c8315059a 0x454362809504fe))))))) (q (q (q (q (q (q (w 0x1b6c1c381e70db6 0x4c404b812e83cf 0xc56307837084f7 0xd6e238848f07ba) (w 0xd3416686c70b02 0x1b340f3835d0676 0x25415283870d06 0xfee36d81150d8a)) (q (w 0xd7419d834d06b5 0xe1c34186cd03ce 0xd6e36d8581054a 0x179419684f91019) (w 0xe5c0408619085a 0x142422489a90bee 0xcec20189a30fce 0x18cc1fd81e706ba))) (q (q (w 0x1b341ad86c70226 0x25436d83870d06 0x1b5436481150d8a 0x1a0c30786cc87f7) (w 0xc941fe44098db6 0x14241f08065081b 0xeb41b88375033e 0x1b1c1fd80f50812)) (q (w 0xd3436486d506b6 0x1b3420184ab03ce 0x25415283870d06 0x67e36d81150d8a) (w 0x79c1ae833b1261 0x67c329847105da 0x1b3418a86db070e 0xd3415286db0d06)))) (q (q (q (w 0x9fc36d419f83ce 0x12c4295856704e6 0x1b4c37c85f1096e 0x2540f3834d033e) (w 0x1eec36c81150d8a 0x1561eb8054812b 0x1a208ac5490129 0x3c447b406988d2)) (q (w 0x96c1688292833f 0x94c39841e78aae 0xa7403c425b8a86 0x4d405f83a1013a) (w 0x1e611f817b00ce 0x2761588247056d 0x184a10fc10b043d 0x91e0b88089017a))) (q (q (w 0x23c0b584471085 0x474309416b8102 0x1204421427f8fa2 0x11d442142938486) (w 0x5ac0bb82a588d6 0x54c03d8081048e 0x152c161415182a2 0xb6c14a807f0a86)) (q (w 0x54603f869102a2 0x8a2050c0a107b5 0x5c027815387ca 0x113c2d2816b8c26) (w 0x20403d8151011a 0x14c05042298296 0x1741e580a88143 0x8b411982270142))))) (q (q (q (q (w 0x52c00b822902f2 0x113c2d2815d0c26 0x2340a8807b0102 0x57202ec081054a) (w 0x1740f88149089e 0x1760a8807f0d22 0x544189824f0d6d 0x15c11b80a882a3)) (q (w 0x1bfa027c613009e 0x1d5c37488ed02a2 0x5c414980ef04fe 0x2540a7808102ee) (w 0x36c309808901d6 0x5ca02bc07b00ba 0x20415281518936 0x2240758095029e))) (q (q (w 0x1ec02e80db0c26 0x15c14786e9058a 0xa9202bc07f0d22 0x13c421405d8102) (w 0x5e40a581470fd6 0x1ec0408177095e 0x1a4403f82db00ba 0x7c4158829a809f)) (q (w 0x1a4416d804f011a 0x55c14d404f80fe 0x210c0f88613029a 0x1a44047808d0112) (w 0x17403d808100fe 0x51c0b581f081d7 0x5dc25781790296 0x20403f869101d6)))) (q (q (q (w 0x2a2075c05d00f6 0xad411380a107ca 0x1a442b0828f03e2 0x1cfc00387548143) (w 0x7a43ff814d823e 0x1a442b0828f0142 0x52c0a681728143 0x1cc404080a11086)) (q (w 0x3ac027805d00ae 0x14fc505404f80fe 0x1f5439f82530ea6 0x87c08c86610e7e) (w 0x184c0a3817301de 0x1ec02b8731009e 0x55421d404f80ba 0x59c4218613017a))) (q (q (w 0x13c0b4808f0112 0x20403d805d01d6 0x210c0b78136809f 0x82c1a54057811e) (w 0xf9c0af829503e2 0x1a4406d805705aa 0x2340478147009e 0x15c16a815a80af)) (q (w 0x15e0a3804f011e 0x17622982a502e5 0x80405383e70549 0x15c0b9805d02be) (w 0x15e0a3804f0d22 0x56c05383e505a9 0x5a40b680b7031e 0x51c027869100ae)))))) (q (q (q (q (q (w 0x23c23a817680af 0x13c05b815b05aa 0x5c202ec057028e 0x1fec3aa40a1855e) (w 0x1a4402e8171011a 0x57a02ec057028e 0x15c02e80bb0142 0x149a027c04f028e)) (q (w 0x20a02bc37110c6 0x112c1a0405d8c76 0x2de08280828143 0x2ee3a481390e75) (w 0x2f607480db0105 0x88a06dc46b026d 0x86c28681af042e 0xb5c3f640eb85a6))) (q (q (w 0x4de45782228233 0xb4c10d850d035e 0xa2c10c83c6829b 0x10da0aac27904ee) (w 0x9543c882790432 0x48c08d808282af 0x56e08b80828247 0x5a63a582530e79)) (q (w 0x5ae3a082530e65 0x19aa0b6c54b0129 0x96c39f416f81aa 0x5ce14f878082e3) (w 0x63e30f85a50105 0x17f20f4c9e504bd 0x16640f4420b8772 0x124a10bc6e9101e)))) (q (q (q (w 0x14e400e421f87ce 0x176091805c8447 0x92114c2e11369 0x1154249422d81de) (w 0x4c1f48340846f 0x96e23f8418848f 0x16c07e80270b25 0x24f413382690b46)) (q (w 0x9c401987f704f2 0x42c05b40fd84aa 0x9d40248230816f 0x1722118c25504ee) (w 0x4c00b801b0316 0xc12009c451089a 0xccc359418b8426 0x23417b81768427))) (q (q (w 0x77c15681f884bf 0x36606c814704be 0x97c0ac807f03bd 0x146411a80a682b3) (w 0x5c2d641f98456 0x155430c40178036 0x1bec00386fc8037 0x9e61568094846b)) (q (w 0x9213fc5450129 0x9c401985c50fda 0x3c407a85368517 0xa4e13880330eee) (w 0x135c199839d07fd 0x15ac06582710066 0xa7c18185d10a16 0x65c0ca8293059a))))) (q (q (q (q (w 0xa4e12a80cb04d6 0x5a088c1110c2d 0x87c24683b108d2 0xa561598094843f) (w 0xd214dc8b90a4d 0x4c2152c5930b7e 0xe6a156c065018e 0x206a0d7c1af0362)) (q (w 0x32c2998531044a 0x28c0298366844b 0x15602a807f105a 0x252051c0010601) (w 0x167c17c42af81be 0xa6a158c429132e 0x150c39a429b8a16 0x15140be42b38ece))) (q (q (w 0x27bc39e42b58aba 0x28c2a18689056a 0x134c04f40a38002 0x7f42cd409f86a6) (w 0x20b40b382e4856b 0x1cca126c2db049a 0x1cbc095c17d0256 0x1cbc130812a8587)) (q (w 0x1f34214412b8e7a 0x4ac04a82bf02ba 0x112422285770afe 0x57622a82c50296) (w 0x29c02982270561 0x59c0a48165071e 0x17e40af868f0f9a 0x11541268095057e)))) (q (q (q (w 0x12142bf80810d12 0x16cc01780ec80a7 0x59c05380a5044e 0x8cc1ed402f828e) (w 0x20c2d9896106be 0xbc03d814f0102 0xbe3448167028e 0x5404781510dc9)) (q (w 0x1a24040807f12c2 0x1fec10088e8814f 0x10a401780a702be 0x122422a82c50d12) (w 0xbe2bf8261090a 0xb1401784230585 0xbe2bb873d04c2 0x16cc117806b02a5))) (q (q (w 0xafc22a868901be 0xd7c4a6406b811e 0x258403584290706 0x1214017809500a6) (w 0x10a2017c57f0912 0x14e2bf848512aa 0x10a2035c3e70b5d 0x5c04082230c46)) (q (w 0x8ba053c06b08ea 0x29c24740df8d1e 0x22422a8053088a 0x14c238862a80a7) (w 0x11c405340538112 0x14c0ae802f091e 0x1fcc035405388aa 0x11540298483014f))))))))) (q (q (q (q (q (q (q (q (w 0x16c429c873880a7 0x1b920a7c48900d6 0x10a40ba82cd021a 0x52c224815d0256) (w 0x15fc2c086fb0f82 0x115424785770e7a 0x1b8400b412b829e 0x5dc046808f0ff6)) (q (w 0x7c43fe80168297 0x1ec046808f0b66 0x23b409086e482a3 0x5e403880ef0852) (w 0x5240a3808302a2 0x1a24095802f0296 0x1bec2bb873d00a6 0x1154247857f0b02))) (q (q (w 0x1cca017c7c1029e 0x1cf4397817d04c6 0xbc22e847708e2 0x1382017c7c104c2) (w 0x272c02884c10a92 0xafc06f838f00da 0x7e4131873302fa 0x1cbc11b80810afe)) (q (w 0x11c439e806b002e 0x15b422e847708d6 0x122a028c455005e 0x11540178051014e) (w 0x14615e8094805f 0x252029c19d0129 0x9bc04a406b834e 0x29e13080ec80e3)))) (q (q (q (w 0x25206fc0e70129 0xafc04a40e78346 0x4ae3cb809481db 0x252018c0310129) (w 0x234c04a414b88f2 0x26604c8094829f 0x2520a8c1df0129 0x9840424153830e)) (q (w 0x576130817c810b 0x7920b2c26107ed 0x98414b416784c2 0x5de130856282eb) (w 0x2520bec68f0129 0x35404a41878bf2 0x5be0b7809481ab 0x85a0cec26103d1))) (q (q (w 0x36404a41a384c2 0x2560ac809481b3 0x56619e87dd0d0d 0x841fe85351035) (w 0x167448b40238046 0x1364199849f0a62 0x156c278872f02e2 0xaec2a084550b02)) (q (w 0x45c31241a78176 0x115c00b4117823a 0x1a3415586b483bf 0x3f402d818a83cb) (w 0x25412f82788317 0xb344b7873c812b 0x28c37d41e9858a 0x2b40db40a383d2))))) (q (q (q (q (w 0x100c2a18597036f 0x1cec079874883d3 0x3cc0db83d481e7 0xf8c1c88648836f) (w 0x1c2418086a30a4e 0x1c5a0fcc1b703d2 0x7e436083d10862 0x15740db81e90de6)) (q (w 0x4e6003813883d3 0x2ec38488910de5 0x2b435541f987ea 0x18d426d89228403) (w 0x19e444f8319049e 0x7e410080ad0b02 0x191411a420183d2 0x80436f83f503f2))) (q (q (w 0xb4c10a822103d2 0x7a61628211059e 0x1c220fcc2710ce5 0x257435642018a86) (w 0x15e435041f983f2 0x1bfc42683370ff2 0x12a425142118e06 0xfbc1ef83e1064a)) (q (w 0xa9408a421787da 0xfbc10b8371066a 0x3c401242178932 0xd42dd85c10b0e) (w 0xff419a811504aa 0x12ac38186f7042e 0x88c38384db074a 0x136c1d282110932)))) (q (q (q (w 0x201a108c2230e0e 0x61a10bc0cb022a 0x10ac38488ad0102 0x18dc1ef83e10702) (w 0xefc10b891506e2 0x136c1ae87030dee 0x1c1c10880cb017e 0x1bec36f834d0446)) (q (w 0x45437f41878402 0x32c0c3806305ce 0x1b7c10086fb0422 0x61e1118707069a) (w 0xe22108c46f0881 0x85e23989fb0542 0x80e3a580ef0405 0x89e14e89cf0e91))) (q (q (w 0x87610e82210fed 0x72a0a0c2af0281 0x4e418041cb864a 0x8be2a186c08443) (w 0xd92110c2210d69 0x15ac0d682c511b6 0x1ad42ae850309de 0x99c0fe85248467)) (q (w 0x1b0211ac2a1047a 0xf8c03c42378a82 0x93606585c680f3 0xff212fc2cf1179) (w 0x14244d684a90192 0x1df444285550092 0x1ed43f487e70ad6 0x1abc35d825f06ca)))))) (q (q (q (q (q (w 0x1aac361822f0d66 0x1ec06f816084c3 0x9be0fa87ee84cf 0x8c214bc3df0a45) (w 0x17ac31342af8196 0xaee211848a8563 0x140c14d899909d9 0x46e08d841c8537)) (q (w 0xaf63fb80490f21 0xb8a15fc4550d81 0xffc1fe82e906fe 0x16cc2fd80bf0c02) (w 0x48400a81e303e6 0x1aec466826108e2 0x18c42ae86af0ce2 0x1acc15f8213122a))) (q (q (w 0x8dc35b84d7045e 0x664013891683e7 0x127c2538531044a 0x7ce11981f28333) (w 0x84c20185e5085a 0x8dc35b84d70d82 0x97a119c22f0d66 0x98627985a90c32)) (q (w 0x98406788a70331 0xd3417340cf89ae 0x6660cc86a7097a 0x13cc28f85d30561) (w 0x1e2428086b90332 0x33c2ab89670592 0x1acc20186af0d76 0x8dc35b84d7045e)))) (q (q (q (w 0x1a7418e8528819f 0x66626b84f5047a 0x664067841103e5 0x138410984030466) (w 0x1adc26b86c10a9a 0x1abc11786b3046e 0x193c13f40cf8d76 0x244402385d1122e)) (q (w 0x259c1bc837104be 0x84c28483df0822 0x8dc35b84d70d82 0x1aec357822f0d66) (w 0x179421685648333 0x149c11d85a90aaa 0x1ae20f9c9670a46 0x7cc2808503097a))) (q (q (w 0x1acc3578371069a 0x8dc35b84d7045e 0xafc23882ba83e7 0x84c0cc81f307ba) (w 0x1adc117854d09c2 0x6660678651046e 0x129c0c8819502a5 0x33c328819909ea)) (q (w 0x135c11782130d82 0x1c2067c2370d6e 0x54e05f8191052a 0x32c360813b0ca1) (w 0x129c298891702a6 0x8bc3598213093e 0x1ab411b86b709ae 0x6ac360413b819e))))) (q (q (q (q (w 0x33c356813b09e2 0xca416e855a819f 0x4ee22a85770cee 0x1b020a9c0cd02b1) (w 0x1b0c33884f10276 0x11bc1544159819e 0x33c36186710d82 0x245c05f85a10d72)) (q (w 0x84c0ac849f0a62 0x1adc26b822f0d66 0x14e436040cf846e 0xb9a067c0cf0d7e) (w 0x8820acc379076e 0x110c00940cf819e 0x66620889108027 0x110c0f583b5002d))) (q (q (w 0x17820f9c43d08a2 0x13c40d5421388ea 0x88615580ce8357 0x1a24110422f8d3e) (w 0x237c46881ca8443 0xccc112819704ca 0x33c00882aa8467 0x11441d4855a846f)) (q (w 0x97e017863c8477 0x1e9440983bb0465 0x95424a861b0666 0x9862a1872e8467) (w 0x1cba132c4d90466 0xaa619683330656 0xaae3a182a704c1 0x193c2e882c70461)))) (q (q (q (w 0x65c15585430e5e 0xaa41028a030776 0x23cc30d82650cbe 0x168c1388033092a) (w 0x13642d3827f04aa 0xe343a18171046e 0x11402682e6840b 0x200c101882284cb)) (q (w 0xb2c11842038d1a 0x3141018265135a 0x169c138803302a6 0x31605f823709b2) (w 0x95400280af062d 0x3160628260800b 0x115421280e10691 0x18042fd81688407))) (q (q (w 0x176c21f85770822 0x127c27883a3044e 0x245c1ff853107da 0xa7414f82030e5e) (w 0x197c15480c504d2 0x9542d182710066 0x8dc26c85a704fe 0x8143a1838d02e2)) (q (w 0xa2c1498168818b 0x54c19083a50aee 0x95439783330196 0x13642d384550e86) (w 0x982101c543046e 0x81406282030f4a 0x31613f838d02e2 0x30416f82c702ad))))))) (q (q (q (q (q (q (w 0x49404280f9138a 0x1c15982710066 0x9cc1f98874810b 0x3ee138803301f6) (w 0x179c07d85ab01a1 0x11942c9818a81a3 0xb7c00280a3057a 0x3f40cb808501a2)) (q (w 0x9c401986b10fde 0x13642d382550b46 0x1c1598543046e 0x7bc11d8016800b) (w 0x5742bb806908ee 0x21cc0b44069800e 0xb7c2db8501061e 0x150c002829d00d2))) (q (q (w 0xe340b880c5000e 0x1a62a0800584fe 0x33a042c28d019d 0x6fc06740a38342) (w 0x3c407a8586818b 0x2784022802481a3 0x16ec2e080d11046 0xf242614025806a)) (q (w 0x94c3734045897e 0x95401240fb8dca 0x1de03b80ce81fb 0x1e31e80070c7d) (w 0x1b9a0abc9b1019d 0x39c067418b800a 0x14e02980ce81cf 0x33a037c06f019d)))) (q (q (q (w 0x74406741978382 0x26604c80ce8343 0x42c0418559019d 0x3864a480e1020a) (w 0xc9a082c28911c1 0x136c3ae410b83d2 0xbd404241bf89a2 0x191c129863c810b)) (q (w 0x1f2c06741c18c7e 0x1f1406741d18112 0x81613f80ba8407 0xe3a0dec1bd019d) (w 0x150c2cb42278102 0x8ee15384cc8463 0xaca130c139068d 0x48408b42658272))) (q (q (w 0x3a60748246822f 0xc7a007c00f009d 0x1ec1c5404f8646 0x6600c80d8848f) (w 0x56204dc47b0135 0x24405c40d989b2 0x8e06480228123 0x33a05cc249019d)) (q (w 0x93c06741598496 0x92e26e80ce8493 0x33a122c245019d 0x1cc067407580ea) (w 0x1b603680ce80e7 0x33a0dcc1b9019d 0x74c06741a5834a 0x74e06284c2819f))))) (q (q (q (q (w 0x1a2007c00f0c81 0xab44d6424f8806 0x2622026c04d06a6 0xfb42ed8161072e) (w 0xdc42b83fd053a 0x5dc3b38727065a 0xde21e873b024a 0x141c11e83030cb5)) (q (w 0xdac2918529026a 0x13c41fe833506d2 0x2042ed83b307da 0x1924393839707ce) (w 0x7ac21e8709049a 0x1d9c092817706ae 0x11c408d416186a2 0x8f603680730c42))) (q (q (w 0x8f405584830839 0x56403f8055082e 0x1bcc0908471002a 0x12ac1fa80bb0d46) (w 0x8f6384824d0c92 0x138a011c0230125 0x8cc15088f3114e 0x5cc11e878304aa)) (q (w 0x4940bb876705f6 0x3440aa40238046 0x8f60be80708127 0x1f40ac80730155) (w 0xa2e06287a880fb 0x4042dd80030335 0xa7c15085950b22 0x6c4134826b13fe)))) (q (q (q (w 0x95413a82af04ee 0x40608782068007 0x1cba087c0c510dd 0x16414141b188e2) (w 0xb60e9802d1012 0xa5a103c5e9067d 0x91447442758a0a 0x38e03a80e2851b)) (q (w 0xb7a149c56f0cd5 0xa1214bc40302ce 0xa9e062840701de 0x73a067c1a5019d) (w 0x12c09841cf8542 0x23742ba4047808e 0x7242ba404b8f9e 0xa43dc41c98a06))) (q (q (w 0x92c26140298056 0x203c190402b818a 0x942154c6e90caa 0x282433083fd110a) (w 0xd34258879b0a62 0x1e4415e80ef083a 0x1bfa128c2a904aa 0x88437d42ab846e)) (q (w 0x1b7c24d841c8443 0x256a0c3c1f9030e 0x1d52156c46f0dc6 0x1cec33586f30466) (w 0x56410742b18ebe 0x20a051c0a300fe 0xc22037c06f00ea 0xb1400142b38b26)))))) (q (q (q (q (q (w 0xeec11d42bb8202 0xc24a833302a6 0xabe157825511e6 0xde215fc1f70ccd) (w 0xff401083ed063a 0x33401487b907fe 0xaca010c2710066 0xa61388033110a)) (q (w 0x24e01a80930b75 0x33603d80730149 0xace1ec83ab002d 0x67e479850f033d) (w 0x1d12161c4d305bd 0x1c5437942c9885e 0x426084806f0846 0x8462bb82110b05))) (q (q (w 0x2ea084c4230212 0x42608480fb0e0a 0x12642a087670575 0x954479812504a6) (w 0x84621182108577 0x186c08082c5055d 0x7c1088755092a 0x49412984db0576)) (q (w 0x1a405d410184aa 0x1c22080c1090202 0x153408086cb0422 0xee01d875e8203) (w 0x150415441018202 0x426379857708aa 0x58409082f50565 0xd5c1a881eb006e)))) (q (q (q (w 0x1504335802302ee 0xde08482530016 0x19dc22a83cf091d 0x58623785770b06) (w 0xd5c1a881530475 0x19ac01181770eaa 0x136c080803702c2 0x1d7a011c2530016)) (q (w 0x40408480230e0a 0x71c01a402389b6 0x19ac01081730f06 0xd624c85410ece) (w 0x1154162850104a1 0xac42bb83290cee 0x23cc138846f006a 0x8c01d84db04aa))) (q (q (w 0x115410f40238202 0x2ec12681c10aee 0x153401184290cbe 0xaaa011c10104a6) (w 0x4ec2a084f1099a 0x1b2c38487010022 0x352011c54d0046 0x97405a40358422)) (q (w 0xff419a858d0fda 0x17bc0f583ed0866 0x9c401984e504ea 0xfbc30a40378ba2) (w 0xcbc1f084b506f2 0xe9401b837b06fa 0xde2e882710066 0x6bc3f683570f09))))) (q (q (q (q (w 0x174401b80c90186 0xb1c138803300b6 0x47c04140378596 0x234122817911f2) (w 0x1f43428082816b 0x2d40a8807f02b2 0x440a5809b05d6 0x2d6162809b88de)) (q (w 0x13c426681150ea9 0x14403f80c9841e 0x8e404d856100a6 0x9fc32480b5060a) (w 0x14600887c70742 0x12541e981910479 0x1bcc10181150eaa 0x1c6c32440d584fe))) (q (q (w 0xbf401b81ff016a 0xde16382cb041a 0x14c03f81590191 0x1bbc324809b0ac2) (w 0x136c14e8011006e 0xa743e380d504fe 0xd626d803500a2 0xec01a827f0ecd)) (q (w 0x5a01ac023040a 0x1a1405480810116 0xf9c1f28016806f 0x25403981628077) (w 0x1744061868a80a3 0xbf4230886d00b6 0x9c401982cb05fe 0xd413f870880b7)))) (q (q (q (w 0xbc39d40238046 0x58439d40358c7a 0x1c14372408b8046 0x1cea04ac73b00d2) (w 0x22c04a409b84fe 0xcc04940238046 0x204c3c1825504e2 0x24e03980828117)) (q (w 0x4ba011c58f0045 0x25613880330232 0x5a051c4fb0145 0xce448f40a989fa) (w 0x30e12981a6816b 0x245c1ff83ed0639 0xa1206ac2e90193 0x92c261804500b2))) (q (q (w 0x15043354045818a 0xbbc22d801680b3 0x7bc07f80db0203 0x241c33585770652) (w 0x466011801108de 0x820a8c1250211 0x1e0c16b830310da 0x1264019815101fa)) (q (w 0x3520a8c4ab09b6 0x1e4407e80ef0666 0x7ec0b9805b0042 0x42406587b90f06) (w 0x49423780330956 0x4640a884db003e 0x61c32b401f8046 0x1c241948907058a)))))))) (q (q (q (q (q (q (q (w 0x7e011846f003e 0x35600f85410175 0x3ec06a80050175 0x484145401f803e) (w 0x8a06ac01f0046 0x3740834045808a 0x197c2ad82850012 0x7bc00983210a26)) (q (w 0x1cfc19980bb0aee 0x35436584db008a 0x1534129801f018a 0x30a004c0230022) (w 0xba2004c0090e42 0x162c1ef85c3045a 0x1a1c1f78579064a 0x954452875507fa))) (q (q (w 0x8404540138ece 0x136c1d280130932 0x4e33581770ece 0x7e03f81590155) (w 0x22fa022c0090229 0xd8c0cb806d023e 0x29403e851080ff 0x14403d8073069e)) (q (w 0xbac03f817d0106 0x245432480db0032 0x11426d88a502de 0x8c004827f08de) (w 0x2413f40198022 0x11604280228013 0x2600c80090175 0x1a200cc35500c1)))) (q (q (q (w 0x2402286e5120e 0x21c05488a2808b 0x1cbc0d8813b0892 0x15dc0f78045052e) (w 0x2401184ab0022 0x2404d80090e76 0x11622e89128013 0x24a028c1f90dbd)) (q (w 0xf2c4c9406180da 0x2420f82ad0a42 0x21e0d28398810b 0x2412d824301d1) (w 0x21420f84150022 0x17c0d040858012 0x24e3f688228117 0x1032042c47f0109))) (q (q (w 0xf1c358409b86de 0x2bc27140a58f72 0x8742b540a98b1a 0x12b42b540ab85a6) (w 0x31442940af8aca 0x35608285de8187 0x74206ec5b90701 0xb2421f406d80da)) (q (w 0xb34252804a81d3 0x28e16080a28097 0x7c02a811b00c1 0x156008801502b2) (w 0x33445b88330105 0x2460478091019b 0x524053807d03e1 0x1fec2d9815f028e))))) (q (q (q (q (w 0x24400b8081051a 0x1f6008844902fe 0x7c2048c4710199 0x51c0a48061003e) (w 0x1fec00b808102be 0x5fc048808d011e 0x236008844900fe 0x234047c24d0c8d)) (q (w 0x7bc07f8100811b 0x11bc0b083290aee 0xada048c01101b6 0x1cc04e40a7848a) (w 0x1ce008861f00f6 0x276383822f0edd 0xd74041822b019d 0x74c0e28681097e))) (q (q (w 0xcd41f540cd818a 0x33612580cc819f 0x118a06dc01110f5 0x266409b40fb86a2) (w 0xa207fc2d30436 0x40616688ed01ea 0xb6a083c01103e1 0x443fd41098022)) (q (w 0x46e00882788233 0x2ca09bc011051d 0x442d940b38022 0x51e00883108277) (w 0x1af200ac0110029 0x4401641498022 0x460088098805b 0x23a04cc4710029)))) (q (q (q (w 0x19a4238808d00fa 0x2742ae83f508aa 0x1dc203ec5430e72 0x1f63b7807d0122) (w 0x4fc09e80d300dd 0x1f6483807c80df 0x29c08c8611020d 0x23e29c807c811b)) (q (w 0x72048c19d0dc9 0xb200ec07d011e 0x257c25f81e30a2a 0xa02016c24b018a) (w 0x27ca03ec0c505c2 0xfc05e8343034a 0xfe3e88061023a 0x1d4c01f80a30165))) (q (q (w 0x6fc07286f108ba 0x60c32382630d32 0x1dbc0b3875d013a 0x743a386690ee2) (w 0x59c3ae85030b6e 0x1dc400e87470ede 0x23e2c78706807f 0x1bc43b7801d00d1)) (q (w 0xfe3b7803f0e0a 0x1a4a051c1390e71 0x148c294850b012e 0x23ea04bc195093a) (w 0x34e1fc84930762 0xbec06985430b09 0xcac2278425013a 0x15dc3b740d3807e)))))) (q (q (q (q (q (w 0xfc2278425030a 0x743a380a301a6 0x6f4114401d8446 0x91a01fc7d10106) (w 0xfc124807300c2 0x56c3d5403f8fa2 0x1a92039c7ab023a 0xa8c2e181dd036a)) (q (w 0x34407885dd0b16 0x7ec138803302aa 0x24e1c4809281a3 0xe94135868701a1) (w 0x24c2e840d184aa 0x3fa049c2710066 0x24a069c255043a 0xb34163876b08c2))) (q (q (w 0x1fbc18381f5042a 0x102a072c2d70616 0x9c06088f703fa 0x7412a87ef04d2) (w 0x292013c2710066 0x16d412a84d301d6 0x17441e2801d0a06 0x95407582710066)) (q (w 0x140c2da84d30cfa 0x7dc2e540a5803a 0x18c023837681d7 0x6440458134808f) (w 0x334016408b84d6 0x33616f875e805b 0x51407c84610221 0xfc446b40f184aa)))) (q (q (q (w 0x162420783df07c2 0x208c10c804d06ee 0x3e44e280c1025a 0x3fe00e84db028a) (w 0x3bc09783951045 0x1dcc069847110e2 0x136c23082d7046e 0x51c3794107803a)) (q (w 0x2fc20085430142 0x3bc00b812f0896 0x212c290841b08da 0xf40d040a1883e) (w 0x314124868100ba 0x1d7c3798649082a 0x24641bb805f0a86 0x136c08380a1069a))) (q (q (w 0x77a01ec41f003a 0x1d7c20a89790aa6 0x1761ee841f046e 0xa24049403d807a) (w 0xa440728029057e 0x7426d846105ae 0x41e2a180f28143 0xf410083f50142)) (q (w 0xf41ee8992807b 0x4b404b87b8807b 0x269c13b837705a2 0x14843aa80ef069a) (w 0x1dcc238854710e2 0x7426d8255046e 0xfd408340978402 0x28402e80968143))))) (q (q (q (q (w 0xfe4175405d8402 0x150c2c289930c92 0xbec20f801d0a9a 0xf601e805d02f6) (w 0x32c07e80d10f05 0x1cea04bc22100bb 0x17616b809700ba 0x156c04884fb0211)) (q (w 0x40c14e83ef0632 0x194031812f0086 0x9b2048c0cb026a 0x242050c2bf0cb2) (w 0x160405686350492 0x1c02048c0cb127e 0xf8404d405180a2 0x7cc048409b87be))) (q (q (w 0x884065813500c6 0x14d4124808a8123 0x229449f83fd0c92 0x1cec062802d0196) (w 0x144048875f0de6 0x1cf202ec03d00ba 0xa414f82a100b6 0x118416b80e50202)) (q (w 0x18f2014c01d09b6 0xbe22a802f00f2 0x16fc0c4860101d1 0x245c1cf819b0b76) (w 0x13dc1f7867f07fa 0x33c023810304b2 0x11e065801d09b6 0x11c03180650135)))) (q (q (q (w 0x32c09781350a1e 0x16c017873a80b7 0x17601e805d0052 0x136c1108021012d) (w 0x11c4009408b803a 0x4e00e808b0e76 0x150405681ab0345 0x22e00e84db0442)) (q (w 0x22c3af80c30de5 0x72a009c01300a2 0x89405a899907be 0xa8404980250fee) (w 0x1e0c01083a505fe 0x5cc06584db04aa 0xe743be4025803a 0xff41ff82ff0606))) (q (q (w 0x2834045c0cb10ae 0x9400e84db0dea 0x5401d801e8123 0x11c422485410c82) (w 0x7b204bc3330127 0x17c04b8371069a 0x136c050804713c2 0x94065817b003a)) (q (w 0x3c03040478122 0x5ec04985410c82 0x3c19980c8801f 0x97c0658091008e) (w 0x78c4af400f82f6 0x1bcc12580c5002a 0x22c0128471114a 0x1dcc3af873b0c92))))))) (q (q (q (q (w 0x5ec00e84db001e 0x3e01e805d0026 0x3e0078497068d 0x5a009c2d70201) (w 0xd8400ac03b044e 0x63c044806d075e 0x4bc02180ef053a 0x10403d8624804b)) (q (w 0x30409d8593014e 0x18401280bf018e 0x18fc00986e70fa2 0x1bf438881d900f2) (w 0xc6a012c44d03ca 0x42c06980ab0aaa 0x1244428217007b 0x1f8c16688ed0932))) (q (q (w 0x7426d8255000a 0x1d240f286fd0e22 0x2f403d808c800b 0x7c059811d022e) (w 0x1f4403084590076 0x2341c780bc808f 0x5c01d8081003e 0x184023847508d6)) (q (w 0x18fc00286e70fa2 0x1bf43a0802502f6 0x16a002c74903ca 0x15040b840178052) (w 0x1cbc00b808b0666 0x1d240f286fd000a 0x136c007874b0e22 0x8dc3814005803a)))) (q (q (q (w 0x2c3b587670f66 0x1bf2007c4eb09ce 0x3c002401783ca 0x96442780a8800b) (w 0x171404a86150366 0x4142e885df0b7a 0x4bc021806300ca 0x140c00e84db026a)) (q (w 0x3cc02580a4804b 0xfd400e84db0a86 0x9c0834029883e 0x136c01481db01d6) (w 0x9e1fa8503003a 0xf7c1f0801b0f9d 0x136c14d81e90216 0x1cec01782208037))) (w 0x10c07580248053 0x6c01380290196 0x9e281801d09b6 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,66527433515093),(1,144296839413377551044330620662847837159448),(2,9371630592668677349401),(3,1139528367697166352),(4,17114497145),(5,7181353014),(7,17046528086),(8,106115557154868),(9,38387305775272318627741721),(10,981897978196328583),(11,139102582915136),(12,57180443254791),(13,38387859362268505130418223),(14,983093),(15,114360820310152),(16,3911178164720607076357),(17,140203169316985),(18,172881056756082024386821000795705355477012),(19,4361032533595422264151196096004121),(21,127008962560183),(22,1144041314314625207),(24,103363288014900),(25,1491011),(26,14227767312),(27,8043717261626612711559),(28,8117526742175692423301),(29,14631444625),(30,2576165633193640735768686746837039),(31,117110941868177),(33,25994340362177373765050388),(34,4523239812106692031279054350131204),(38,1764745442952505436582666146332690),(39,252565763055637102942576877574),(40,968379479846551606),(41,11611185204),(42,8486502191235130122385),(43,8523143416771930259504),(44,15369175064),(48,9799082121),(52,16980295735),(53,11610923060),(55,14496768150),(56,103365100077108),(57,17114259588),(58,10268778629),(59,10268844169),(62,15503728823),(63,127008022601863),(65,9798992004),(66,17114521721),(67,1031441422388101253),(71,140204376522816),(76,118209782317201),(78,16643981376),(79,4686017986907825692697),(81,136353669906519),(82,314468810313023917297953505305),(86,16980123831),(87,38387453479834795056046100),(89,999899734134145169),(91,10268893316),(92,12953460909),(93,16913187028),(98,15503646887),(102,15436791910),(106,38387453533877441365655596),(107,548888),(108,4464566976134622248968),(109,17114341559),(110,10662695505647880470594),(111,10000310324),(112,14497259673),(113,14295441541),(115,11074052148),(117,60480119349293),(118,16980090932),(120,30830818430909684950237209),(121,138544237150262),(125,12913184774591148113991),(127,2555846084179257404945317226618905),(130,69826370838587),(132,12953575596),(133,69827176636463),(135,140203236270263),(137,571992890495148049),(138,1876020),(141,12685000756),(145,118209782145156),(149,983092),(155,12819292332),(157,1139531663681945745),(160,118757524570164),(161,216060074876946),(162,3763527634444456501268),(164,106115154411686),(165,14429610036),(166,572013781216280623),(167,688180),(171,130857387729079),(174,1144053409075879989),(178,9334737104521325355032),(180,1144031967324389497),(181,1035945576267456614),(182,1744948),(183,16911859736),(186,76170444067899766597582901),(190,10000318516),(197,1139536064413089878),(198,32038895686787773938122796),(199,990909028627521670),(201,77380660763244850986803225),(204,572014332851380292),(207,9683596925540302181300654338264861039510209855492),(208,96768164659336),(211,963886881442832470),(212,139654017630414),(215,17614360242809067532637432951517421589),(218,1324114368627269638),(219,47284637663286),(220,12282355879),(221,76774980764688875527520398),(225,127005875363990),(228,6752183940747769995334),(230,1315079681447600149),(231,35738289086509),(234,2064504),(235,138550747259012),(240,38085258972461381534007340),(242,139102583791702),(243,571990141984759834),(244,69827109052463),(257,14429905031),(259,123314270973865654329868292),(260,69825095983126),(261,17614319682941620644715046134954008596),(265,140752254001297),(272,139102448681024),(273,249),(280,139102583701558),(281,31435871794169838010015769),(282,4058752106315032969261),(283,2072769),(289,17114554581),(290,11879702673),(292,12953460881),(293,15638257893),(295,16979255351),(297,8120885333),(303,139102448680976),(304,712771),(306,876631),(307,990895281846394932),(311,270246217769164845),(317,220690127113060369),(318,257522661627167861782427672585),(319,2072628),(323,66527634972742),(329,10201235480),(330,12953559092),(331,1139494275454263349),(332,69825901379671),(338,2028451430121150961235472767041540),(339,1040432127760121943),(341,139103522553920),(346,4686017986905208365093),(348,468430992672481327),(350,34088551882759),(353,1139537163924217961),(364,66527366406229),(371,544991085953859592),(390,140752388268240),(408,144297005587169337887797071298041693143044),(418,125358554316997),(428,4058752127208035393543),(441,69825901404247),(450,1144034166146474110),(452,32040297616812779986280454),(457,7896134314484615553175),(464,35738154639377),(466,30238247649287),(467,140752388202693),(471,14698070158),(479,15089819494548301324294),(480,8523538511),(481,4649047937566741291033),(486,15089733919008555704326),(514,21103644531931258745119282851337019396),(538,52232909922324),(548,16980336855),(579,6752197451546652106839),(592,14430150839),(602,32039855016571994387267604),(604,29140346839060),(639,60480119504941),(654,56631627538470),(687,35738154803232),(697,572023680042573869),(698,572014334193483838),(700,6778675277),(709,1769950938648330244),(712,1751958533056086060),(730,69826370822199),(731,60480052568151),(739,35735805788177),(742,1769972931565568044),(744,1783483730447679532),(746,1819512527466643500),(747,262472003637517751442032934956),(749,3911128627875028762690),(753,9371981942711529709673),(762,544996034964398118),(769,2576128489248662484058608253460501),(772,3318111),(778,1787965337627672585),(780,32040039506532928642973762),(782,32039153918684608174850087),(783,990909028627521669),(806,113812205387921),(807,14647097636781151133702),(823,69825901404230),(856,32989040254996),(887,35738288857105),(903,1144039658134085701),(964,69827176489022),(977,544996034964226096),(985,572024230267854903),(999,69825901346878),(1000,14295687315),(1009,571992890495352870),(1027,1026926273861558336),(1031,1026920776303419446),(1036,35738288914449),(1041,30240126844950),(1055,4058752127208035762198),(1063,495453140528439334),(1064,12282282137),(1068,454899300049461268),(1072,6752183940747769995358),(1077,8781474434586324025489),(1088,495453140528324646),(1090,34088551653395),(1102,83572548050968),(1106,138553766617157),(1108,69825968529475),(1114,7181500496),(1123,468430992672809039),(1126,69825297129531),(1130,9371914347487110922366),(1142,571992890495377430),(1145,463906499438460975),(1154,14497276057),(1155,1761433),(1162,57179168251921),(1163,55531042127892),(1164,57179302469649),(1170,60480119382033),(1181,571992890830938160),(1183,17593863929873),(1188,118761551241366),(1193,84122706968597),(1199,1144041864204501158),(1203,69826370871355),(1225,14430150864),(1233,572017629976780822),(1234,382851053470777349),(1238,30830043577577798159613956),(1241,32038674285319895036256262),(1250,391847256133115929),(1264,382835107062530056),(1273,7231862348606625349765),(1281,468430992873914404)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2720983 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0x7425c82b504d9 0xbe2a387548053 0x11e00e85730a86 0x21ac077864d0351) (w 0x4cc12282f10372 0x2fc06086150276 0x6c25580250ba2 0x115400e84db1152)) (q (w 0x94075855e804b 0x259c49286e70c7e 0x1d240f286fd0026 0x7426d88a9004e) (w 0x1cea009c0050a06 0x6342b340258442 0x354134852f04ae 0x3ea013c503014a))) (q (q (w 0xb343d985750aaa 0x187425940498a06 0xbfc3c4404b8962 0x12c299852b04d2) (w 0x2bc2ea86090092 0x140c26d802712ce 0x6da013c01d0036 0x150c12f404b814a)) (q (w 0x12c0bd88ed01e6 0x9e01380cb024e 0xf8c01480cb0069 0x9c27f80eb008e) (w 0x22a4281801d09b6 0x4c002801d09b6 0x9e0dc82808027 0xa200bc0170e91)))) (q (q (q (w 0x8dc385402981d6 0x1bd412a819e808f 0xa7c224838500aa 0x10c3258065008e) (w 0x12ac49f8135025e 0x10e3a584710e56 0x11e06585430e79 0xbfc44240438086)) (q (w 0x8cc35883a5054a 0x15412f86f50042 0x11c422483851326 0x1cac00e84ab09b6) (w 0x1c2c0bd864b008e 0x1dcc0218773046e 0x4e00280130e96 0x1cd2010c5030051))) (q (q (w 0xdb4139899313c2 0xa1c2b384b307ba 0x2c3a1876b116a 0x4c27584e709d2) (w 0x1600e84db000a 0x7404285430e91 0x16002801d0012 0x14bc085820b005d)) (q (w 0x2ec130826504d2 0x1dcc03e87090806 0xebc00a400b803a 0x187c0c781d70112) (w 0x84c030800b053a 0x171c324844f0fa2 0x1bcc03e87090b0a 0x2ec066854d028a))))) (q (q (q (q (w 0x7400282970806 0x1a404f87728017 0x150c3b940138806 0xa62018169002b) (w 0x9a408581051365 0x22041ac85330a56 0xa428182990042 0x136c132800b0026)) (q (w 0x602005c01d000a 0xddc00c83e101ba 0x7a409689ad009a 0x271407882091046) (w 0x30406384db01f2 0x741e0826104ca 0x19c22f83308027 0x1d5432482a707c6))) (q (q (w 0x4c379802d007e 0x99406080c709b6 0x7406683c104c2 0x4e38484030176) (w 0xc3200cc5470175 0xb61ee83e1008a 0xbe06080c70809 0x1d52016c02d0661)) (q (w 0x180c104802d0032 0x4c17d8585005e 0x100c2a682970176 0x2c06080c709b6) (w 0xa41e0826104ca 0x81a009c01d000a 0xd6441f83cd0252 0x4c1a9850306e6)))) (q (q (q (w 0x1400082610052 0x2c063801d09b6 0x4e07f80f08017 0x7c059803903ad) (w 0x11dc3e8803b00c2 0x171c3248243089e 0x514379810f0e12 0x33400580090a86)) (q (w 0x6600e80050806 0x15f40c980db0de5 0x21c0eb80b28053 0x1f4401d8061003e) (w 0xf0c37984770486 0x242a1855d0eaa 0x3dc4d9402d803a 0x82c13e829f0262))) (q (q (w 0xa438483c310b2 0x12542db851d0a0e 0x984132855d005a 0x136c1a989190c92) (w 0x6400e80090a86 0x78200cc0050016 0x249440c82a1053e 0x7426d817b0742)) (q (w 0x5d403d81d6805b 0xec030801f0166 0x113c23b82430fa2 0x1c240168649003f) (w 0x157400986f3021e 0x2fc13082650a86 0x7420180cd0012 0x4e00580050032)))))) (q (q (q (q (q (w 0xa41e1801f0de5 0x7400485430aba 0x4c1a989190c92 0x150c26d8019017e) (w 0x74002800b0012 0x154224803a800b 0x8dc335400b88e2 0x7200cc0050027)) (q (w 0x10e40a1401f807a 0x23342e186b10162 0xe240da829f03ce 0xb340e782bd003e) (w 0x16200fc2550fc6 0x6642ed4029800a 0xccc2bc83ed07fe 0x35c0148661122e))) (q (q (w 0x214336866509b6 0x14250865d003a 0x4ec0f180988053 0x8fc02b402d88aa) (w 0xccc016889d0c5a 0xa405f85410cc2 0x195406284a10cba 0x136c06b866b003e)) (q (w 0x6432b86630cca 0x1432f80850cda 0x5943354019803a 0x12200cc0050032) (w 0x8d42ea87cf0c12 0x199412a88f3059a 0x136c009865712ce 0x197c042866d0a06)))) (q (q (q (w 0xa600c8005003a 0x195433584ab0015 0x195c492862d0052 0x21433685030026) (w 0x7426d80190cbe 0xb64149400b800a 0x2c00e80050032 0x1dcc0428748800b)) (q (w 0x4e11886f28017 0x24ea00cc55508c5 0x1cf2014c2a104de 0x69c37e402d8012) (w 0xe64838004805f 0x1201ec4db0039 0x1d240c580c510a2 0xba01fc0390e82))) (q (q (w 0x70a021c01d0a8e 0xac4af85150726 0x92c00280c502ae 0x49406b801e8057) (w 0x1b9c01e80050e86 0xfc3a0855d0056 0x1d2c2a38008803f 0xfc00e8043003e)) (q (w 0x108c4828004803f 0x2ea00fc005003e 0x1094070402b82ba 0xaa01fc005007b) (w 0xfc00f855d0806 0x94c01e802c8057 0xac01ec005003a 0x2524002402b803e))))) (q (q (q (q (w 0x5ac21280e3016e 0x7400f84030056 0x4a00fc4ab000a 0xae01f80bb049e) (w 0x1401584d3090d 0x7400f80cd007a 0x174432784b48057 0x14ac2968555118e)) (q (w 0x140c3c487cf12ce 0x1d0c002812501ae 0x1d0412a814d0052 0x8c3a582cd057a) (w 0xac397801d003e 0x132c0014029807e 0x14092814d0052 0x9543a087430e5e))) (q (q (w 0x8c015874b059a 0xe00e801f007e 0xef421a80210bad 0x4340e4886112a6) (w 0x1cbc09280d70036 0x1428189670e86 0x24940038077003a 0x140c00180130176)) (q (w 0xac3a58741000a 0x7400f803f0046 0xfc05d801f0586 0x74015802f003a) (w 0x5b4001c039007e 0x1e26783c2800b 0x45200dc00304fd 0xc035401d8006)))) (q (q (q (w 0x860018070803f 0x4aa011c00301d9 0xc08d40298006 0xbe00180308057) (w 0x53a018c0030295 0xc14a40398006 0xfe001816e807b 0x37a021c00302f9)) (q (w 0xc13340458006 0x12600180e6808f 0x502025c00300a5 0xc0e6404d8006) (w 0xe001801080a7 0x18342c583bf1349 0xef430c84630c0a 0x14ac29685550962))) (q (q (w 0x159c44287cf01ea 0x6ea008c5031346 0xb439c40558112 0x47c02a8036805b) (w 0x115401d80470106 0xc403084490046 0x7c09b403788e2 0x48401882830106)) (q (w 0x424189401f8406 0x12c0d0403b807a 0x6c01f40478172 0xec025802080ab) (w 0x1bea01dc03d0086 0x6c384404b800a 0x16611b86f280af 0xb3437780370c81))))))) (q (q (q (q (q (w 0xbec2ae86e90eaa 0xe9c1a2405b803a 0x10c041804913e6 0xc43af806100fe) (w 0x1401a801108e2 0xbec2ae85850c92 0x7402a8113059a 0x135400780330036)) (q (w 0x462ae805500b6 0x203c48a80370c69 0x4437980050dca 0xbec2ae805b09aa) (w 0x191a008c01d00aa 0xbec2ae8113006e 0x4402a86f103aa 0x1d22008c223003e))) (q (q (w 0x195a008c0110036 0xd601f8237120e 0xfe00e82ab0ea9 0x1f3c2b383bd0031) (w 0x6bc13d40198a06 0x17342ec82410096 0x280c029813080b7 0x14e3d1836906da)) (q (w 0x140c00b803500b6 0xae42c885bb0cde 0xfc2b984c9092a 0xf4189405b8022) (w 0x9cc02d80530472 0x18242dd8019058a 0xae42da85d50b22 0x15cc24a8017006a)))) (q (q (q (w 0x213c337855d001e 0x140c008803f0992 0x3c02c86de801f 0x18da007c0110066) (w 0x12c4038915006e 0x135400b80350e12 0x742ae8011007e 0x92403f803a8033)) (q (w 0x9445289150c92 0x6411b875f000a 0x13540078017006a 0x27400e8011007e) (w 0xbc023400f8022 0x48c02b80030292 0x140c2fa4003850a 0x144056875e8033))) (q (q (w 0xc0d680c50032 0xfc04e800f04e2 0xe1118011002e 0x3e00182530071) (w 0x1400780a30005 0x3c29c81d48007 0x21433640038006 0x2a007c0030cbe)) (q (w 0x4a005c0030a86 0x1540058403000e 0x6c3b940078006 0xc00380090017) (w 0x1d446a40078052 0x46211804d00de 0x1d2a009c2f3004d 0x242f18001003e))))) (q (q (q (w 0x1c2558005005a 0x82000c01d0006 0x1dc200bc0430056 0xc003800100e6) (w 0x3402480168033 0x43b880130032 0xb2000c003000e 0xb9a003c003000a)) (q (w 0x19c2e380d9009e 0x20c020807f0c96 0x43b0870f0062 0x7400187570e96) (w 0x1d2c008800e8003 0x114010400d8006 0x1dcc00080230092 0x6001800d000e))) (q (w 0x94c00180150059 0x1400440018002 0x6c3b740018002 0x2a000c2230002) (w 0x2404740038006 0x4001800707ea 0x446 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1_H4_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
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
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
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
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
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
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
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
  intro h20 h28 h36 h44 h56 h58 h59 h62 h64 h78 h79 h92 h100 h112 h120 h122 h188
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u15 := (R u79 Z724 79)
  have u80 := (R u112 (R u79 (R u78 Z807 78) 79) 112)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u48 := (R u112 Z2435 112)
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
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2720983 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u85 Z1104 85),(R Z2165 u105 105),Z3747⟩,⟨(R u78 Z288 78),(R (R (R Z1389 u89 89) u92 92) u123 123),(R u79 Z2428 79),Z3990⟩,⟨(R Z534 u15 15),Z1614,Z2806,Z4072⟩,⟨(R (R (R Z801 u14 14) u15 15) u48 48),(R u37 (R Z1888 u5 5) 37),(R u112 Z3306 112),(R (R (R Z801 u14 14) u15 15) u48 48)⟩⟩,⟨⟨(R u1 Z38 1),(R u21 Z1144 21),(R u112 Z2255 112),Z3854⟩,⟨Z392,Z1511,(R (R Z2563 u58 58) u178 178),(R Z4013 u62 62)⟩,⟨(R u79 Z557 79),(R u37 (R u1 Z1666 1) 37),(R u56 Z2863 56),Z4094⟩,⟨Z922,(R u37 Z1911 37),Z3412,Z922⟩⟩,⟨⟨Z88,(R Z1203 u20 20),(R u112 Z2356 112),Z3910⟩,⟨Z462,(R u78 Z1546 78),(R Z2643 u113 113),(R (R Z4032 u20 20) u62 62)⟩,⟨(R (R Z617 u80 80) u92 92),Z1756,(R u122 (R u121 Z2977 121) 122),Z4126⟩,⟨Z972,(R u37 Z1971 37),Z3498,Z972⟩⟩,⟨⟨(R u36 Z148 36),Z1288,Z2399,Z3932⟩,⟨(R u78 Z498 78),(R u79 Z1585 79),(R (R Z2699 u100 100) u120 120),Z4051⟩,⟨(R (R u78 Z723 78) u80 80),Z1810,Z3227,Z4153⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u56 (R u36 Z2023 36) 56),Z3604,(R u21 (R Z1059 u5 5) 21)⟩⟩⟩,⟨⟨⟨(R u1 Z15 1),(R u85 Z1110 85),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3755⟩,⟨(R u79 Z331 79),(R u21 Z1449 21),(R u112 Z2478 112),Z3996⟩,⟨Z542,(R (R (R Z1631 u28 28) u64 64) u160 160),(R u56 Z2814 56),(R Z4077 u62 62)⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1892 101),Z3318,(R u21 (R u1 Z847 1) 21)⟩⟩,⟨⟨(R u1 Z44 1),(R u85 Z1158 85),(R Z2273 u100 100),Z3871⟩,⟨(R Z404 u80 80),(R u78 Z1529 78),(R Z2590 u113 113),(R Z4017 u20 20)⟩,⟨Z567,(R u101 (R u65 Z1692 65) 101),(R (R (R u56 Z2885 56) u64 64) u184 184),(R Z4100 u62 62)⟩,⟨Z932,(R u101 Z1934 101),Z3424,Z932⟩⟩,⟨⟨(R u1 Z102 1),Z1219,(R u78 Z2365 78),(R Z3916 u62 62)⟩,⟨Z474,Z1557,(R u56 Z2648 56),Z4036⟩,⟨(R u79 (R u78 Z647 78) 79),(R Z1761 u100 100),(R u122 (R u121 Z2981 121) 122),(R Z4131 u62 62)⟩,⟨Z1016,(R Z1983 u167 167),Z3505,Z1016⟩⟩,⟨⟨(R Z162 u20 20),(R (R (R Z1311 u28 28) u58 58) u154 154),(R u112 Z2411 112),Z3937⟩,⟨(R u78 Z503 78),(R u79 Z1589 79),(R u37 (R u21 Z2719 21) 37),Z4057⟩,⟨(R u79 Z767 79),(R u36 Z1819 36),(R (R (R Z3234 u59 59) u64 64) u191 191),(R Z4159 u62 62)⟩,⟨(R u85 Z1066 85),(R (R Z2060 u100 100) u120 120),Z3641,(R u85 Z1066 85)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1129,Z2201,Z3773⟩,⟨(R u79 Z344 79),(R u21 Z1462 21),(R u112 (R Z2486 u80 80) 112),Z4002⟩,⟨Z546,Z1647,Z2849,Z4083⟩,⟨Z883,(R u101 Z1898 101),Z3323,Z883⟩⟩,⟨⟨(R u65 Z64 65),(R u85 Z1169 85),(R u37 Z2284 37),(R Z3900 u20 20)⟩,⟨(R u1 Z411 1),Z1537,(R (R Z2615 u59 59) u179 179),(R Z4021 u20 20)⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R u36 Z1724 36),(R u57 Z2926 57),Z4116⟩,⟨Z956,(R u101 Z1941 101),Z3449,Z956⟩⟩,⟨⟨(R u65 Z117 65),(R Z1231 u120 120),(R u112 Z2369 112),(R Z3922 u20 20)⟩,⟨(R Z481 u14 14),Z1566,(R u56 (R u36 Z2653 36) 56),Z4042⟩,⟨(R u78 Z705 78),(R u36 Z1771 36),(R u122 Z3092 122),Z4143⟩,⟨(R Z1036 u92 92),(R u101 Z1988 101),Z3521,(R Z1036 u92 92)⟩⟩,⟨⟨Z178,Z1341,(R u112 (R u79 Z2415 79) 112),(R Z3982 u20 20)⟩,⟨Z515,(R u79 Z1596 79),Z2753,Z4062⟩,⟨(R (R u79 Z771 79) u80 80),(R (R (R u36 Z1839 36) u44 44) u164 164),(R (R Z3260 u123 123) u125 125),Z4166⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u57 Z2076 57),Z3663,(R u85 (R Z1075 u69 69) 85)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u21 Z1140 21),(R (R Z2219 u105 105) u123 123),Z3817⟩,⟨(R Z376 u136 136),(R u85 Z1487 85),Z2541,Z4007⟩,⟨(R u79 Z551 79),(R Z1656 u80 80),(R Z2854 u120 120),Z4089⟩,⟨(R Z904 u20 20),(R u37 Z1906 37),Z3328,(R Z904 u20 20)⟩⟩,⟨⟨(R u65 Z69 65),Z1182,(R u37 Z2291 37),Z3904⟩,⟨(R u65 Z437 65),Z1541,Z2626,(R Z4027 u20 20)⟩,⟨(R (R Z612 u80 80) u92 92),Z1729,(R u122 (R u121 Z2973 121) 122),Z4121⟩,⟨Z967,(R u37 Z1960 37),Z3475,Z967⟩⟩,⟨⟨(R u65 Z129 65),(R u57 Z1245 57),(R u78 Z2374 78),Z3926⟩,⟨(R u78 Z491 78),Z1580,(R u36 Z2661 36),Z4047⟩,⟨(R (R u78 Z718 78) u80 80),Z1785,(R Z3129 u62 62),Z4148⟩,⟨(R u21 Z1044 21),(R u101 Z2000 101),Z3546,(R u21 Z1044 21)⟩⟩,⟨⟨Z247,(R (R (R Z1365 u28 28) u59 59) u155 155),(R u79 Z2421 79),Z3986⟩,⟨Z522,Z1601,Z2796,Z4066⟩,⟨(R (R u79 Z775 79) u80 80),(R (R (R u36 Z1844 36) u44 44) u164 164),Z3294,(R (R u79 Z775 79) u80 80)⟩,⟨(R u21 Z1080 21),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3670,(R u21 Z1080 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u85 Z1105 85),Z2170,Z3749⟩,⟨(R Z296 u69 69),(R (R (R Z1390 u89 89) u92 92) u123 123),(R u112 Z2466 112),Z3991⟩,⟨(R Z538 u15 15),Z1620,(R u56 Z2811 56),Z4073⟩,⟨Z830,(R u101 Z1889 101),(R u112 Z3309 112),Z830⟩⟩,⟨⟨(R u1 Z39 1),(R Z1154 u151 151),(R u112 Z2256 112),Z3865⟩,⟨(R Z400 u80 80),(R (R Z1524 u14 14) u62 62),(R Z2564 u178 178),(R Z4014 u62 62)⟩,⟨Z558,(R u37 (R u1 Z1672 1) 37),(R (R (R u56 Z2880 56) u64 64) u184 184),Z4097⟩,⟨Z923,(R u37 Z1913 37),Z3413,Z923⟩⟩,⟨⟨(R u1 Z90 1),Z1213,(R u112 Z2358 112),Z3911⟩,⟨Z463,Z1548,(R (R Z2644 u113 113) u123 123),(R Z4033 u20 20)⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),Z1758,(R u122 (R u121 Z2978 121) 122),Z4127⟩,⟨Z980,(R u37 Z1972 37),Z3500,Z980⟩⟩,⟨⟨(R u36 Z150 36),Z1296,(R (R Z2404 u15 15) u48 48),Z3933⟩,⟨Z500,Z1586,Z2700,Z4052⟩,⟨(R u79 Z761 79),Z1811,Z3231,Z4156⟩,⟨(R u85 Z1060 85),(R u56 (R u36 Z2030 36) 56),Z3608,(R u85 Z1060 85)⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u85 Z1111 85),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3756⟩,⟨Z333,(R u21 Z1452 21),(R u112 (R Z2483 u80 80) 112),Z3997⟩,⟨(R u79 Z543 79),(R (R (R Z1632 u28 28) u64 64) u160 160),(R u56 Z2815 56),Z4078⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1894 101),Z3319,(R u21 (R u1 Z849 1) 21)⟩⟩,⟨⟨(R u1 Z45 1),(R u85 Z1159 85),Z2276,Z3872⟩,⟨(R Z405 u80 80),Z1530,Z2594,(R Z4018 u20 20)⟩,⟨Z570,(R u101 (R u65 Z1698 65) 101),(R u57 Z2923 57),Z4101⟩,⟨Z934,(R u101 Z1935 101),Z3427,Z934⟩⟩,⟨⟨(R u1 Z103 1),Z1220,(R u112 Z2366 112),Z3917⟩,⟨Z475,Z1558,Z2649,Z4037⟩,⟨(R u79 (R u78 Z648 78) 79),(R Z1762 u100 100),(R u122 (R u121 Z2982 121) 122),Z4132⟩,⟨Z1022,(R u101 Z1985 101),Z3506,Z1022⟩⟩,⟨⟨Z172,(R (R (R Z1312 u28 28) u58 58) u154 154),(R u112 (R u79 Z2412 79) 112),(R Z3938 u62 62)⟩,⟨(R u78 Z504 78),(R u79 Z1591 79),(R u37 (R u21 Z2720 21) 37),Z4058⟩,⟨(R u79 Z768 79),(R u36 Z1822 36),(R (R (R Z3236 u59 59) u64 64) u191 191),Z4160⟩,⟨(R u85 Z1068 85),(R u57 Z2067 57),Z3644,(R u85 Z1068 85)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u21 Z1130 21),Z2214,Z3774⟩,⟨(R Z349 u69 69),(R Z1470 u157 157),(R u112 (R Z2487 u80 80) 112),Z4003⟩,⟨Z547,(R (R Z1653 u80 80) u92 92),Z2850,Z4084⟩,⟨Z900,(R u101 Z1901 101),Z3325,Z900⟩⟩,⟨⟨(R u65 Z65 65),(R u85 Z1170 85),(R u37 Z2285 37),Z3901⟩,⟨(R u1 Z414 1),(R u78 Z1538 78),(R (R Z2616 u59 59) u179 179),(R Z4023 u20 20)⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R u36 Z1726 36),(R u57 Z2927 57),Z4117⟩,⟨(R Z957 u20 20),Z1957,Z3469,(R Z957 u20 20)⟩⟩,⟨⟨(R u65 Z118 65),(R Z1232 u120 120),(R u112 (R u78 Z2370 78) 112),Z3923⟩,⟨(R u78 Z486 78),Z1571,(R u36 Z2655 36),Z4043⟩,⟨(R u78 Z714 78),(R u36 Z1773 36),(R (R Z3103 u92 92) u123 123),Z4145⟩,⟨(R Z1037 u92 92),(R u101 Z1995 101),Z3522,(R Z1037 u92 92)⟩⟩,⟨⟨Z179,Z1358,(R u112 Z2416 112),Z3983⟩,⟨Z516,Z1597,(R u56 Z2765 56),(R Z4063 u62 62)⟩,⟨(R (R u79 Z772 79) u80 80),(R (R (R u36 Z1840 36) u44 44) u164 164),(R Z3261 u125 125),(R Z4167 u62 62)⟩,⟨Z1076,(R u57 Z2080 57),Z3665,Z1076⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u21 Z1141 21),(R (R Z2220 u105 105) u123 123),Z3822⟩,⟨(R Z377 u136 136),(R (R Z1496 u89 89) u125 125),Z2551,Z4008⟩,⟨Z554,(R (R Z1657 u80 80) u92 92),(R Z2855 u120 120),Z4090⟩,⟨(R Z906 u20 20),(R u37 Z1907 37),Z3351,(R Z906 u20 20)⟩⟩,⟨⟨(R u65 Z70 65),(R u56 Z1191 56),(R (R Z2325 u105 105) u125 125),Z3905⟩,⟨(R u65 Z443 65),(R u78 Z1542 78),Z2630,(R Z4028 u20 20)⟩,⟨(R Z613 u80 80),Z1730,(R u122 (R u121 Z2974 121) 122),(R Z4122 u62 62)⟩,⟨Z969,(R u37 Z1961 37),Z3488,Z969⟩⟩,⟨⟨(R u65 Z130 65),(R u57 Z1248 57),(R u78 Z2375 78),Z3927⟩,⟨(R u78 Z492 78),(R u79 Z1582 79),(R u56 (R u36 Z2664 36) 56),(R Z4048 u62 62)⟩,⟨(R (R u78 Z719 78) u80 80),Z1791,(R Z3208 u125 125),Z4149⟩,⟨(R u21 Z1046 21),Z2009,Z3555,(R u21 Z1046 21)⟩⟩,⟨⟨(R u78 Z284 78),(R (R (R Z1366 u28 28) u59 59) u155 155),(R u79 Z2424 79),Z3987⟩,⟨Z528,Z1606,Z2797,Z4068⟩,⟨Z794,(R u37 Z1873 37),(R u112 Z3296 112),Z794⟩,⟨(R u21 Z1081 21),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3742,(R u21 Z1081 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u85 Z1106 85),Z2183,Z3752⟩,⟨(R (R Z322 u5 5) u15 15),(R (R (R Z1391 u89 89) u92 92) u123 123),(R u112 Z2467 112),Z3992⟩,⟨(R u79 Z539 79),(R (R (R Z1628 u28 28) u64 64) u160 160),(R u56 Z2812 56),Z4074⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1890 101),(R Z3312 u120 120),(R u21 (R u1 Z836 1) 21)⟩⟩,⟨⟨(R u1 Z42 1),(R u85 Z1156 85),(R u112 Z2262 112),Z3866⟩,⟨(R Z401 u80 80),(R (R Z1525 u14 14) u62 62),(R (R Z2565 u58 58) u178 178),Z4015⟩,⟨Z565,(R u37 (R u1 Z1677 1) 37),(R (R (R u56 Z2881 56) u64 64) u184 184),Z4098⟩,⟨Z925,(R u37 Z1914 37),Z3420,Z925⟩⟩,⟨⟨(R u1 Z91 1),Z1214,(R u112 (R u78 Z2359 78) 112),Z3913⟩,⟨Z469,Z1553,(R (R Z2646 u113 113) u123 123),Z4034⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R Z1759 u100 100),(R u122 (R u121 Z2979 121) 122),Z4128⟩,⟨Z982,(R u37 Z1973 37),Z3501,Z982⟩⟩,⟨⟨(R u36 Z156 36),Z1305,(R (R Z2406 u15 15) u48 48),Z3934⟩,⟨Z501,(R u79 Z1587 79),(R u37 (R u21 Z2710 21) 37),Z4054⟩,⟨(R u79 Z762 79),(R Z1813 u100 100),(R (R (R Z3232 u59 59) u64 64) u191 191),Z4157⟩,⟨(R u85 Z1064 85),(R u112 Z2046 112),Z3610,(R u85 Z1064 85)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u85 Z1112 85),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3757⟩,⟨(R u79 Z334 79),(R u21 Z1456 21),(R u112 (R Z2484 u80 80) 112),Z3998⟩,⟨(R u79 Z544 79),Z1634,Z2824,Z4081⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1895 101),Z3321,(R u85 (R u65 Z862 65) 85)⟩⟩,⟨⟨(R u65 Z62 65),(R u85 Z1166 85),(R u37 Z2278 37),Z3895⟩,⟨Z406,(R u78 Z1532 78),Z2610,(R Z4019 u20 20)⟩,⟨Z576,Z1712,(R u57 Z2924 57),Z4102⟩,⟨Z936,(R u101 Z1938 101),Z3428,Z936⟩⟩,⟨⟨(R u1 Z104 1),Z1222,(R u112 Z2367 112),Z3920⟩,⟨Z479,Z1560,(R u36 Z2650 36),Z4039⟩,⟨(R u78 Z651 78),Z1765,Z3052,Z4141⟩,⟨Z1028,(R u101 Z1986 101),Z3517,Z1028⟩⟩,⟨⟨Z173,(R (R (R Z1314 u28 28) u58 58) u154 154),(R u112 Z2413 112),Z3939⟩,⟨Z509,Z1592,(R u101 (R u85 Z2736 85) 101),Z4059⟩,⟨(R u79 Z769 79),(R u36 Z1825 36),(R (R Z3258 u123 123) u125 125),Z4161⟩,⟨(R u85 Z1069 85),(R u57 Z2070 57),Z3651,(R u85 Z1069 85)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u21 Z1131 21),(R (R Z2217 u105 105) u123 123),Z3814⟩,⟨Z353,(R u85 Z1475 85),(R u57 Z2490 57),Z4004⟩,⟨Z548,(R Z1654 u92 92),Z2851,Z4087⟩,⟨Z901,(R u101 (R Z1904 u69 69) 101),Z3326,Z901⟩⟩,⟨⟨(R u65 Z67 65),(R u85 Z1171 85),(R u37 Z2287 37),Z3902⟩,⟨(R Z429 u137 137),Z1539,(R (R Z2618 u59 59) u179 179),(R Z4024 u20 20)⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R u36 Z1727 36),(R u57 Z2928 57),Z4118⟩,⟨(R Z959 u20 20),Z1958,Z3470,(R Z959 u20 20)⟩⟩,⟨⟨(R u65 Z127 65),(R u57 Z1239 57),(R u112 (R u78 Z2371 78) 112),Z3924⟩,⟨Z488,(R Z1574 u15 15),(R u56 Z2658 56),Z4044⟩,⟨(R u78 Z715 78),(R u36 Z1774 36),(R u57 Z3117 57),(R Z4146 u62 62)⟩,⟨(R Z1039 u92 92),(R u101 Z1996 101),Z3524,(R Z1039 u92 92)⟩⟩,⟨⟨Z181,(R (R (R Z1363 u28 28) u59 59) u155 155),(R u112 (R u79 Z2417 79) 112),Z3984⟩,⟨Z520,(R u79 Z1598 79),(R u56 Z2766 56),Z4064⟩,⟨(R (R u79 Z773 79) u80 80),(R (R (R u36 Z1842 36) u44 44) u164 164),(R (R Z3263 u123 123) u125 125),(R (R u79 Z773 79) u80 80)⟩,⟨(R u21 Z1077 21),Z2117,Z3666,(R u21 Z1077 21)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u21 Z1142 21),(R (R Z2222 u105 105) u123 123),Z3823⟩,⟨(R Z379 u136 136),Z1500,Z2560,Z4011⟩,⟨(R u79 Z555 79),(R (R Z1658 u80 80) u92 92),(R Z2856 u120 120),Z4092⟩,⟨Z920,(R u37 Z1908 37),Z3352,Z920⟩⟩,⟨⟨(R u65 Z71 65),(R u56 Z1197 56),Z2329,Z3907⟩,⟨(R (R Z455 u89 89) u105 105),(R u78 Z1543 78),(R (R Z2641 u113 113) u123 123),(R Z4029 u20 20)⟩,⟨(R (R Z614 u80 80) u92 92),Z1732,(R u122 (R u121 Z2975 121) 122),Z4123⟩,⟨Z970,(R u37 Z1969 37),Z3491,Z970⟩⟩,⟨⟨Z139,(R u57 Z1251 57),Z2382,Z3929⟩,⟨(R u78 Z496 78),Z1583,Z2677,Z4049⟩,⟨(R (R u78 Z720 78) u80 80),Z1808,Z3211,Z4151⟩,⟨(R u21 Z1050 21),Z2011,Z3598,(R u21 Z1050 21)⟩⟩,⟨⟨Z285,Z1384,Z2425,Z3988⟩,⟨Z532,Z1608,Z2799,Z4069⟩,⟨(R (R (R Z799 u14 14) u15 15) u48 48),(R u37 Z1875 37),(R u112 Z3300 112),(R (R (R Z799 u14 14) u15 15) u48 48)⟩,⟨(R u21 Z1083 21),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3745,(R u21 Z1083 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R u85 Z1108 85),Z2188,Z3754⟩,⟨(R (R Z326 u5 5) u15 15),(R (R Z1393 u89 89) u123 123),(R u112 Z2473 112),Z3995⟩,⟨Z541,(R (R (R Z1629 u28 28) u64 64) u160 160),(R u56 Z2813 56),Z4076⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1891 101),Z3317,(R u21 (R u1 Z842 1) 21)⟩⟩,⟨⟨(R u1 Z43 1),(R u85 Z1157 85),(R u112 Z2268 112),Z3868⟩,⟨(R Z403 u80 80),Z1527,(R (R Z2567 u58 58) u178 178),Z4016⟩,⟨Z566,(R u37 (R u1 Z1678 1) 37),(R (R (R u56 Z2884 56) u64 64) u184 184),(R Z4099 u62 62)⟩,⟨Z926,(R u101 Z1932 101),Z3422,Z926⟩⟩,⟨⟨(R u1 Z92 1),Z1216,(R u78 Z2362 78),Z3915⟩,⟨Z473,Z1554,Z2647,Z4035⟩,⟨(R u79 (R u78 Z645 78) 79),(R Z1760 u100 100),(R u122 (R u121 Z2980 121) 122),Z4130⟩,⟨Z988,(R u37 Z1974 37),Z3503,Z988⟩⟩,⟨⟨(R u36 Z159 36),(R (R (R Z1310 u28 28) u58 58) u154 154),(R u112 Z2409 112),Z3935⟩,⟨(R u78 Z502 78),Z1588,(R u37 (R u21 Z2716 21) 37),Z4055⟩,⟨(R u79 Z764 79),(R Z1814 u100 100),(R (R (R Z3233 u59 59) u64 64) u191 191),(R Z4158 u62 62)⟩,⟨(R u85 Z1065 85),(R u112 Z2052 112),Z3613,(R u85 Z1065 85)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1128,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3765⟩,⟨(R u79 Z335 79),(R u21 Z1461 21),(R u112 (R Z2485 u80 80) 112),Z4001⟩,⟨(R u79 Z545 79),Z1641,Z2832,Z4082⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1896 101),Z3322,(R u85 (R u65 Z868 65) 85)⟩⟩,⟨⟨(R u65 Z63 65),(R u85 Z1167 85),(R u37 Z2281 37),Z3899⟩,⟨(R u1 Z408 1),(R u78 Z1536 78),Z2613,(R Z4020 u20 20)⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R u36 Z1723 36),(R u57 Z2925 57),Z4114⟩,⟨Z954,(R u101 Z1940 101),Z3443,Z954⟩⟩,⟨⟨(R u65 Z116 65),Z1225,(R u112 (R u78 Z2368 78) 112),Z3921⟩,⟨(R Z480 u14 14),Z1562,(R u56 Z2652 56),Z4040⟩,⟨(R u78 Z702 78),(R u36 Z1770 36),(R u122 Z3089 122),Z4142⟩,⟨Z1034,(R u101 Z1987 101),Z3519,Z1034⟩⟩,⟨⟨Z175,(R (R Z1335 u89 89) u92 92),(R u112 Z2414 112),(R Z3981 u20 20)⟩,⟨Z512,(R u79 Z1595 79),(R u101 (R u85 Z2742 85) 101),Z4060⟩,⟨(R u79 Z770 79),(R u36 Z1831 36),(R (R Z3259 u123 123) u125 125),(R Z4165 u62 62)⟩,⟨(R u85 Z1073 85),(R u57 Z2074 57),Z3661,(R u85 Z1073 85)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u21 Z1133 21),(R Z2218 u105 105),Z3816⟩,⟨Z370,(R u85 Z1481 85),Z2511,Z4005⟩,⟨(R u79 Z550 79),(R (R Z1655 u80 80) u92 92),(R Z2853 u120 120),Z4088⟩,⟨Z903,Z1905,Z3327,Z903⟩⟩,⟨⟨(R u65 Z68 65),Z1180,(R u37 Z2290 37),Z3903⟩,⟨(R u65 Z434 65),(R u78 Z1540 78),(R (R Z2619 u59 59) u179 179),(R Z4026 u20 20)⟩,⟨Z593,(R u36 Z1728 36),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4119⟩,⟨(R Z960 u20 20),(R u37 Z1959 37),Z3471,(R Z960 u20 20)⟩⟩,⟨⟨(R u65 Z128 65),(R u57 Z1242 57),(R u78 Z2373 78),Z3925⟩,⟨Z489,(R Z1579 u15 15),(R u56 (R u36 Z2659 36) 56),Z4045⟩,⟨(R u78 Z717 78),(R u36 Z1775 36),(R u57 Z3118 57),Z4147⟩,⟨(R Z1041 u92 92),(R u101 Z1997 101),Z3525,(R Z1041 u92 92)⟩⟩,⟨⟨Z184,(R (R (R Z1364 u28 28) u59 59) u155 155),(R u112 (R u79 Z2418 79) 112),Z3985⟩,⟨Z521,(R u79 Z1599 79),(R Z2778 u62 62),Z4065⟩,⟨(R (R u79 Z774 79) u80 80),(R (R (R u36 Z1843 36) u44 44) u164 164),(R u112 Z3293 112),(R (R u79 Z774 79) u80 80)⟩,⟨(R u21 Z1078 21),Z2135,Z3668,(R u21 Z1078 21)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u21 Z1143 21),(R u112 Z2250 112),Z3825⟩,⟨Z385,Z1501,(R (R Z2562 u58 58) u178 178),Z4012⟩,⟨(R u79 Z556 79),Z1659,(R u56 Z2862 56),Z4093⟩,⟨Z921,(R u37 Z1910 37),Z3385,Z921⟩⟩,⟨⟨Z87,(R u56 Z1202 56),(R (R (R Z2353 u14 14) u48 48) u62 62),Z3908⟩,⟨Z459,(R u78 Z1545 78),(R (R Z2642 u113 113) u123 123),(R Z4031 u20 20)⟩,⟨(R (R Z616 u80 80) u92 92),Z1737,(R u122 (R u121 Z2976 121) 122),Z4125⟩,⟨Z971,(R u37 Z1970 37),Z3495,Z971⟩⟩,⟨⟨Z141,Z1256,Z2394,Z3930⟩,⟨(R u78 Z497 78),Z1584,Z2682,Z4050⟩,⟨(R (R u78 Z721 78) u80 80),Z1809,Z3225,(R Z4152 u62 62)⟩,⟨(R u21 Z1053 21),(R u56 (R u36 Z2017 36) 56),Z3602,(R u21 Z1053 21)⟩⟩,⟨⟨(R u78 Z287 78),(R (R Z1388 u89 89) u92 92),(R u79 Z2427 79),Z3989⟩,⟨(R Z533 u15 15),Z1609,(R Z2802 u120 120),Z4071⟩,⟨(R (R (R Z800 u14 14) u15 15) u48 48),(R u37 Z1879 37),(R u112 Z3302 112),(R (R (R Z800 u14 14) u15 15) u48 48)⟩,⟨(R u21 Z1085 21),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3746,(R u21 Z1085 21)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
