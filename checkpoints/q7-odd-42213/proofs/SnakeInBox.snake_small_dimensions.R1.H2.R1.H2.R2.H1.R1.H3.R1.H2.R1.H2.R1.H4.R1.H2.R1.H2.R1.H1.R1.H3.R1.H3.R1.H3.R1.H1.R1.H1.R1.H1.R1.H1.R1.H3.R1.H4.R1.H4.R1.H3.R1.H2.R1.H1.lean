import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1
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
private def s2715732 : Store4 := (node (node (node (node (node (lf 57349) (lf 4094009373) (lf 1639371844329504812) (lf 57349)) (node (lf 1946329107) (lf 1794253) (lf 1728691) (lf 1946329107)) (node (lf 55528894341157) (lf 6241689621) (lf 3195173) (lf 55528894341157)) (node (lf 7583703087) (lf 53332622934048) (lf 131953610063926) (lf 7583703087))) (node (node (lf 13221568645) (lf 12819292335) (lf 13503521126143398363182) (lf 13221568645)) (node (lf 1237015) (lf 8707854109071898083468) (lf 9445854497302812360920) (lf 1237015)) (node (lf 1324114368627269638) (lf 136904298930391) (lf 3309873) (lf 1324114368627269638)) (node (lf 3691405331) (lf 55531981545509) (lf 1966192) (lf 3691405331))) (node (node (lf 1122313) (lf 565253) (lf 508967238281003056) (lf 1122313)) (node (lf 1476558856) (lf 8781650092566125265038) (lf 140204578824383) (lf 1476558856)) (node (lf 1433773) (lf 6510321755) (lf 3293533) (lf 1433773)) (node (lf 9002857884217955877012) (lf 495453140528185382) (lf 9002857884217955877012) (lf 9002857884217955877012))) (node (node (lf 927837190414786694) (lf 127008023044231) (lf 679987) (lf 927837190414786694)) (node (lf 10403111055) (lf 132505178595473) (lf 3195139) (lf 10403111055)) (node (lf 4228259887) (lf 12913153249393756520526) (lf 3219847) (lf 4228259887)) (node (lf 1531963) (lf 7584161893) (lf 1531963) (lf 1531963)))) (node (node (node (lf 1106053) (lf 103915996946589) (lf 132507057627309) (lf 1106053)) (node (lf 3556941843) (lf 5436448837) (lf 16443547829) (lf 3556941843)) (node (lf 12148121765) (lf 6174572564) (lf 3211559) (lf 12148121765)) (node (lf 11879702673) (lf 141302345441489) (lf 1753174) (lf 11879702673))) (node (node (lf 7231862348606289805445) (lf 4228358193) (lf 132507192058031) (lf 7231862348606289805445)) (node (lf 5838659591) (lf 6375989319) (lf 17114816731) (lf 5838659591)) (node (lf 15503646887) (lf 6376104027) (lf 3342663) (lf 15503646887)) (node (lf 12550856883) (lf 9003074085041039229124) (lf 12550856883) (lf 12550856883))) (node (node (lf 139273) (lf 125907840311429) (lf 141303419363565) (lf 139273)) (node (lf 1270064576834265106) (lf 62128917192783) (lf 9445881521099197104318) (lf 1270064576834265106)) (node (lf 3288703013) (lf 6241755165) (lf 3293535) (lf 3288703013)) (node (lf 34088551858198) (lf 9076870068535266394310) (lf 34088551858198) (lf 34088551858198))) (node (node (lf 7674638256168252850316) (lf 4765294601) (lf 2007267) (lf 7674638256168252850316)) (node (lf 999903581619536014) (lf 132506252353681) (lf 3293443) (lf 999903581619536014)) (node (lf 7449468967) (lf 140202833862875) (lf 123155772080156) (lf 7449468967)) (node (lf 4228341787) (lf 136904835916005) (lf 4228341787) (lf 4228341787)))) (node (node (node (lf 1089541) (lf 4228309039) (lf 1957999) (lf 1089541)) (node (lf 3556941829) (lf 7315628109) (lf 17114783975) (lf 3556941829)) (node (lf 15369281669) (lf 47834259308566) (lf 3162411) (lf 15369281669)) (node (lf 16174686381) (lf 9445746397716005191840) (lf 1835104) (lf 16174686381))) (node (node (lf 2617434119) (lf 4161241136) (lf 140203773452495) (lf 2617434119)) (node (lf 10256777044238822162438) (lf 14027448519) (lf 69827243663423) (lf 10256777044238822162438)) (node (lf 1035927981531652230) (lf 6376087635) (lf 3260747) (lf 1035927981531652230)) (node (lf 1482805) (lf 9003074083391570215076) (lf 1482805) (lf 1482805))) (node (node (lf 86321394720901) (lf 5839118407) (lf 9445818464107210014896) (lf 86321394720901)) (node (lf 14698373275) (lf 62128917192781) (lf 141304358969569) (lf 14698373275)) (node (lf 7315234853) (lf 1826911) (lf 3178861) (lf 7315234853)) (node (lf 12282290327) (lf 9076870068535266164902) (lf 12282290327) (lf 12282290327))) (node (node (lf 1543675923) (lf 57179973926980) (lf 2023651) (lf 1543675923)) (node (lf 270353) (lf 745555) (lf 3244301) (lf 270353)) (node (lf 11879702695) (lf 17114603743) (lf 123157382692916) (lf 11879702695)) (node (lf 16845856923) (lf 16712016103) (lf 16845856923) (lf 16845856923)))) (node (node (node (lf 2483200005) (lf 69823216672815) (lf 69826572574767) (lf 2483200005)) (node (lf 3557007381) (lf 14832738501) (lf 16577781943) (lf 3557007381)) (node (lf 1368103) (lf 8191327264458147414166) (lf 3309867) (lf 1368103)) (node (lf 3691421747) (lf 6913040483) (lf 1867876) (lf 3691421747))) (node (node (lf 13355835527) (lf 1613893) (lf 1080995317645164718) (lf 13355835527)) (node (lf 14429642887) (lf 16040714439) (lf 69827176415294) (lf 14429642887)) (node (lf 1351817) (lf 14967070931) (lf 3342673) (lf 1351817)) (node (lf 29140413874196) (lf 61029808136231) (lf 29140413874196) (lf 29140413874196))) (node (node (lf 9731956871) (lf 6912794631) (lf 1007699) (lf 9731956871)) (node (lf 51131384602653) (lf 7583965201) (lf 141304291786976) (lf 51131384602653)) (node (lf 15906349229) (lf 69825498701911) (lf 3285391) (lf 15906349229)) (node (lf 16711606453) (lf 66528037642343) (lf 16711606453) (lf 16711606453))) (node (node (lf 14161191059) (lf 647245) (lf 2056403) (lf 14161191059)) (node (lf 15100813457) (lf 14430134419) (lf 3195163) (lf 15100813457)) (node (lf 16040452239) (lf 17114587351) (lf 117659958689846) (lf 16040452239)) (node (lf 4094124061) (lf 16712081641) (lf 4094124061) (lf 4094124061))))) (node (node (node (node (lf 155653) (lf 33538661785629) (lf 1639370194458083372) (lf 155653)) (node (lf 3556941843) (lf 1794255) (lf 9224480056518695862450) (lf 3556941843)) (node (lf 55528894275589) (lf 6174687300) (lf 3227941) (lf 55528894275589)) (node (lf 7583703085) (lf 53332622835744) (lf 1490998) (lf 7583703085))) (node (node (lf 13221601413) (lf 140200551833775) (lf 13503584176538181550126) (lf 13221601413)) (node (lf 3691175955) (lf 5436465223) (lf 8523833435) (lf 3691175955)) (node (lf 1324114369164140550) (lf 15034163414) (lf 3277117) (lf 1324114369164140550)) (node (lf 12282405043) (lf 486445941139456068) (lf 139654083887216) (lf 12282405043))) (node (node (lf 73735) (lf 6778626117) (lf 508967238280806448) (lf 73735)) (node (lf 2147663880) (lf 1712209) (lf 9445881521099734106334) (lf 2147663880)) (node (lf 1532077) (lf 6241869853) (lf 3342685) (lf 1532077)) (node (lf 1499191) (lf 128108608413863) (lf 1499191) (lf 1499191))) (node (node (lf 44533509398537) (lf 117661570228358) (lf 67076786634802) (lf 44533509398537)) (node (lf 999887088542466190) (lf 132506252353741) (lf 3227907) (lf 999887088542466190)) (node (lf 7449485359) (lf 12913288357932669026382) (lf 3342715) (lf 7449485359)) (node (lf 4228358203) (lf 8121032805) (lf 4228358203) (lf 4228358203)))) (node (node (node (lf 1204357) (lf 1564735) (lf 130307497500845) (lf 1204357)) (node (lf 1946329093) (lf 6241787981) (lf 17114800375) (lf 1946329093)) (node (lf 15369347237) (lf 1761367) (lf 3227943) (lf 15369347237)) (node (lf 16174686383) (lf 141302345441441) (lf 125359358771296) (lf 16174686383))) (node (node (lf 1543577607) (lf 4228358177) (lf 140203907735759) (lf 1543577607)) (node (lf 5838921751) (lf 7449731143) (lf 17114816699) (lf 5838921751)) (node (lf 15503515783) (lf 6241869907) (lf 3162443) (lf 15503515783)) (node (lf 12282388627) (lf 9003074085041039229092) (lf 12282388627) (lf 12282388627))) (node (node (lf 9731907719) (lf 15302492357) (lf 132507192107217) (lf 9731907719)) (node (lf 10537361555) (lf 53331750412305) (lf 9445881518900173848766) (lf 10537361555)) (node (lf 4094042157) (lf 12839366271999406604316) (lf 3318163) (lf 4094042157)) (node (lf 30239925518358) (lf 9076870068535266394278) (lf 30239925518358) (lf 30239925518358))) (node (node (lf 7674638256168252850312) (lf 7047012361) (lf 2007251) (lf 7674638256168252850312)) (node (lf 1318945) (lf 1080987069898670284) (lf 3318163) (lf 1318945)) (node (lf 4228243471) (lf 15101321435) (lf 125354795368476) (lf 4228243471)) (node (lf 16845873339) (lf 15638257893) (lf 16845873339) (lf 16845873339)))) (node (node (node (lf 1409359877) (lf 8523341879) (lf 69826572574823) (lf 1409359877)) (node (lf 172037) (lf 14027432133) (lf 17114783959) (lf 172037)) (node (lf 99517413499013) (lf 51682885550102) (lf 3195179) (lf 99517413499013)) (node (lf 132503030833297) (lf 9445746397716005126304) (lf 139653010145376) (lf 132503030833297))) (node (node (lf 4764917767) (lf 4161241120) (lf 140203773452463) (lf 4764917767)) (node (lf 12282159251) (lf 16040730831) (lf 69826438225983) (lf 12282159251)) (node (lf 1368229) (lf 8255168603) (lf 3293515) (lf 1368229)) (node (lf 33538661720085) (lf 9003074085041038983332) (lf 33538661720085) (lf 33538661720085))) (node (node (lf 95117487743109) (lf 6912860231) (lf 9445818464106941382832) (lf 95117487743109)) (node (lf 1286173) (lf 53331750395921) (lf 141304358904033) (lf 1286173)) (node (lf 7315365933) (lf 53332690034775) (lf 3244397) (lf 7315365933)) (node (lf 16577388711) (lf 1908841) (lf 16577388711) (lf 16577388711))) (node (node (lf 5570224147) (lf 57179302821896) (lf 2023635) (lf 5570224147)) (node (lf 794657) (lf 679955) (lf 3211543) (lf 794657)) (node (lf 12819226791) (lf 140202699612375) (lf 126455917625396) (lf 12819226791)) (node (lf 9224227824150620029082) (lf 136905372803301) (lf 9224227824150620029082) (lf 9224227824150620029082)))) (node (node (node (lf 4630683653) (lf 12819325111) (lf 69826438291535) (lf 4630683653)) (node (lf 3556941829) (lf 15906480325) (lf 16577650871) (lf 3556941829)) (node (lf 56628540203047) (lf 9076798002144061571222) (lf 3326251) (lf 56628540203047)) (node (lf 3959857203) (lf 194620404039779) (lf 139653278580836) (lf 3959857203))) (node (node (lf 13355901063) (lf 630853) (lf 1144046262788145326) (lf 13355901063)) (node (lf 14429905047) (lf 13893165199) (lf 69826371108926) (lf 14429905047)) (node (lf 1044931881714614408) (lf 14698569883) (lf 3178845) (lf 1044931881714614408)) (node (lf 32988905898004) (lf 495453140528414790) (lf 32988905898004) (lf 32988905898004))) (node (node (lf 11745239183) (lf 56630687883271) (lf 1007667) (lf 11745239183)) (node (lf 2213753419977885646860) (lf 101553901350691461298487312) (lf 141303889133792) (lf 2213753419977885646860)) (node (lf 8707709976289488437388) (lf 69825498701903) (lf 3342703) (lf 8707709976289488437388)) (node (lf 2039991) (lf 7584161895) (lf 2039991) (lf 2039991))) (node (node (lf 14161240211) (lf 745549) (lf 2056371) (lf 14161240211)) (node (lf 123705863938193) (lf 14698569875) (lf 3244315) (lf 123705863938193)) (node (lf 8781505959783715618958) (lf 17114587343) (lf 123157516910646) (lf 8781505959783715618958)) (node (lf 33539064504349) (lf 1941613) (lf 33539064504349) (lf 33539064504349))))) (node (node (node (node (lf 155655) (lf 11658617006051033448476) (lf 132507057823949) (lf 155655)) (node (lf 172051) (lf 14631420108) (lf 16712114405) (lf 172051)) (node (lf 1315079681447600132) (lf 6174687252) (lf 3309861) (lf 1315079681447600132)) (node (lf 7583703057) (lf 53332488618016) (lf 123159664394326) (lf 7583703057))) (node (node (lf 13221666949) (lf 17114325175) (lf 140203907735783) (lf 13221666949)) (node (lf 5838659603) (lf 6376005711) (lf 8523833403) (lf 5838659603)) (node (lf 15503581351) (lf 16644776150) (lf 3350935) (lf 15503581351)) (node (lf 12550840499) (lf 486445941139456036) (lf 2031736) (lf 12550840499))) (node (node (lf 1140924421) (lf 5167947781) (lf 508967238012370992) (lf 1140924421)) (node (lf 2147647496) (lf 6510223439) (lf 9445881521099734106302) (lf 2147647496)) (node (lf 12483674284) (lf 6510321741) (lf 3211615) (lf 12483674284)) (node (lf 30239992635415) (lf 127008828350631) (lf 30239992635415) (lf 30239992635415))) (node (node (lf 6493974569610265067656) (lf 126457663250566) (lf 2023669) (lf 6493974569610265067656)) (node (lf 999903581619568790) (lf 123709085556881) (lf 3252619) (lf 999903581619568790)) (node (lf 4228243495) (lf 12913288357382577635406) (lf 125353990062096) (lf 4228243495)) (node (lf 4094124083) (lf 8121098345) (lf 4094124083) (lf 4094124083)))) (node (node (node (lf 1204359) (lf 4228341815) (lf 131957301805228) (lf 1204359)) (node (lf 3557007381) (lf 7315529805) (lf 16712130791) (lf 3557007381)) (node (lf 12148056197) (lf 51682885648454) (lf 3309863) (lf 12148056197)) (node (lf 132503030849681) (lf 9445746397716005191888) (lf 126458870415456) (lf 132503030849681))) (node (node (lf 2617319431) (lf 4228259873) (lf 140203907735727) (lf 2617319431)) (node (lf 47832446984211) (lf 7449862223) (lf 16846119099) (lf 47832446984211)) (node (lf 127005875364007) (lf 8255152219) (lf 3195211) (lf 127005875364007)) (node (lf 12550824083) (lf 8707908163813707907236) (lf 12550824083) (lf 12550824083))) (node (node (lf 9731907717) (lf 13691822212) (lf 132507192107185) (lf 9731907717)) (node (lf 12550643867) (lf 6510223437) (lf 9408965512754617893054) (lf 12550643867)) (node (lf 4094009381) (lf 123709890977949) (lf 3342687) (lf 4094009381)) (node (lf 34088551759894) (lf 8781695141208057757862) (lf 34088551759894) (lf 34088551759894))) (node (node (lf 7674638256168252833928) (lf 5436383241) (lf 2007219) (lf 7674638256168252833928)) (node (lf 270365) (lf 1728595) (lf 3326211) (lf 270365)) (node (lf 7449600047) (lf 140202833862871) (lf 126454307012636) (lf 7449600047)) (node (lf 16845889723) (lf 136905372803303) (lf 16845889723) (lf 16845889723)))) (node (node (node (lf 2483101701) (lf 8523341871) (lf 62129856897103) (lf 2483101701)) (node (lf 434197) (lf 15906513101) (lf 17114783927) (lf 434197)) (node (lf 125906229502117) (lf 122610110881991) (lf 3244331) (lf 125906229502117)) (node (lf 16174686353) (lf 9445746397715736690848) (lf 126459138850916) (lf 16174686353))) (node (node (lf 4765048839) (lf 4161142816) (lf 131407143362735) (lf 4765048839)) (node (lf 14429642899) (lf 14027448463) (lf 69827176546398) (lf 14429642899)) (node (lf 1450151) (lf 6376087579) (lf 3342667) (lf 1450151)) (node (lf 32988906012708) (lf 1892455) (lf 32988906012708) (lf 32988906012708))) (node (node (lf 95118293082253) (lf 6912925767) (lf 9445818463007429755056) (lf 95118293082253)) (node (lf 33537319477275) (lf 7584096337) (lf 141303956250849) (lf 33537319477275)) (node (lf 15906250925) (lf 69825498701915) (lf 3342701) (lf 15906250925)) (node (lf 9076653868811560468630) (lf 66527500755045) (lf 9076653868811560468630) (lf 9076653868811560468630))) (node (node (lf 3025491222364862709779) (lf 57179973926920) (lf 2023603) (lf 3025491222364862709779)) (node (lf 10805813393) (lf 5839151123) (lf 3277079) (lf 10805813393)) (node (lf 16040452263) (lf 14967070935) (lf 131953475846196) (lf 16040452263)) (node (lf 1548349) (lf 16175145189) (lf 1548349) (lf 1548349)))) (node (node (node (lf 4630814725) (lf 140200551866551) (lf 69826438291503) (lf 4630814725)) (node (lf 99516339626131) (lf 13758931085) (lf 2039929) (lf 99516339626131)) (node (lf 56628540137479) (lf 9076798002144061472918) (lf 3178801) (lf 56628540137479)) (node (lf 3557187603) (lf 15504023779) (lf 131956831289446) (lf 3557187603))) (node (node (lf 13356032135) (lf 6778626117) (lf 1974385) (lf 13356032135)) (node (lf 2214780949) (lf 16040845519) (lf 141304358985967) (lf 2214780949)) (node (lf 385069) (lf 9224371956933029675162) (lf 3244381) (lf 385069)) (node (lf 12685058213) (lf 495453140528414758) (lf 12685058213) (lf 12685058213))) (node (node (lf 13892722831) (lf 12027736550504854511622) (lf 811091) (lf 13892722831)) (node (lf 6936696433977169445004) (lf 132506252353743) (lf 3162371) (lf 6936696433977169445004)) (node (lf 1433647) (lf 69825364451415) (lf 3252619) (lf 1433647)) (node (lf 2039989) (lf 8121032807) (lf 2039989) (lf 2039989))) (node (node (lf 7748434236364146507923) (lf 745551) (lf 1859795) (lf 7748434236364146507923)) (node (lf 1351717) (lf 119861130453138) (lf 3326235) (lf 1351717)) (node (lf 1450033) (lf 1843297) (lf 125356540198966) (lf 1450033)) (node (lf 4094074925) (lf 62129722662989) (lf 4094074925) (lf 4094074925))))) (node (node (node (node (lf 141838207991812) (lf 103916399665309) (lf 132507057823917) (lf 141838207991812)) (node (lf 1946329107) (lf 1679437) (lf 16712114357) (lf 1946329107)) (node (lf 1315106069726666756) (lf 5503483924) (lf 3162407) (lf 1315106069726666756)) (node (lf 11216124826914795126800) (lf 123710025179345) (lf 131955757547606) (lf 11216124826914795126800))) (node (node (lf 13221798021) (lf 17114325167) (lf 132507192058063) (lf 13221798021)) (node (lf 3691175943) (lf 7449747535) (lf 1702429936633724986) (lf 3691175943)) (node (lf 12282290311) (lf 16644833497) (lf 3293511) (lf 12282290311)) (node (lf 12148170899) (lf 468429893160960036) (lf 2080894) (lf 12148170899))) (node (node (lf 73733) (lf 6778560517) (lf 508966138500743216) (lf 73733)) (node (lf 1270064576834273307) (lf 7583965263) (lf 9445881521099733975230) (lf 1270064576834273307)) (node (lf 1417261) (lf 6510321693) (lf 3277151) (lf 1417261)) (node (lf 34088551858214) (lf 131407143297191) (lf 34088551858214) (lf 34088551858214))) (node (node (lf 7674566190327676371080) (lf 5436399685) (lf 2056437) (lf 7674566190327676371080)) (node (lf 999903581619568782) (lf 132505178579089) (lf 3260675) (lf 999903581619568782)) (node (lf 3154436111) (lf 123710025195735) (lf 1179664) (lf 3154436111)) (node (lf 8254890043) (lf 132506789404901) (lf 8254890043) (lf 8254890043)))) (node (node (node (lf 9798992004) (lf 8523341883) (lf 130307430383788) (lf 9798992004)) (node (lf 237589) (lf 6241755205) (lf 16712130775) (lf 237589)) (node (lf 15369412773) (lf 51682885648406) (lf 3326247) (lf 15369412773)) (node (lf 11879686289) (lf 8302034753247350751392) (lf 131956428636256) (lf 11879686289))) (node (node (lf 4764803079) (lf 4094042145) (lf 132507191861423) (lf 4764803079)) (node (lf 47832446984199) (lf 6375989263) (lf 2089087) (lf 47832446984199)) (node (lf 127005875298439) (lf 6241869851) (lf 3244363) (lf 127005875298439)) (node (lf 837769598330101906) (lf 9003056068993060733092) (lf 837769598330101906) (lf 837769598330101906))) (node (node (lf 9887797121270329483268) (lf 1630279) (lf 9445818464107210014928) (lf 9887797121270329483268)) (node (lf 14698127515) (lf 7583965261) (lf 141304358969585) (lf 14698127515)) (node (lf 3020201997) (lf 123709890863261) (lf 3162467) (lf 3020201997)) (node (lf 12819292327) (lf 9076843046387410583718) (lf 12819292327) (lf 12819292327))) (node (node (lf 1204243) (lf 7046995977) (lf 2056439) (lf 1204243)) (node (lf 6509830173) (lf 712787) (lf 3350935) (lf 6509830173)) (node (lf 4058562945784431820814) (lf 15101321431) (lf 1277980) (lf 4058562945784431820814)) (node (lf 12550824091) (lf 16175145191) (lf 12550824091) (lf 12550824091)))) (node (node (node (lf 4630585349) (lf 69823216705591) (lf 62129856897071) (lf 4630585349)) (node (lf 1946329093) (lf 14027432077) (lf 16577781975) (lf 1946329093)) (node (lf 125906229436549) (lf 9076798002144061571270) (lf 3260715) (lf 125906229436549)) (node (lf 1466419) (lf 1859683) (lf 131956697071716) (lf 1466419))) (node (node (lf 13355786375) (lf 4026925088) (lf 140203773255855) (lf 13355786375)) (node (lf 118209782145171) (lf 14966972615) (lf 69827176546366) (lf 118209782145171)) (node (lf 1368201) (lf 14832853203) (lf 3293521) (lf 1368201)) (node (lf 32988906012692) (lf 61029808365607) (lf 32988906012692) (lf 32988906012692))) (node (node (lf 112710479126669) (lf 5839052807) (lf 1007715) (lf 112710479126669)) (node (lf 51131384569883) (lf 6510223377) (lf 141304291852528) (lf 51131384569883)) (node (lf 15906218149) (lf 53332690001999) (lf 3260783) (lf 15906218149)) (node (lf 1499317) (lf 7047274597) (lf 1499317) (lf 1499317))) (node (node (lf 10134659219) (lf 57179973910536) (lf 2056419) (lf 10134659219)) (node (lf 15100813469) (lf 14698602707) (lf 3293463) (lf 15100813469)) (node (lf 16040583343) (lf 17114587355) (lf 1474612) (lf 16040583343)) (node (lf 4094124085) (lf 16712016101) (lf 4094124085) (lf 4094124085)))) (node (node (node (lf 9463472261) (lf 17114325179) (lf 69826438094895) (lf 9463472261)) (node (lf 99516339626117) (lf 14832738445) (lf 17249018073) (lf 99516339626117)) (node (lf 1324087980348203014) (lf 9076798001593970114710) (lf 3211569) (lf 1324087980348203014)) (node (lf 3959873587) (lf 1876069) (lf 1884262) (lf 3959873587))) (node (node (lf 7305658333200028598407) (lf 827461) (lf 508967238281003088) (lf 7305658333200028598407)) (node (lf 2147663892) (lf 16040714383) (lf 141304358953199) (lf 2147663892)) (node (lf 163831125229612) (lf 1810525) (lf 3277149) (lf 163831125229612)) (node (lf 12148056213) (lf 468430992672604198) (lf 12148056213) (lf 12148056213))) (node (node (lf 13892968591) (lf 127008023109831) (lf 811059) (lf 13892968591)) (node (lf 8117414157133615890572) (lf 123709085573265) (lf 3187075) (lf 8117414157133615890572)) (node (lf 3288719399) (lf 69825364418639) (lf 3187075) (lf 3288719399)) (node (lf 16644489396) (lf 66528037642341) (lf 16644489396) (lf 16644489396))) (node (node (lf 1220629) (lf 181425459019852) (lf 1859763) (lf 1220629)) (node (lf 29140078338053) (lf 5570600981) (lf 3178789) (lf 29140078338053)) (node (lf 3288719377) (lf 53332690051105) (lf 126456051843126) (lf 3288719377)) (node (lf 4094074909) (lf 62129722662957) (lf 4094074909) (lf 4094074909))))))
set_option maxRecDepth 65536 in
private def p2715732 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12e22d4c2ef061d 0x2540db45ab88b2 0x72a2d7c1990b5b 0x2fa2d8c3bf08be) (w 0x11a41d945b3812a 0x13fc08343ad875a 0xece00384dd09be 0x11d623a847f0795)) (q (w 0x12da2dac0ab017d 0x11e426145b78826 0x116c0e445b988e6 0x16f60cc81c88b77) (w 0xc6a2dfc2ef0609 0x11cc18e45c18926 0x2340db43198632 0x73c098431d83fe))) (q (q (w 0xe641dd45c382e6 0x171e2b0852c8b8b 0x11122e4c2270289 0x11741d345cb87b2) (w 0x173e1b7831a8b9b 0x12e22e8c2ef060d 0x4ac01f45d38426 0x13e62b084f8807f)) (q (w 0x71a2eac1990371 0x15da0b3c16b02ce 0x13ac27b416b890e 0x14642a58532890f) (w 0x146a275c13f04fe 0x12ea27bc13f09de 0x8740a2451b8826 0x175e25184b8843b)))) (q (q (q (w 0x4fa2ecc461060d 0x84c11a45198a32 0x177610981c68bb7 0xe0a256c4ad0905) (w 0x6640e345df85aa 0x178e2ae84e28bc3 0x10322f2c0070a2a 0x55e1d483af02ae)) (q (w 0x9fc00385e30a5d 0x179e0cc81b48bc7 0xc0a2f4c3590619 0x84c2f045eb847e) (w 0x17be22f81c68bdb 0x1f2276c4ef09d9 0x12a424144ef834e 0x10340a184d9035e))) (q (q (w 0x55c17b824d0016 0xe8a0a1c1dd050a 0x120a0d7c30308ba 0x4642ee45f18352) (w 0x3cc16a83848be7 0xac420482848beb 0x113a204c45308a2 0x1282227c45302aa)) (q (w 0x132c262831508ce 0x17e607982328bef 0xade26582b704c5 0x177a2fdc4ab0289) (w 0x72a2fec35901e6 0x8fc18445ff8332 0x1a301c0950c03 0x16ba271c4e509c6))))) (q (q (q (q (w 0x12141d444e583ea 0x114c14a840e8c0b 0x334072440f88a2 0x181e17b84ac88a3) (w 0x5122bec23f0af9 0x2542ea4609824a 0x17962f2813e8c17 0x4fa306c45b036d)) (q (w 0x14bc13f45158a2a 0x82410381448a5f 0x184604a83088c1f 0x184e2cc86030aed) (w 0x185611f83e104e1 0x185e2d384cf0b41 0xcf2309c1dd0c25 0xbdc2548377019e))) (q (q (w 0x1852207c40f0812 0x103c2d0861985aa 0x169c2cc856f026a 0xcfc1e383c3049e) (w 0x7742bb440f868e 0x185c12786188c37 0x103e309840f0b32 0xa140a2840b0755)) (q (w 0x130c25484ab0266 0x12842fb831502e6 0xa6c0a14173890a 0x121409983ab075e) (w 0x169c0b984cf0252 0xf1c1e1837d091a 0x4ce207825f078a 0xe120a1c0950371)))) (q (q (q (w 0x1540ad417381e6 0xf160c285da862b 0x12e2066c0cd03e5 0x1374003440f88b6) (w 0x4a42c144dd89be 0x7742f0857689bf 0x4cc2c181190426 0xd1c18241338252)) (q (w 0x3cc2da84de8c27 0x16240ee8577012a 0xd1c1c041338266 0x16d6055831089bf) (w 0xc4a2dfc0950b7d 0xbbc2da46198142 0x187e02380c48c3b 0x312310c2250999))) (q (q (w 0x61411b46238122 0x189e02a80688c4b 0x7be0f881ef0905 0x7c613f85c70a89) (w 0x17dc15b436586ca 0x160c30e8588856f 0xc842c845c7849e 0xde426184670942)) (q (w 0xf1c1e1848d0b8e 0x73c15b45c78266 0xf0c01e848d0b8e 0xeaa15bc5a7078e) (w 0x13442c843c38536 0xade09982b70b4e 0x171e188845d0775 0x131a2fbc05b00d5)))))) (q (q (q (q (q (w 0xae421d462986e2 0x18b61ce83ca8c57 0xe42317c4570775 0xc4a318c367069a) (w 0xb6413b463384aa 0x13b627680068c6b 0x87231bc05b01d1 0xe641de421d8446)) (q (w 0x18e61b685c08447 0x120a31dc4130881 0xb64223463d83d6 0x1906174806c8c7f) (w 0xf22321c399077d 0x5541d54645873a 0x131c21685fa8c8f 0x11dc1d846498996))) (q (q (w 0x51410f84c68763 0x11bc265464b8bf6 0x8fc2cc44c98992 0x13a627480068997) (w 0x1a270c4e1000d 0x144409f400789ce 0x1446289813e89cf 0x9fa09fc517027d)) (q (w 0x14b413f45138a56 0x14ae298827e8a2f 0x9fa296c53304fd 0x153c1cd427f8a6a) (w 0x129e2b184a68737 0x139a283c55f0a0d 0x157c28944e78abe 0xe6e2af839a8a27)))) (q (q (q (w 0x1382280c5610a01 0x158428844e18ac2 0x145e2b085168a23 0x142a281c55d0a05) (w 0x15642ab450b8aba 0x1e2ac80068a63 0x14aa09fc559027d 0x152c293452b8ab2)) (q (w 0x14ce2a585368a4f 0x152229ac54b0a81 0x152c27445378a96 0x14b62a5852c89d3) (w 0x143a27ec52509f9 0x117c0dc450f8a4a 0x15060ff856e8a4b 0x15260ce819b0bc9))) (q (q (w 0x4a42a5c499079d 0x155e0cc81b68a9f 0x138a2acc1ff046d 0xc3c18982f504ae) (w 0x15760c282348627 0x18fa2afc3e30b31 0xbc42f1456187ca 0x23c184456385e6)) (q (w 0x17640db463f868e 0x193e05184e28c9b 0x9fa2ebc3550bad 0x118a164c2c905a2) (w 0x69406644b18962 0xbe405a807c819b 0x1f604e80cb034e 0x1e058800709e9))))) (q (q (q (q (w 0x28c0d3c1a10391 0x19461a0830289eb 0x194e1a083550701 0x148a32ac4610391) (w 0x13a209fc205027e 0x14403640818102 0x116e22d81c6840b 0xe12291c0a10635)) (q (w 0x29c32742d185a2 0x196605c800e8caf 0x58c25b40b5816a 0x1544200465b82c2) (w 0x116c32d465d8a26 0x73222dc16102be 0xefa32fc16102be 0x90c2b146618066))) (q (q (w 0xeea121c3050612 0x1982331c2a9055a 0xde42d340318062 0x114e21284528cc3) (w 0x138a332c3990745 0xe8a333c52f010a 0xe6401846698522 0xe0c15384b48cd7)) (q (w 0x9c007466d86b6 0x19be1448302804f 0x131c266842509b5 0x19ce1a883188ce3) (w 0xa36144828d035d 0x12da339c24f0ce5 0x156c2104675894a 0x19e617883028cef)))) (q (q (q (w 0xe0233dc2ed0605 0x89c324467d854a 0xd6c1aa852c8cff 0xd6c1aa852e8d03) (w 0x1946178865086ab 0x1a0e050824f063d 0x1a1618f847d079d 0x3a343c1770871)) (q (w 0x164032468985f2 0x122c26784a08d17 0x14a6294825c8d1b 0xb1413882a90705) (w 0x9c4021825c8d1f 0x1a46154827084bb 0x9c2349c6630705 0x97413b469584a6))) (q (q (w 0x19f633e838484bb 0x71a34bc1310275 0x72a34cc2110236 0x13a432b869b823a) (w 0xeea34ec5190a2a 0x1a4c153c2a70546 0x1ac00f80688d27 0x1a7e1b98316803f)) (q (w 0xc22350c1510209 0xf2a351c2470126 0x122c25783c9056e 0x1a9615c8264856f) (w 0x1b2353c23f04e5 0x4541d546a980aa 0x4cc1e546ab880e 0xe741d541338792))))))) (q (q (q (q (q (q (w 0xfa41ce86048d5b 0xfa41ce81328c0b 0x54432e46af891a 0x29405484ec8cbb) (w 0x14bc13f83130d63 0x18d602486348627 0xc12359c23f060d 0xc1a198c3290662)) (q (w 0x3b405f46b5812a 0x1ae607980be8d6f 0xe4a35dc19908c5 0x109426146bd85d2) (w 0x66418e46bf8922 0x1b0e02480c48d83 0x12822e7c3210b9d 0x84c11946c5891a))) (q (q (w 0x12341f684a08d8f 0x1b2e1f486c48d93 0x1b3618b803b0635 0x123c19084d50941) (w 0x130c34384c689ab 0x11bc23c86cc8d0f 0x1b4607682328d9f 0xcf2369c39d075d)) (q (w 0x72236ac3690952 0x1b660cc86d78426 0xb6422246db8156 0x15c03642d9830a) (w 0xbdc18d42e785ce 0x188624a86208dbb 0x75236fc197036d 0x332370c495044a)))) (q (q (q (w 0x5142fd860f043e 0x64e0c9818d019b 0xc6418d82610d11 0x16401f4689892e) (w 0xbbc188403f84c2 0x1b9624883c88dc7 0x47a2f8c4990be1 0x1b9e1dd83bf02d2)) (q (w 0x13b2374c39d0a9d 0x1672375c0890136 0x6da376c3dd07ca 0xbdc34f45498a92) (w 0xfac374469f8926 0x5e415f84388dd3 0x72c01a831082f3 0x4b431640af815e))) (q (q (w 0x1bbe08b824c8c5b 0x93201fc04b007d 0x11e418f46f18536 0x11e418d46f3899a) (w 0x1bde15c82628deb 0xada2a7c54f0796 0xd1416846f9884a 0x1bee0c485f685a3)) (q (w 0x8da316c4990c59 0xfb437c46fd81e6 0x190e1ea864287db 0x19aa37cc3d50445) (w 0x123409943d587aa 0x173e24785ce8267 0x19c201fc0b9007d 0x11c41e8466b8922))))) (q (q (q (q (w 0xa2c14643cd879a 0xd041a2827e851b 0x206045808087a3 0x1af2045c1030371) (w 0xc941c8467189a6 0x78c0f281c68d7b 0x5842f783bc83cb 0x2ac06045ef82c6)) (q (w 0x145c2a283628dff 0x8f41fe83a28e03 0xff617b831e847b 0xf8c2cb47038926) (w 0x12f4241470587ca 0x10cc26644bd897e 0x124c1b6831e897f 0x57c0b484448e0f))) (q (q (w 0x128c1ae84b48e13 0x16ee2dd84b68e17 0x16b2386c245060d 0xb7c142470f8336) (w 0xa2c1c0471185ca 0x143409047138706 0xb5c2b3471589d2 0x1c5e0ed858285af)) (q (w 0x1c6628a850b023d 0xeca38dc2d50889 0x660da81b70032 0x6d61af82510619) (w 0x125c0958261079d 0xece11d85e28257 0x1c760cc80ab0391 0x30238fc2ef0bd5)))) (q (q (q (w 0x12442624721812a 0x1c8e12783cc898b 0x18660ea824f0c31 0x178a392c0250499) (w 0x103c0e34727854a 0x2ac32a85b4881f 0x1ca604a864c8cab 0xe92395c0f30469)) (q (w 0x16ca1d2c14d02a6 0x2840ea472d81e6 0x140c28a472f8416 0x1cce20b84ea8e63) (w 0x99239ac23f0ba1 0x25435940398072 0x1ce602386568e6f 0x145239dc0830d39))) (q (q (w 0x28c05f473d8cae 0xe9c35083a28e7f 0x25411f864c8d43 0x1d0e28281048e83) (w 0x2fa3a2c19d000d 0x138428f47478cae 0x1d260c380470086 0x16a23a5c20f0ce9)) (q (w 0xec131474d8156 0x1d460c182308e9f 0x31a3a9c3450709 0x144428441e983d2) (w 0x1d5e14584468eab 0x482348c2a50d21 0x83c28c47558eaa 0x18bc2db420f842a)))))) (q (q (q (q (q (w 0x1d66155827e8c5f 0xef23adc1190399 0x8fc2e6475d88ae 0x11740d983a68b9b) (w 0x11120d9c5eb0c02 0x1572152c2ad054a 0x96c188455d81e2 0x19e212dc6b109da)) (q (w 0xcb423145eb8652 0x14ac29f834a8ebf 0xcc42a1834a8a57 0xa3c188830d0d62) (w 0x14fe1778305060e 0x19c213ec27d0695 0xaa4289467186e2 0xcc41a5853f0a76))) (q (q (w 0xbbc1828307051e 0x2fc35883d08a7f 0xbbc182837f06ae 0x1d8e10984b68ec3) (w 0x1d9618882690181 0x1d841bf80170189 0xdfe1778307060a 0x1d861778765060d)) (q (w 0x9fc1e8866f0709 0x36606c81ba8cdf 0x1d96358825104fd 0x1d9e0fe81010375) (w 0x12e425d832d0eb1 0x1af23acc4e9041e 0x9442f146bd89a6 0x13b43ac47698482)))) (q (q (q (w 0x1dae09783ce8eb3 0x25c1a183490bc5 0x128c155852a812f 0x144a2f1c4b90976) (w 0xa3c1a5853b04a2 0x1db624a81d48a27 0x9f23b7c2910805 0x79c253427d84f2)) (q (w 0x95c3b4432d865a 0xa443ab42578476 0x1d5e15283290a56 0x25a3b4c0ad00e9) (w 0x2b40d34087810e 0x69e0098276812f 0x14623b8c2a90e01 0x21c18347738422))) (q (q (w 0x1dd604a8304810f 0x1bac057c199015d 0x42c20383aa8eef 0x101c1d6477987ea) (w 0x1df61fa810b0ef7 0x1b9a3bbc2ef0eed 0x144014477f8062 0x13b401783108053)) (q (w 0x3cc04286b10186 0xfac369478185de 0x122412a859f0da7 0x8e438f8599021e) (w 0xbbc2c185b50606 0x7dc0fe85188b6b 0x1e0e04a85768e3f 0xbbc2da8785860a))))) (q (q (q (q (w 0x2542b845b583ae 0xbbc2da87848ae3 0xe9e1cc83a68b6b 0x12fa2bac0950ae9) (w 0x108a25fc491044e 0x1e02211c43f0302 0x16d41ab83d10126 0x108c3ab478186fe)) (q (w 0x1af4298825b0b42 0xd8c07b85470a9a 0xcfc1a8849d0616 0xa2c148856f0b22) (w 0x24c04283290a56 0xaa4295828f060e 0xca417785830c3a 0x1dc430e425b8b6a))) (q (q (w 0xca412d83490b06 0x1b4a12dc7810b6a 0x96a211c489021e 0x51212dc57703ae) (w 0x1da20c5c18b0322 0x74271809703d2 0x6643bb81b9060e 0x7a627e82ef015e)) (q (w 0x164412d809506fd 0x1534375830686ff 0xca43808363051e 0x150c0f4853c86c7) (w 0x2bc194836304fa 0x48c0b741e985de 0x8ac0fe850709ce 0x14ec0cd83bb045e)))) (q (q (q (w 0x6ec15482af055a 0xd2c06281b90a4a 0x5c00e80010a56 0x254183853f051e) (w 0x96c2da832905de 0x1562091c37f06fa 0x53c2a4804f02fe 0x13c427d80c901b6)) (q (w 0x1c3c0dd801d09c6 0x2a405281ff01da 0xc1c38082a90622 0xdfc1be832905de) (w 0x48c1a4825b0132 0x22400c404f8b6a 0xdf40f485b48033 0x2a612d804f06fe))) (q (q (w 0x13fc23183a1020d 0x1da427684dd094e 0x740fd80d70406 0x2642ea81b7060e) (w 0x13c05781990152 0x16d419482ef04b6 0x88410d8144809f 0x2be1cc86e68153)) (q (w 0x130a027c04f0b4d 0x75c2c140c98572 0x1d3406dc57701af 0x95c0434123809e) (w 0x21e1a182ef04a2 0x53e2c686e90b15 0x167a091c0950245 0x93c12a84cb0dd2)))))))) (q (q (q (q (q (q (q (w 0xbbc18682ef060e 0x1d3402781230b06 0x60411a404f809e 0x59409041238422) (w 0x7a6120827282ff 0x1c4c35882a304fd 0x2f404983830ca6 0x60c3ab41fb86b2)) (q (w 0x9142108303010e 0x145c27085110ab6 0xd409085090a1e 0x7341dc8169033e) (w 0xbbc18885bb0392 0x80e12083b2810f 0x69a10dc28b0a55 0x9142108307059e))) (q (q (w 0x143c28b84e10ab6 0xee40b481210a12 0x12ec20784a30556 0xcc10985d3015a) (w 0x13c2d482ef061a 0x21404984ec815b 0x8860a48236834f 0xd7c1ae8359010d)) (q (w 0x2ac0278213012e 0x9c204bc0d7010f 0x106425b42458516 0x25c05680d684a3) (w 0x21c05640978aee 0x25c17786b4810f 0x2a42288144815b 0x7406c862281af)))) (q (q (q (w 0x25c3b086b1002e 0xd74147827f0602 0xa3c295804f06be 0x13c1af835d06b2) (w 0xbbc04b8775015a 0x1ac433b870a81b3 0xa3c2f18513042a 0x1d9212dc2550482)) (q (w 0x9c6120828f0686 0x8b40dd8151088d 0x29406287590456 0x9a413885e304b6) (w 0x13c1208267036a 0xc34019828f0602 0x25c06c85a905de 0xc4a116c0ad06fa))) (q (q (w 0x93c12a814f0682 0x8fc177830d036a 0x2b4116828f0482 0x95a027c04f01b2) (w 0xc34116857b0682 0x2b402785a9014a 0x25c2df80d905de 0x25e0a68106809f)) (q (w 0x13a052c1b9036e 0x18ac1e5404f810e 0x2b60478568810f 0xbbc2d481fb0619) (w 0x53e147852a81b3 0xf2a0dac17901cd 0x10cc15b41fb8852 0x1bc41d5422d87e2))))) (q (q (q (q (w 0x1bc212dc3af04af 0x961d783ab004a 0x30a138c34f0509 0x128213ec04901e2) (w 0x55a145c48b09a2 0x19fc32542ab849a 0xc0602180c0855f 0xc4608586470275)) (q (w 0x19320efc1b103bd 0x11c41d74313803a 0xe84183434388ca 0xd7610f84508693) (w 0x1c721afc0f10c49 0x2ac2d785b30456 0x7221b1c1db0b06 0x53c182437f8142))) (q (q (w 0x16c0a2414f860e 0xece10687728743 0x11fc0d481fb0289 0x108624c80a903aa) (w 0x14aa214c0150375 0x10cc1e54451859e 0x21e04383ce8943 0x129e30580970b5d)) (q (w 0x12440a286090941 0x6360c685f68943 0x1722278c0ed0ad1 0xf9c356421f843e) (w 0x13f60c0871e89f7 0xbf2287c4150e65 0x17c40f9807b0676 0xdcc381407b8352)))) (q (q (q (w 0x7ce24286ca8353 0x18ea19dc0f90ce1 0x125c342437387b2 0x144e0d0876887b3) (w 0x19d228bc11b0bdd 0xbd42894531842e 0x14ee07886c28a27 0x14fe237847b03a9)) (q (w 0x35a2a1c1530881 0x392054c0a90c6e 0x10c415b40d7819e 0x1832072c39d07d2) (w 0x102425042b78456 0xf742ca44098316 0x75410584ba8943 0xf3c1e6847f0822))) (q (q (w 0x17a4187824f0142 0x3121e7c3590932 0x15ca137c5d104de 0xf742bf454787ba) (w 0x31413485e88ab3 0x156e17780f30ba2 0x1602250c3e30941 0x28436c457387ca)) (q (w 0x16060ce81b88aff 0x1d9c0dd81030a91 0x8cc27e82348b6b 0x9422dfc20f09fb) (w 0x1c440334251842a 0x153a070c0cf01c2 0x188a2a7c1290932 0x1cbc11945c9808e)))))) (q (q (q (q (q (w 0x83a2e9c0ed0d6e 0x1b7c2e9420f8306 0x11d430c45d383fe 0x12d41058411079a) (w 0xd641e784590b56 0x3dc07043cd8932 0x80428c40e180a2 0x83c11b43cf83f2)) (q (w 0x4f438f420f8466 0x31a09ec5bf041e 0x6da063c33509f2 0x1c8c32a419b8336) (w 0x1d6c05585bb0822 0x354063420f8156 0xbd42898509061e 0x11c0f187150242))) (q (q (w 0x2fc2ab81650086 0x66438e81cb0dfe 0x8840dd40c78156 0x7f42ab40d583fa) (w 0xbd61f2843e8443 0x1afa160c24f0581 0x60c1d9430f86d2 0x9fa19ac2370466)) (q (w 0xf3c19a44f9859a 0xa5414983a88a27 0x2342e945bf85d6 0x10a621480c48ba7) (w 0x171a2f1c081079d 0x2ac32a86330966 0x1384040861e8967 0x4fa286c5090a1a)))) (q (q (q (w 0x84c10743a5874a 0x20430f84e8841f 0x12e22e3c5190103 0x10e210bc4a5042e) (w 0xc7c0ba83c70572 0x131c26484790a7e 0xc841454175892a 0x129621386448517)) (q (w 0xc7a2f4c46b062d 0xf5c33245ef85da 0x1b3413245f7847e 0x30c34182748c13) (w 0x11c0cc87448c1b 0x2fc06281b70056 0xf601e81d48c33 0x1b922f4c4650bd1))) (q (q (w 0x2fa30ec43104be 0x90a009c0c30026 0x1a8c05f80c50056 0xebc010813a8487) (w 0x5c2b1461f8222 0x31418483050056 0x197c11a4625817e 0x67c01685e48c67)) (q (w 0x7240e680130186 0x100a009c4f50c66 0xeba0cfc4f70aaa 0xa3c122440387d2) (w 0x7c60f88360848b 0x1a5227bc2130b75 0xafc37942a7854e 0xafe07484930576))))) (q (q (q (q (w 0x22604482f30609 0x3122aac2b104c9 0x13a2f2c0bf0e72 0x2ec370463387ca) (w 0x18ee0c0873c8c6f 0x53a322c0a70b79 0x2ec05446478cc6 0x123c19083168c9b)) (q (w 0x21404984e88cbf 0x19961938318810b 0x1b92338c05501b9 0x11dc25484ab0812) (w 0x134c35f842507de 0xc7404c85d88813 0x17362e683028957 0x19de05180810a25))) (q (q (w 0x192252c25f0949 0xc5a15ac06d056a 0x19fe24b83c9057a 0xaf615c82bd0631) (w 0x1a1602180a70185 0x114234ac39d0a95 0xd9c36e4451858e 0x12141ce840286cf)) (q (w 0x52c0a481ba8807 0x114e26984528d5b 0xa1205ac0b50d11 0x1ad616e868985c6) (w 0x11a6364846907d9 0xa4e1a782930725 0x129209ac1350795 0x126c18f4393892e)))) (q (q (q (w 0x10c27144a58176 0x6d426646bd808e 0x18be209862e836b 0x1c6234dc0310d35) (w 0xf9c1c94035806a 0x193607a864c8727 0x4aa102c04d0409 0xc0a361c39d07d6)) (q (w 0x1b1a364c0930ac6 0x52c11a46c781e6 0x1a602c80688d97 0x10fa366c14b0025) (w 0x5dc21d46d387c2 0xb661f082d88dbb 0x8e011829d0499 0x188c04880150ba9))) (q (q (w 0xc1c23081b8853b 0xbee17d84ac8c47 0x7520e8c1d109dd 0x1264096862d02ee) (w 0xe7437b854a895b 0x96a277c2f9001a 0x12241ce807b037a 0x2e17c84790016)) (q (w 0x2c0e784ef0795 0x98a005c39d0932 0xf2c0ea82b9016e 0x120c0f6800d0a96) (w 0x12641ce81a30016 0x6fc012400d8912 0x2c0f7800d03a2 0x2e244839d0932))))))) (q (q (q (q (q (q (w 0xeac0ac80250381 0x4b40a2800d822a 0x2c24481a3073a 0xeac20386dc80f7) (w 0x120c0a281bf0982 0x1dc03c84ad03aa 0xae400584890346 0xe7403d83cb0a96)) (q (w 0x5640e040778932 0x1e624481150756 0x1e40a280b30959 0x68c1ce800b00ee) (w 0x51417e863c8017 0x9420382830382 0x2408b83ab04c6 0x3642ad40778912))) (q (q (w 0x169c2c4859106b2 0x92403c840c80f7 0x1dc1d783ab004a 0x18b4097800f022e) (w 0xe7424c83cb0792 0x1de00584890346 0x10340ab86ef0755 0x17ec24182fd0502)) (q (w 0x12240d1839d0932 0x2ce03b84250016 0x12240d1839d0019 0x1124225838c801b) (w 0xcdc140824d0752 0x7b424182fd0672 0x7640ea832500f6 0x4bc2a5803b0c56)))) (q (q (q (w 0x12240d1839d0932 0x2c00780770016 0x36600680b3028a 0xa1419c83370719) (w 0x109c224844b0906 0x1ec192840d03d6 0x940ec82490382 0x36408b83af0756)) (q (w 0xe7424c81450166 0x3403b84890346 0x12b43a7854a80f7 0xe7403d812d086a) (w 0x1aaa03bc0770346 0x9843b5407b8912 0x7ec20640b38932 0xa143038145025a))) (q (q (w 0x45c1d783ab0492 0x68c24c800d001e 0xe74059800b0912 0x2e03b86e904be) (w 0x3604e809f001d 0x8ca005c3eb0015 0x5fc0e54077817a 0xbcc35940b38392)) (q (w 0x13fc28284dd010a 0xc2205ec043008e 0xb3c0f840d98d92 0x133c2344117854a) (w 0x4be1f186a6825b 0x19fa0abc37b057d 0x3d4054415984be 0x5fe11f85cc8153))))) (q (q (q (q (w 0x167a0d1c0830b01 0x1df421041bd87ba 0x174437182390142 0x93c094804f07a6) (w 0x12a418741bf8dd2 0x87432441cf89a6 0x7560eb878283a3 0xf2a0e8c49503a1)) (q (w 0x124423b85fb02e2 0x73c35a844e82e3 0x76626983d3084a 0x4c42e181d3098d) (w 0x8425483690276 0xb8c1268009050a 0x1df4085845505ba 0x7642508191080e))) (q (q (w 0x4c626983d30282 0x4c4269837103a1 0x87c26441d3809e 0x13c098837109a6) (w 0x7ae1ee856c83b3 0x7b60278131043d 0xd342ea809903d5 0x43c2a380d10daa)) (q (w 0x74c2ac84a101fa 0x10ac142842d028a 0x1924239840903b2 0x13c1b8813103da) (w 0x2434b40d189a6 0xeac1268021089a 0x119423880d10686 0x134c1e981ed0c92)))) (q (q (q (w 0xdc420484a103a6 0x764216804f0262 0x1274192838c81a3 0x34426982e30616) (w 0x2642ea413186e2 0xeb407e810f0a8e 0x4c41a7829903d6 0x12842ac80d1080a)) (q (w 0xf4c0e983710812 0xf942d04099809e 0x266027809901a3 0x1224211810f04ad) (w 0x3440274131873a 0x160c0ea81be83a7 0x25406341bf83a6 0x4c42bb83b5037e))) (q (q (w 0x26004804f07a6 0x24098c55f009d 0x26410785a68013 0xe74185854f0b06) (w 0x2402783d30262 0x69a004c04f037a 0x26606280c3014e 0xd6c1aa827f0d7a)) (q (w 0x6fe16687528263 0x10c32b86670d71 0x14bc13f8099008e 0x74e1a2834101e6) (w 0x10c27681a70e7d 0x13520eac099008e 0x67c21f41d987e6 0x5940b683c083d7)))))) (q (q (q (q (q (w 0x7b63a0859882cb 0xfdc0f641ef890a 0x16ca0f6c1ef0516 0xe5405081ef81d6) (w 0xfc421c82b3057a 0x131c145817707f2 0x122c23c846b0b72 0x5de190836d09a2)) (q (w 0xdb415881ef0729 0xe44318827083df 0x7bc29d856701f6 0x7b42a084d1012a) (w 0x197c19086390142 0x5de30d836d02ee 0x17a20f6c09502d5 0x1b640b541ef8c12))) (q (q (w 0x5ae38b81770b4e 0x16640b587350b11 0x1d820b5c1ed090a 0x2842e741ed8f06) (w 0x16240558716843b 0x5ae235816b043a 0x28418c824f0c5d 0x15dc10983db0db2)) (q (w 0x4d414f806c843b 0xe3c37d843b050a 0xc64388847d04be 0x13407c83670636) (w 0x167c1f8837f016a 0x123c0cc843d043a 0x7742bb836f0642 0x160c0bb85a70426)))) (q (q (q (w 0xfe426a413583b6 0x4d42ae8566843b 0x169c109821d0b42 0x76c2c1816b02ee) (w 0x5ae07883c4826b 0x162405581dd03d9 0x4d60ed8583026a 0x5de067834d0679)) (q (w 0x2609a80090b49 0x7762d2826f009d 0xcc15183410ccd 0x1c4c1c185a90702) (w 0x242c882ef061a 0x9ac37141ed8126 0x19bc02786b10186 0x24c0f6835706a6))) (q (q (w 0x242c882ef03ba 0x242c880f30b4a 0x30e0fe87308013 0x33c0da41dd814a) (w 0xd8c00441b58952 0x80a004c0090c36 0xc2418282f105e6 0x1acc148856283db)) (q (w 0x14a210ec23f0612 0x12140ec4257834e 0x7be23581ee83b3 0x1a8212dc0850a31) (w 0x1acc02380bd08ba 0x17ec2f8425f818a 0x8c0ad426b828a 0x9c61cc83a484df))))) (q (q (q (q (w 0x8d40af81630781 0xefa0b2c4e702ca 0xbb422e81cb0d06 0x93c2f7428188c2) (w 0x97a141c6150d66 0x11c13b425f81da 0xa6605383008517 0x153205ec0bd0209)) (q (w 0x198c1b0814f034e 0xa7e2b18306820b 0x1ea01cc2bb0071 0x1622158c39d07ce) (w 0xdac0bb42bb8012 0x46c28b816e82ef 0x59e10c8167083a 0x1c9a0b7c29d0cad))) (q (q (w 0xbc400b8289014e 0x2fc1c280c505e6 0x23c309863f09be 0x90a077c0ef068e) (w 0xdb40e842438cfa 0xafe0fb870e83a3 0x6da177c2fb0509 0xacc17540198032)) (q (w 0xbee16a84428567 0xa1206bc37701ad 0x4d42c842498492 0xbf6340813c826b) (w 0x189a14bc2970565 0x11dc26242b380ba 0x1b4a180c3ed084a 0x4940fd430585aa)))) (q (q (q (w 0x2d61bc80b4824b 0x100a0fdc31d0ad5 0x89c073430d8786 0x183c33840e780b6) (w 0x27406580e7019a 0x37402a80cc8197 0x4c425d40dd81ce 0x128c0f841318bae)) (q (w 0xfa41ce830c844f 0x84c18085a6861b 0xc8a180c7170416 0x74c2fa430f85ee) (w 0x107c25d41d38d1e 0xc8e1aa852f0a2a 0x18042e483450cae 0x7f40fb85d70b66))) (q (q (w 0x3cc04a8213036e 0x195c36c43258332 0xce60fb8740866f 0xcf638b86c10c35) (w 0x21a1a6c7550bd9 0xed408c875502ba 0x16cc0fb80a70bda 0xbba0aec2210b5a)) (q (w 0x49426c4221835a 0x84c09842ef8866 0x6b414384bd0b4e 0x121438b848d0442) (w 0x3cc3578411073a 0xc34155406f80de 0x1bc0a287790216 0x564095800f05de))))))))) (q (q (q (q (q (q (q (q (w 0xe74242837d091a 0x4ae0f986af07d2 0x4ac17c86c3001d 0x1a7c21882488257) (w 0x103418884d9078e 0xc341d580210892 0x7cc09581110806 0x12141ce83e90d5e)) (q (w 0x1d1c28a411186fa 0xffc38d81810672 0x4ae2d083e1060a 0x3cc0088411012a) (w 0x7dc0fe83228263 0x18042d685d7068a 0x185c1098159866e 0x2540cc8131087a))) (q (q (w 0x4c600887170c36 0x4ec1e383790bd1 0x1c6c2b3817d009a 0x169c0dc80fd05b2) (w 0x6642d0832507c2 0xfc43628411012a 0x6b638b861b0262 0x4b418081590b4d)) (q (w 0x6640088131035a 0x4b638b861b012a 0x1c5c19280b50b4d 0x4b62cc812d0c36) (w 0x19842e080a10b65 0x11f407983250b4e 0x16641f8812d0266 0x44630d87170222)))) (q (q (q (w 0x1234330849f0985 0xfc409984770b4e 0x1c5c30d8599064a 0x1044212812a825b) (w 0xc942e485a7025a 0x186c04a871701e6 0xc7a095c1110b32 0xc3c1ba861f078e)) (q (w 0xeac1268285089a 0x182c07e8403061a 0x123421385b30142 0x44430d837d0e2e) (w 0x1abc1f4839d090a 0x5742d3411181e6 0x25438b8199091a 0x512096c0f30c36))) (q (q (w 0x42c17c864b00de 0x123430283ab004e 0x39436183e9090a 0xaaa013c39d045a) (w 0xd7410281450816 0x5f40c2856701ea 0x198401383fb05f6 0x16fc11684af0142)) (q (w 0x10442d0812d01ca 0x4441ce84850d5e 0x2fc1be812b07d2 0x186c2b7809501e6) (w 0x9e2c48135067a 0x9a037c083017d 0x3240f740278012 0xdb4064c4670bd2))))) (q (q (q (q (w 0x44632d844481cb 0x4ae17685230b79 0x4b608d811d04b5 0x117c22e83490285) (w 0xdc2aa4131812a 0xe402a862700ca 0x50e1bc82ae8267 0x4420acc4670761)) (q (w 0xf7425941118832 0x5441b9415d84aa 0x3b404680d4835b 0x7ce104857683df) (w 0x15da089c1130aed 0x7042bb41098212 0x27e04f85768383 0x15da04ec09d0aed))) (q (q (w 0x4342bb42058912 0x75e0eb8576821b 0x15da0d2c1a50aed 0x43c2bb4207840e) (w 0x45608a8576821f 0x15da104c60f0aed 0x64c2bb407d80fa 0x8860d885708327)) (q (w 0x15d2066c0cd0aed 0x6c43c1422d8362 0x1e603c85768363 0x15da03dc07b0aed) (w 0x2c2bb400d801a 0x92615885768017 0x15da065c0cb0aed 0xf3c36840dd81ba)))) (q (q (q (w 0x3b410985db08b6 0x91c2ec808a84ab 0x5c00a86228117 0x26c18981ba802f) (w 0x96e05184e8848f 0x81e0d282070381 0x37606e80e70411 0x39e0b4816d0bc1)) (q (w 0xf20b6c5630e6d 0x4541d6403d8076 0x44c0e04115880e 0x39c25b411383e6) (w 0x66e0fb819a8557 0x60c22081530461 0xac604a853a855f 0xb6625482f702ed))) (q (q (w 0x10fa177c2d505e9 0x20412a42f5858e 0x1c243ae425581da 0x8ca088c4130222) (w 0x57c3ae42fb8d96 0x2dc18f415f8cb6 0x189205bc49b05f2 0x1142144c3090512)) (q (w 0x26c04542f985aa 0x24c04287428117 0xc0613e853b07aa 0xa8e13b82a3025d) (w 0x5b212fc08f04bd 0x4c408181b30cd2 0x13d412a4103847e 0x6ce10980ed0d0a)))))) (q (q (q (q (q (w 0x40a040c0a30101 0x8fc3a0860b054e 0x40e0cc83990d36 0x50a12ac6450ea9) (w 0x86415541438926 0x134025800e8557 0x104c3ae85b6860b 0x72c108873c861b)) (q (w 0x51c03c8197038e 0x28c05384dc8397 0x1c8401680b2861f 0x13fc283830f0bfe) (w 0xc3e0cc80b3894e 0x6340c986a90199 0x64e0f18674831b 0x8cc0f781610a91))) (q (q (w 0x31405f82370056 0x15ba0f1c08d03fe 0x3cc27841ef8d6e 0xc4e13d83608623) (w 0xab40c0823f03d5 0xd940fb82a50d1e 0xe0c06a861905fa 0x25402782d501e6)) (q (w 0x8742fb432387ca 0x155c34c871e843b 0x1a1439680a309d2 0xc960cc80f30b92) (w 0x19aa0e8c4d303a1 0x11940644337804e 0x39624980e48193 0x6d20afc16302bd)))) (q (q (q (w 0x3d406e416386ee 0x6d61f182a281bb 0x1ba00bc093002d 0x1b34119406f8146) (w 0x43c1d742a3846a 0xcf61fa8339840a 0x1440ca80fb0c81 0x4a41f7813a8693)) (q (w 0x157c34a81bc869f 0x644085813a86a7 0xec01b83578842 0x49c2af81bd06a6) (w 0x2ec1ab403781a2 0x1ca40fa815a8077 0x101c1d682390046 0x2ec09c84210322))) (q (q (w 0xf2c15c82630076 0xd4c24c800b073a 0xee068855f037a 0xb61ea802d0e41) (w 0xb438c81f70b69 0x1d9c32185c502d2 0x49e129821c805b 0x14ac06f82870e49)) (q (w 0x7d42a082f101f6 0x8c39484ab060e 0x159c2c881b10472 0x12aa011c33f0562) (w 0x3ec062856f04d2 0xac42b381b101d6 0x60c117854881bf 0x10fc22380c5082e))))) (q (q (q (q (w 0x1684120826704d2 0xbc41fd8405060e 0xb9402b852b0542 0xac42b38591050e) (w 0x6c412c81ed067e 0x2da02bc56f04a6 0x12c026800f06de 0xe1c1fe8284816f)) (q (w 0x14343bf416985be 0x31422f819d0086 0x6c40f780ed063a 0x59427f41ef81a6) (w 0x14940db80a5029a 0x674052416588be 0x1b9a131c50109c2 0xb4131850902ca))) (q (q (w 0x3140238043057e 0x5a2016c1c30362 0xc6405b806d05ca 0x19340c780550266) (w 0x3cc2c880bb06de 0x126c2b7802d01d6 0xed415d858303de 0x7a2016c2b10ace)) (q (w 0x1cc405240b7802e 0x66408181fd0d32 0x6c415f802d0b5e 0x134036402d816e) (w 0x78a029c053031e 0x23604681ff0852 0xde09480370075 0x18201dc0ed0119)))) (q (q (q (w 0x98400780e900a6 0x12941c582b90712 0x18a4266826b0636 0x12040d584bf066e) (w 0x1db429f846d08fe 0x18609482250932 0x11ec233809f0225 0x3ae20a82f4816f)) (q (w 0x302089c1fd0ea1 0x4ea017c02f0066 0x19cc317403382fa 0x6c2ea41658a36) (w 0x12c345401b803a 0x6ae1328664803b 0x17dc1d382a70cb9 0xfbc09241e38732))) (q (q (w 0x101c0c88454824b 0x3c430641e987ea 0xa142b382f70092 0xb7416182e305d2) (w 0xa3405e827683df 0x1a8c33c815103c6 0x1664265817f035e 0x114c2278170817b)) (q (w 0x40c2cc4151884a 0x1920b8c59f0b06 0x172c0be806b052e 0x13f2032c41102f2) (w 0xcc4191417989d2 0xae401e81aa82ff 0xc6c31083190902 0xf624a8379044a))))))) (q (q (q (q (q (q (w 0x177c168809502fd 0x6ae079858702ff 0x2920d7c49d09b5 0x13c2bc41ff88be) (w 0x89405d817484c3 0xaec2c181af06f2 0xbc417c827682eb 0x17541848307002a)) (q (w 0x145200ac09b0036 0x16cc34c80d50c9e 0x26e15f8685053a 0x6640bf859d045a) (w 0x13d40bc417f81e6 0x5fe0bf817482f3 0xafc081801503b9 0x88418e86990b5e))) (q (q (w 0x6640bf858d0b1e 0x130a081c1750dda 0x43c07a806502b2 0xfec26d859f0ade) (w 0x10fc2cc85670082 0x8e411f818504ea 0x1a3c15282a9055a 0x1274257849306ca)) (q (w 0xd440df804f0206 0xe141a385df0652 0x19615d86ed05aa 0x3c0cb810d0381) (w 0x28405c81c9001a 0x3cc032415980fa 0x8240ac40658b42 0x130c3438437057a)))) (q (q (q (w 0x19dc35b417f8926 0xc5a056c569015a 0x132423c86cf0d4a 0x3a0c2c493098e) (w 0x87c0bf80b70d9e 0x136c06481850416 0xde405680b780fa 0x163c24e86850246)) (q (w 0x2b6376804f0b0a 0x2b41888379016d 0x40c032804f0b0a 0x12743768175064e) (w 0x2b632881e280cb 0x2de0ab80d70509 0x2ec1bc86f50079 0x26a01ec49d0926))) (q (q (w 0x3cc0cc859f0362 0x160c01e82ba8137 0xf624e83270136 0x1a4c11c83970671) (w 0x4dc0bd409b8d1e 0x63410f842d00b6 0x65407a8115028a 0xb0c16b8239040e)) (q (w 0x18941c280d900fe 0x43c102809b07a2 0x6fc34281d507ea 0x2b204dc0ef0ade) (w 0x6fc04d85990996 0x36c21e859f01e6 0xf60de8065007a 0x1642032c32b0ebd))))) (q (q (q (q (w 0x89405b403d807a 0x7b401180570176 0x6c406f825904a6 0x34c2c1837d005a) (w 0x94c045821c8047 0xb40d8859904b2 0xf437680238046 0x15e01d856e805b)) (q (w 0x129a016c59f005a 0x5415f85af0186 0x5c4360839f0b42 0x1bb40cc86990386) (w 0xb615d802d0b3e 0x138c32b81a100e9 0xbc419783070482 0x67c075852d03da))) (q (q (w 0xbcc35e40758a2a 0x8ec167814f04ee 0xa6403a827904f6 0x9642d840758a2a) (w 0x24c042812d0cae 0x8341d9851500ea 0x7c32c40758422 0x3e402d818901d2)) (q (w 0x14c034800e803f 0x7c0668055031e 0xdb403e81630e22 0x20200fc0f90926) (w 0x23c35b85130d0a 0x84400f856f01da 0xacc142405b8416 0x56418c81a902d2)))) (q (q (q (w 0x17dc2cc82050816 0x154099815b07f6 0x7c10f810903e6 0x8c4368817d0ade) (w 0x36c2b380f900b6 0x1684249836d06be 0x16c2b0856680d3 0xdf4114807502a6)) (q (w 0x3424081c080b7 0x63c099801d0e0e 0x7c0ac821f00aa 0x9c402d401d81f6) (w 0x166202dc20d0422 0x56c10283fb0bee 0x42402a818f003a 0x15742b3801f043e))) (q (q (w 0x1bb40fa80d300b6 0x1a1405185c6803b 0x1adc10081f90246 0x742b780ed011e) (w 0x167c2d0806901b6 0x76016803d0576 0x7e06e804d01c1 0xecc28a80850bc9)) (q (w 0xb6108822b0d0a 0x137402180310e41 0x117c0ce810709fe 0x2543a081b70376) (w 0x167c0e88147048e 0x16c2d7858280b7 0xaec0de803d003a 0x167c011854080b7)))))) (q (q (q (q (q (w 0x8e0de805b007a 0x42c2b381910629 0x5c429d8143080e 0x6f426980230386) (w 0x16c0fa85410362 0x8e15d803d003a 0xe9c19d83010acd 0x2f42cc84cb067e)) (q (w 0xdb421e81ef03d2 0x134c0a181470926 0x7401e81bd0b3e 0x174142401d8046) (w 0x7600e82ba8047 0x1cea01ec16f017d 0x1bf42ab820d0306 0xa7409181990bf2))) (q (q (w 0x3bc2b7405b81e6 0xbaa02ec5910b06 0x1b415a815b052a 0xbc417c406980aa) (w 0x1d614186b30612 0xcb42e082ed0d75 0x90c05080a709da 0x12bc07986b900de)) (q (w 0x4405a406f812a 0xb41bc812a8103 0x53424882bf0d66 0xc3c04a85d50b5e) (w 0xed424e83270102 0x982045c583003a 0x6ac2c2408f8ae6 0x22c0478095018e)))) (q (q (q (w 0xca045c01d076a 0x2c40d1871b01fa 0x13cc2d0802b0082 0x2fc015801704c6) (w 0x25418581c3018a 0xfac1e58411073e 0x74248839d0252 0xce2c880d101e6)) (q (w 0x2a407a818f00d1 0x1acc1a8856503f6 0x31402085df0a76 0x7d407980bf0142) (w 0xbcc07e8095036e 0xc2c003819d0346 0x2fc01580170386 0xcc04a80f3018a))) (q (q (w 0x8fc347816c80d3 0xac0348597037e 0x3cc06280bf002e 0xae0198705012a) (w 0x14ac29e86bd0369 0xc2417982f10696 0x4c411f86b3047a 0x174c015858f0b16)) (q (w 0x4a424880330e0a 0xaec0458095003a 0xc3c36080148057 0xed41f2839f0b06) (w 0x8fc03a40338b42 0x542de830f0142 0x53436082bf005a 0x160c04a85d50b5e))))) (q (q (q (q (w 0x1c141b68491076a 0xac00e85a10066 0x2ec03040338576 0xac019801d06da) (w 0x11d431b402b8576 0xfbc21285830252 0x1644330806e8067 0x16bc040830f0262)) (q (w 0xc9c1da84af0066 0xaec00e802b093a 0x54430e86888067 0x134c1b686bf08ee) (w 0xcc030c2bb039e 0xae00e802b07de 0x3cc0e9403381b6 0xfac2c885a10996))) (q (q (w 0xe7419c406987a6 0xd9434882390996 0x17d42ef8341068a 0x16442d080d101e6) (w 0xac00e84af00d2 0x8d2034c0330616 0x14b404c83b300c6 0x18e07982cb04fe)) (q (w 0x3d402a818f00d9 0x18e169806280ab 0xe7412481250199 0x1a3c13f406d8922) (w 0x6fc2af84cb0ca2 0x174079806d03aa 0x1a4019802b0386 0xce15d8591003a)))) (q (q (q (w 0x4640e3820d0395 0x160c20681550276 0x12a417b8483032e 0x93414280110042) (w 0xebc012861d0536 0xfac08782050756 0xac248839d0016 0x14c1d0400b803a)) (q (w 0x144026835d00ce 0xfc006800f003e 0x3ec16c80cb0e22 0x97c31a856f0ace) (w 0x1c142d084cb0b32 0xac019836d0016 0x182005c2bb003a 0xcc00e800b07de))) (q (q (w 0x3628781ea8017 0x77a008c1a50c0d 0x1243a4401d893a 0x43c1fa813a803f) (w 0xae32b85fe8043 0xce177829105f9 0x140c35e80970345 0x5c1ad835502da)) (q (w 0x9b414f40178086 0x14e1c182c500a3 0x17627180710149 0x169a011c02300d5) (w 0x5c30c40618016 0x25406281bf0616 0x11c021806100a6 0x5e04a81bf018a)))))))) (q (q (q (q (q (q (q (w 0x8e07a82e70045 0xb9c01182e10509 0x39c25d4023832a 0x3cc00b40538432) (w 0x12d415b84ba802f 0xc7c101867a80cf 0x1692034c24f04b2 0x7541e8406b8e2e)) (q (w 0x8e07a802280db 0x1be1ad841b0975 0x1c62d9825b0669 0x143c38d863b0b65) (w 0x6e4080807103ee 0x2541ed85990b92 0x32038c1990d0a 0x7dc287871b0302))) (q (q (w 0x1c41cf85af03fa 0x3cc03583db05aa 0xd042d080270b3e 0xe8a006c5a5068a) (w 0x172432b85530802 0x1ae2cc84cb0732 0x101c085826f0759 0x1ac2d940718322)) (q (w 0x7d4038859907ae 0x167c07983f9087a 0x50c2d78147004e 0xd142d381db0b06) (w 0x1b2035c43d0c2e 0x3cc38b821300de 0x3403580270b3e 0x1941a5400d8b4a)))) (q (q (q (w 0x84c2bf816480cb 0x1694006813480d7 0x38c01c831e801b 0xbdc0bb80cf08de) (w 0x1b6120828a8073 0x17d203ac25306c1 0xdbc3264081801a 0x7542eb827e8117)) (q (w 0x1682047c0f30426 0x88430040818102 0x25e2be86108127 0x4d204dc6030b35) (w 0x162a040c5a50102 0x139403840938126 0x2a6072868c8147 0x13e2056c0270b3d))) (q (q (w 0x5cc2eb806f03aa 0x2b407985a70426 0x7642c840ad8e2e 0x180c2ca40ad815a) (w 0x5cc166808e816b 0x25c10980b500de 0x26c05681db004e 0x18042cc406f815a)) (q (w 0x1bc09a408f812a 0x1be04085a5001a 0x51c03881f50031 0x1a140a18199073e) (w 0x3cc26781db0b06 0x204037808f07f2 0x50a00cc00d0b4a 0x133c0ed857b0146))))) (q (q (q (q (w 0x2a2047c1d907e6 0x24c26780270642 0x3400c808f07f2 0x362d2808100de) (w 0xaea00cc1290841 0x8c2b3400d801a 0xaa013c0410092 0x1a14015c5150eaa)) (q (w 0x8cc0a48161041a 0x12614e82370bce 0x17b42ed845b04a9 0xaa037c0f30426) (w 0x1bc2d186850246 0xa7402481fd03ee 0x1dc0db406f81e6 0x1c24199811680ef))) (q (q (w 0x1d54128845b00a6 0x1914089807703ee 0x84c36b86db0bda 0x1bc2c7859307ca) (w 0x168a029c00d0332 0x13a438f805b0d8e 0x3cc04880830d0a 0x16e0cc83250d32)) (q (w 0x1aa037c14b0a85 0x164c0ae8585064e 0xf7424e805b0b1e 0x9d2029c00d00a6) (w 0x972017c043005e 0xbf41ad8527051e 0x17d42fe85df027a 0x161a02dc0f305aa)))) (q (q (q (w 0x16c2d0406b802e 0x4a41e6806a80b7 0xf4c1f286ed0ae6 0x169c006805300b6) (w 0x17d401985de80a7 0x1684079800d0826 0x2c2c880530b4e 0x2c0064033801a)) (q (w 0xb1c167805080a7 0x7dc0fe802c80a3 0x1a1414e804902f2 0xe6c29a8064805b) (w 0xa3c08384ff0a0a 0xbcc04483070d66 0xbc003819d0346 0x25400683e500da))) (q (q (w 0x10c0238050805f 0x2fc06280d5005e 0xdf4016808d012a 0xb1c0b6402d8066) (w 0x1784098823d0e12 0x8ac0fe802b0166 0x6642d780150532 0xafc04a80ed07ca)) (q (w 0x1d5c2d54015801a 0xc1c184822b045e 0xae04a80ed0e52 0x4a43268141010d) (w 0x132c2c1839d07d6 0xac24b801506de 0x169c2cf856f0ace 0x3b400683e506fa)))))) (q (q (q (q (q (w 0x1624019802d01e2 0x674111805c802b 0x142c01e86bd023e 0x11c0c985150a06) (w 0x31405f86190086 0xae209800d07ca 0xb1c16782270a35 0xf94088821504a2)) (q (w 0x1864037802a805b 0xf941be802d012a 0x1522015c413001a 0xbe0628043008e) (w 0x3435681ad0375 0x5401580328093 0x18bc25180748057 0x14620982130ec6))) (q (q (w 0xd61dd80350779 0x115c0db822b0b6d 0x14dc028803508be 0xf943a580670a32) (w 0x341be802d0826 0x254024402d812a 0x341f2802d00de 0xac00a80330826)) (q (w 0x3200ac0530b4e 0x562d080150c66 0x6200ec01d0019 0x68c07e834f0322) (w 0x10c02380a1000e 0x70c06280bf0082 0x5c2c8401987de 0x3cc00c4017801a)))) (q (q (q (w 0x5c2c2859f012a 0x1dea00bc01d002a 0x4bc13985990472 0xf640208139049e) (w 0xdbc05d864d00aa 0x159c174812907de 0x3400a80570562 0x162400e80170b3e)) (q (w 0x660de800c802f 0xd3200ec0370b05 0x11640a282ab03c2 0x3fc0fa830700e2) (w 0x16bc30582990036 0x341f183d3061e 0xe74092801d012a 0x642c4855f092e))) (q (q (w 0x5c1e98015001a 0x66030800c802f 0x19a00bc009002e 0x94c1dc82db0626) (w 0x1af400d827704e6 0x1a742998537007a 0x7dc38f83250a2a 0x155c2f684f5029a)) (q (w 0x6640b382130baa 0x6e006853b07ba 0xe6437c84b10e55 0x140c28f80a5030e) (w 0x3428a85110e32 0x57c10a872a803b 0x674039801c8057 0x14ec017800703ee))))) (q (q (q (q (w 0x10c06a80bf0036 0xac07980c5008e 0xc2003c00d07ba 0x2c400083d503fe) (w 0x341ee86bd0182 0x49c05740018a06 0xc002819d014a 0x121c281850b0002)) (q (w 0x5c1ee85190a2a 0x128c3234001801a 0x12ec25b845708b2 0x1c1ee841d042a) (w 0x5c01d8015087a 0x10f400d8001001a 0x600b819b002a 0x15bc2b3808b0b05))) (q (q (w 0x51c2c4853b0b22 0x1c00d803b0002 0x25400a843d002e 0xf7402740018032) (w 0x600b8001001a 0x40eb40038022 0x1e000861a800b 0x4840228413030d)) (q (w 0x142c27185210132 0x19b41aa868107a2 0x79c10b853103ca 0x40a58345027e) (w 0xb242908186801b 0xa2403181a7010a 0x341c0838506b6 0x3bc22d814b014e)))) (q (q (q (w 0x194c151823309ea 0x3607982130bb6 0x2e2c1800b0b4e 0x1692008c1a703d9) (w 0x812005c0070016 0x403e40158002 0x66000813e802f 0x1ea00dc00100f1)) (q (w 0x4124401d8002 0xb6000809c8057 0x81a017c001013d 0x419c40318002) (w 0xd6000810e8067 0xcf201bc0010219 0x4010403b8002 0x8600585908003))) (q (q (w 0xb74217805f0581 0x9c1428273028a 0x5dc11c84050062 0xd0c00e83ab004a) (w 0x54237847108e6 0x12e200ec3f5006a 0x14aa01ec4a30652 0x10e20d83b9048a)) (q (w 0x12ec22b84590209 0xf601e8043096e 0x128c23181c504f9 0x8ec10182ff05b6) (w 0x4020827304ea 0x1fc29c80310316 0xee41db81ed0022 0xd400580150836))))))) (q (q (q (q (q (w 0xeea000c11d0232 0x115c251866300d2 0x13dc25b84bb0142 0x2c08e803d0002) (w 0x74069821309ea 0xed40de830b06de 0x17ac10d40018042 0xec11c82770606)) (q (w 0x9c127831f08fa 0x117c01c83bf0cc6 0x103c2ee82810142 0x3dc00e8001039a) (w 0x2c06981bd06de 0x60108213076a 0x4008c1b30add 0x840ec85a500c2))) (q (q (w 0x101400182848003 0x125c09284fb028a 0x167c1ce802b0726 0x601a80150002) (w 0xaea001c02f001d 0xd22000c5a10002 0x42c1401d809a 0x10fc3b783028003)) (q (w 0x139c167823b0aa2 0x128c129811b09d6 0x16dc317830d08b2 0x104c2988213055e) (w 0x1c32010c001073e 0x15142a684e1034e 0xeec15481f106c2 0x29c22b84590946)))) (q (q (q (w 0x16ec25b84f50a36 0x1bb401040278826 0x862cf8001087a 0x8601080070b49) (w 0x6c04381970be5 0xcc14d840d0282 0x125c1f580250756 0x5401a8021073a)) (q (w 0x62578001087a 0xaea00ac1350b49 0x52000c0610002 0x142c180010016) (w 0x38c06780228003 0x3d405c80590096 0x61c02280c48017 0x29c32b851d0bc6))) (q (q (w 0x7e4009851509ce 0x176c119845b0296 0x342c140138426 0x14c41dc8256801b) (w 0x4bc06281b503ca 0x1a1422d801f0032 0x13d42ed823305f6 0x6611f81b30426)) (q (w 0x36002800d0b21 0x160a001c02d0005 0x42cc401b800a 0x4e0768012803f) (w 0x159c00e800b001d 0x15bc00c801701e2 0x341b7801f0026 0x2e2d085890036))))) (q (q (w 0x2c009c37d0029 0xfbc107400b801a 0x73432a83b90b3e 0x160c05582130b76) (w 0x2e2d080050016 0xdc01482930495 0xc1401f8003001e 0x9c1b780170b3e)) (q (w 0x135c2b3801101f6 0x10f4006837d095e 0x4005816b0426 0x160c005801f07be) (w 0x4009800c8003 0x242c48007000a 0x385a500c2 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2715732 : (runProg 5 (evenMask 217) (s2715732,get4 s2715732 0) p2715732).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1.H1 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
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
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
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
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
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
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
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
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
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
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h20 h28 h32 h36 h42 h44 h58 h59 h62 h64 h79 h92 h100 h106 h126 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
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
  have u17 := (R (R Z4013 u62 62) u126 126)
  have u81 := (R (R Z4014 u62 62) u126 126)
  have u84 := (R (R (R Z4032 u20 20) u62 62) u126 126)
  have u33 := (R (R Z4099 u62 62) u126 126)
  have u97 := (R (R Z4100 u62 62) u126 126)
  have u53 := (R (R Z4158 u62 62) u126 126)
  have u117 := (R (R Z4159 u62 62) u126 126)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2715732 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u32 Z1514 32),(R (R Z2777 u53 53) u62 62),(R u1 Z3 1)⟩,⟨(R u12 Z460 12),(R u101 Z1891 101),(R u121 Z2944 121),(R u12 Z460 12)⟩,⟨Z901,(R u42 Z2135 42),Z3489,Z901⟩,⟨(R u32 Z1191 32),(R (R (R Z2458 u44 44) u64 64) u176 176),Z4061,(R u32 Z1191 32)⟩⟩,⟨⟨(R u65 Z65 65),(R u79 Z1596 79),(R Z2829 u53 53),(R u65 Z65 65)⟩,⟨Z512,Z1957,Z3099,Z512⟩,⟨(R (R Z959 u17 17) u20 20),Z2255,Z3550,(R (R Z959 u17 17) u20 20)⟩,⟨(R u57 Z1251 57),Z2551,(R (R Z4163 u62 62) u126 126),(R u57 Z1251 57)⟩⟩,⟨⟨Z141,(R u42 (R u36 Z1727 36) 42),(R (R Z2881 u64 64) u184 184),Z141⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),Z2009,Z3252,(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140)⟩,⟨(R u85 Z1060 85),(R u42 Z2330 42),Z3747,(R u85 Z1060 85)⟩,⟨Z1339,(R (R Z2619 u59 59) u179 179),Z1339,Z1339⟩⟩,⟨⟨(R Z349 u69 69),Z1811,(R u57 Z2928 57),(R Z349 u69 69)⟩,⟨(R u79 Z761 79),Z2047,Z3319,(R u79 Z761 79)⟩,⟨(R u21 Z1131 21),(R Z2404 u15 15),Z3868,(R u21 Z1131 21)⟩,⟨Z1447,(R u36 Z2659 36),Z1447,Z1447⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),Z1543,Z2795,(R u65 Z19 65)⟩,⟨(R u42 Z469 42),(R u37 Z1906 37),(R u121 Z2981 121),(R u42 Z469 42)⟩,⟨(R u84 Z920 84),(R (R (R (R u42 Z2143 42) u44 44) u58 58) u170 170),Z3500,(R u84 Z920 84)⟩,⟨(R u84 Z1214 84),Z2478,(R (R Z4131 u62 62) u126 126),(R u84 Z1214 84)⟩⟩,⟨⟨Z87,(R u32 Z1608 32),Z2839,Z87⟩,⟨(R u12 Z521 12),(R u37 Z1969 37),(R u121 Z3143 121),(R u12 Z521 12)⟩,⟨(R u84 Z971 84),(R u37 Z2278 37),Z3651,(R u84 Z971 84)⟩,⟨(R u121 Z1274 121),Z2588,(R u121 Z1274 121),(R u121 Z1274 121)⟩⟩,⟨⟨(R u36 (R u12 Z159 12) 36),Z1757,Z2887,(R u36 (R u12 Z159 12) 36)⟩,⟨(R (R Z644 u5 5) u15 15),Z2019,Z3261,(R (R Z644 u5 5) u15 15)⟩,⟨(R u21 Z1077 21),(R u42 Z2347 42),Z3755,(R u21 Z1077 21)⟩,⟨(R (R (R Z1364 u28 28) u59 59) u155 155),Z2641,(R (R (R Z1364 u28 28) u59 59) u155 155),(R (R (R Z1364 u28 28) u59 59) u155 155)⟩⟩,⟨⟨Z403,(R u36 Z1822 36),(R u121 Z2932 121),Z403⟩,⟨(R u79 Z775 79),Z2057,Z3325,(R u79 Z775 79)⟩,⟨(R u21 Z1142 21),Z2411,Z3952,(R u21 Z1142 21)⟩,⟨(R u21 Z1461 21),Z2675,(R u21 Z1461 21),(R u21 Z1461 21)⟩⟩⟩,⟨⟨⟨Z35,(R u32 Z1558 32),Z2806,Z35⟩,⟨(R u12 Z473 12),(R u37 Z1913 37),(R u121 Z3036 121),(R u12 Z473 12)⟩,⟨(R u84 Z925 84),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3517,(R u84 Z925 84)⟩,⟨(R u84 Z1221 84),Z2484,(R (R Z4139 u62 62) u126 126),(R u84 Z1221 84)⟩⟩,⟨⟨(R u1 Z102 1),(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),Z2849,(R u1 Z102 1)⟩,⟨(R Z538 u15 15),(R u101 Z1985 101),Z3226,(R Z538 u15 15)⟩,⟨(R Z988 u81 81),(R u37 Z2287 37),Z3666,(R Z988 u81 81)⟩,⟨Z1288,Z2592,Z1288,Z1288⟩⟩,⟨⟨Z284,(R u36 Z1770 36),Z2907,Z284⟩,⟨(R u79 Z660 79),Z2025,Z3296,(R u79 Z660 79)⟩,⟨(R u21 Z1083 21),Z2382,Z3810,(R u21 Z1083 21)⟩,⟨(R u92 Z1375 92),Z2645,(R u92 Z1375 92),(R u92 Z1375 92)⟩⟩,⟨⟨(R u1 Z408 1),(R (R (R u36 Z1839 36) u44 44) u164 164),(R u121 Z2936 121),(R u1 Z408 1)⟩,⟨(R u32 (R u12 Z794 12) 32),(R u57 (R u42 Z2070 42) 57),Z3375,(R u32 (R u12 Z794 12) 32)⟩,⟨(R u85 Z1156 85),(R u79 Z2418 79),Z4041,(R u85 Z1156 85)⟩,⟨(R u85 Z1493 85),(R u84 Z2682 84),(R u85 Z1493 85),(R u85 Z1493 85)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1571,Z2815,(R u1 Z43 1)⟩,⟨(R u42 Z478 42),(R u101 Z1936 101),(R u121 Z3040 121),(R u42 Z478 42)⟩,⟨Z936,Z2218,Z3524,Z936⟩,⟨(R u57 Z1239 57),(R u57 Z2490 57),(R (R Z4146 u62 62) u126 126),(R u57 Z1239 57)⟩⟩,⟨⟨(R u65 Z127 65),Z1712,(R Z2855 u117 117),(R u65 Z127 65)⟩,⟨(R u79 Z556 79),(R u101 Z1996 101),(R (R (R Z3234 u59 59) u64 64) u191 191),(R u79 Z556 79)⟩,⟨(R u92 (R u84 Z1029 84) 92),(R u101 Z2313 101),Z3696,(R u92 (R u84 Z1029 84) 92)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z2613,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R u79 Z331 79),(R u36 Z1775 36),(R u57 Z2924 57),(R u79 Z331 79)⟩,⟨Z687,(R u36 Z2030 36),(R (R Z3314 u96 96) u126 126),Z687⟩,⟨(R u85 Z1111 85),Z2388,Z3823,(R u85 Z1111 85)⟩,⟨(R u92 Z1424 92),Z2652,(R u92 Z1424 92),(R u92 Z1424 92)⟩⟩,⟨⟨(R u65 Z441 65),(R u37 Z1873 37),(R u121 Z2940 121),(R u65 Z441 65)⟩,⟨(R u79 Z812 79),(R u121 Z2106 121),Z3443,(R u79 Z812 79)⟩,⟨(R u85 Z1171 85),(R u79 Z2427 79),Z4055,(R u85 Z1171 85)⟩,⟨(R u32 Z1503 32),(R u84 Z2691 84),(R u32 Z1503 32),(R u32 Z1503 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),Z1517,(R (R Z2778 u53 53) u62 62),(R u1 Z5 1)⟩,⟨(R u12 Z462 12),(R u101 Z1895 101),(R u121 Z2945 121),(R u12 Z462 12)⟩,⟨Z903,(R (R (R (R u42 Z2138 42) u44 44) u58 58) u170 170),Z3491,Z903⟩,⟨(R u32 Z1197 32),(R (R (R Z2460 u44 44) u64 64) u176 176),(R (R Z4063 u62 62) u126 126),(R u32 Z1197 32)⟩⟩,⟨⟨(R u65 Z68 65),Z1597,(R Z2832 u53 53),(R u65 Z68 65)⟩,⟨(R u12 Z515 12),(R u37 Z1959 37),(R u57 Z3117 57),(R u12 Z515 12)⟩,⟨(R (R Z960 u17 17) u20 20),(R (R (R Z2271 u76 76) u100 100) u106 106),Z3602,(R (R Z960 u17 17) u20 20)⟩,⟨(R u121 Z1265 121),(R (R Z2562 u58 58) u178 178),Z4164,(R u121 Z1265 121)⟩⟩,⟨⟨(R u36 (R u12 Z150 12) 36),(R u42 Z1729 42),(R (R Z2883 u64 64) u184 184),(R u36 (R u12 Z150 12) 36)⟩,⟨(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),Z2011,Z3258,(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140)⟩,⟨(R u85 Z1062 85),(R u42 Z2336 42),Z3749,(R u85 Z1062 85)⟩,⟨Z1341,Z2630,Z1341,Z1341⟩⟩,⟨⟨Z372,(R (R Z1813 u97 97) u100 100),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z372⟩,⟨(R u79 Z772 79),Z2051,Z3321,(R u79 Z772 79)⟩,⟨(R u21 Z1133 21),(R Z2406 u15 15),Z3872,(R u21 Z1133 21)⟩,⟨(R u21 Z1449 21),(R u36 Z2661 36),(R u21 Z1449 21),(R u21 Z1449 21)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1553,Z2798,(R u65 Z21 65)⟩,⟨(R u12 Z470 12),(R u37 Z1907 37),(R u121 Z3026 121),(R u12 Z470 12)⟩,⟨(R u84 Z922 84),Z2170,Z3501,(R u84 Z922 84)⟩,⟨(R u84 Z1215 84),Z2480,Z4133,(R u84 Z1215 84)⟩⟩,⟨⟨(R u1 Z90 1),(R u32 Z1609 32),Z2840,(R u1 Z90 1)⟩,⟨(R u12 Z522 12),(R u37 Z1970 37),(R u121 Z3144 121),(R u12 Z522 12)⟩,⟨(R u84 Z972 84),(R u37 Z2281 37),Z3661,(R u84 Z972 84)⟩,⟨(R u121 Z1277 121),Z2589,(R u121 Z1277 121),(R u121 Z1277 121)⟩⟩,⟨⟨(R u84 Z173 84),(R (R (R Z1759 u97 97) u100 100) u106 106),Z2888,(R u84 Z173 84)⟩,⟨(R u79 Z645 79),Z2020,Z3262,(R u79 Z645 79)⟩,⟨(R u21 Z1078 21),(R Z2353 u62 62),Z3756,(R u21 Z1078 21)⟩,⟨(R (R (R Z1365 u28 28) u59 59) u155 155),Z2642,(R (R (R Z1365 u28 28) u59 59) u155 155),(R (R (R Z1365 u28 28) u59 59) u155 155)⟩⟩,⟨⟨Z404,(R u36 Z1828 36),(R u121 Z2933 121),Z404⟩,⟨Z777,(R Z2058 u100 100),Z3326,Z777⟩,⟨(R u21 Z1143 21),(R u79 Z2412 79),Z3953,(R u21 Z1143 21)⟩,⟨(R u85 Z1482 85),(R u84 Z2677 84),(R u85 Z1482 85),(R u85 Z1482 85)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u32 Z1560 32),Z2811,(R u1 Z37 1)⟩,⟨(R u42 (R u12 Z474 12) 42),(R u101 Z1932 101),(R u121 Z3037 121),(R u42 (R u12 Z474 12) 42)⟩,⟨Z926,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3519,Z926⟩,⟨Z1224,Z2485,Z4140,Z1224⟩⟩,⟨⟨(R u1 Z103 1),(R (R (R u32 (R Z1629 u28 28) 32) u64 64) u160 160),Z2850,(R u1 Z103 1)⟩,⟨(R u79 Z550 79),(R u101 Z1987 101),Z3231,(R u79 Z550 79)⟩,⟨(R u92 (R u84 Z1017 84) 92),(R u37 Z2290 37),Z3668,(R u92 (R u84 Z1017 84) 92)⟩,⟨Z1305,Z2593,Z1305,Z1305⟩⟩,⟨⟨Z285,(R u36 Z1771 36),Z2910,Z285⟩,⟨Z671,Z2026,Z3298,Z671⟩,⟨(R u21 Z1085 21),Z2383,Z3813,(R u21 Z1085 21)⟩,⟨(R u92 Z1376 92),Z2647,(R u92 Z1376 92),(R u92 Z1376 92)⟩⟩,⟨⟨(R u1 Z421 1),(R (R (R u36 Z1842 36) u44 44) u164 164),(R u121 Z2937 121),(R u1 Z421 1)⟩,⟨(R u32 (R u12 Z796 12) 32),(R u57 (R u42 Z2074 42) 57),Z3424,(R u32 (R u12 Z796 12) 32)⟩,⟨(R u85 Z1166 85),Z2420,Z4043,(R u85 Z1166 85)⟩,⟨Z1496,Z2684,Z1496,Z1496⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u79 Z1591 79),Z2823,(R u1 Z44 1)⟩,⟨(R u42 Z479 42),(R u101 Z1937 101),(R u121 Z3041 121),(R u42 Z479 42)⟩,⟨Z954,Z2219,Z3525,Z954⟩,⟨(R u57 Z1242 57),(R (R (R Z2511 u17 17) u33 33) u53 53),Z4147,(R u57 Z1242 57)⟩⟩,⟨⟨(R u65 Z129 65),(R u42 (R u36 Z1723 36) 42),(R Z2856 u117 117),(R u65 Z129 65)⟩,⟨(R u79 Z557 79),(R u101 Z1997 101),(R (R (R Z3236 u59 59) u64 64) u191 191),(R u79 Z557 79)⟩,⟨(R u84 Z1038 84),(R u101 Z2320 101),Z3742,(R u84 Z1038 84)⟩,⟨(R (R (R Z1314 u28 28) u58 58) u154 154),(R (R Z2615 u59 59) u179 179),(R (R (R Z1314 u28 28) u58 58) u154 154),(R (R (R Z1314 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R u79 Z334 79),Z1785,(R u57 Z2925 57),(R u79 Z334 79)⟩,⟨(R Z692 u142 142),Z2035,(R (R Z3316 u96 96) u126 126),(R Z692 u142 142)⟩,⟨Z1128,Z2390,Z3825,Z1128⟩,⟨(R u92 (R u84 Z1429 84) 92),(R u36 Z2653 36),(R u92 (R u84 Z1429 84) 92),(R u92 (R u84 Z1429 84) 92)⟩⟩,⟨⟨(R u65 Z450 65),(R u37 Z1875 37),(R u121 Z2941 121),(R u65 Z450 65)⟩,⟨Z818,(R u121 Z2109 121),Z3445,Z818⟩,⟨Z1180,(R u79 Z2428 79),Z4056,Z1180⟩,⟨Z1506,Z2753,Z1506,Z1506⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z1525 u62 62),Z2791,(R u1 Z9 1)⟩,⟨(R u42 (R u12 Z463 12) 42),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u121 Z2974 121),(R u42 (R u12 Z463 12) 42)⟩,⟨(R (R Z904 u17 17) u20 20),(R (R (R (R u42 Z2140 42) u44 44) u58 58) u170 170),Z3495,(R (R Z904 u17 17) u20 20)⟩,⟨(R u32 Z1202 32),(R (R (R Z2461 u44 44) u64 64) u176 176),Z4124,(R u32 Z1202 32)⟩⟩,⟨⟨(R u65 Z70 65),(R u79 Z1598 79),Z2837,(R u65 Z70 65)⟩,⟨(R u12 Z516 12),(R u37 Z1960 37),(R u57 Z3118 57),(R u12 Z516 12)⟩,⟨(R u84 Z969 84),(R (R (R Z2273 u76 76) u100 100) u106 106),Z3613,(R u84 Z969 84)⟩,⟨(R u121 Z1268 121),(R (R Z2563 u58 58) u178 178),(R (R Z4165 u62 62) u126 126),(R u121 Z1268 121)⟩⟩,⟨⟨(R u12 Z152 12),(R u42 Z1730 42),(R (R Z2884 u64 64) u184 184),(R u12 Z152 12)⟩,⟨(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140),(R u36 Z2016 36),Z3259,(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u42 Z2340 42),Z3752,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨Z1355,Z2636,Z1355,Z1355⟩⟩,⟨⟨Z400,(R (R Z1814 u97 97) u100 100),(R u121 Z2930 121),Z400⟩,⟨(R u79 Z773 79),Z2052,Z3322,(R u79 Z773 79)⟩,⟨(R u21 Z1140 21),(R Z2408 u15 15),Z3910,(R u21 Z1140 21)⟩,⟨(R u21 Z1452 21),(R u36 Z2664 36),(R u21 Z1452 21),(R u21 Z1452 21)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u32 Z1554 32),(R (R Z2803 u117 117) u126 126),(R u65 Z25 65)⟩,⟨(R u12 Z471 12),(R u37 Z1908 37),(R u121 Z3027 121),(R u12 Z471 12)⟩,⟨(R u84 Z923 84),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3505,(R u84 Z923 84)⟩,⟨Z1218,Z2482,Z4134,Z1218⟩⟩,⟨⟨(R u1 Z91 1),(R u32 Z1614 32),Z2841,(R u1 Z91 1)⟩,⟨Z528,(R u37 Z1972 37),(R u121 Z3150 121),Z528⟩,⟨Z980,(R u37 Z2284 37),Z3663,Z980⟩,⟨(R u121 Z1280 121),Z2590,(R u121 Z1280 121),(R u121 Z1280 121)⟩⟩,⟨⟨(R u84 Z179 84),(R (R (R Z1760 u97 97) u100 100) u106 106),Z2889,(R u84 Z179 84)⟩,⟨(R u79 Z647 79),(R u36 Z2022 36),Z3263,(R u79 Z647 79)⟩,⟨(R u21 Z1081 21),Z2359,Z3757,(R u21 Z1081 21)⟩,⟨(R (R (R Z1366 u28 28) u59 59) u155 155),Z2643,(R (R (R Z1366 u28 28) u59 59) u155 155),(R (R (R Z1366 u28 28) u59 59) u155 155)⟩⟩,⟨⟨Z405,(R u36 Z1831 36),(R u121 Z2934 121),Z405⟩,⟨(R u32 (R u12 Z789 12) 32),Z2064,Z3327,(R u32 (R u12 Z789 12) 32)⟩,⟨(R u21 Z1144 21),Z2414,Z3954,(R u21 Z1144 21)⟩,⟨(R u85 Z1488 85),Z2678,(R u85 Z1488 85),(R u85 Z1488 85)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u32 Z1562 32),Z2812,(R u1 Z38 1)⟩,⟨(R u42 (R u12 Z475 12) 42),(R u101 Z1934 101),(R u121 Z3038 121),(R u42 (R u12 Z475 12) 42)⟩,⟨Z927,Z2201,Z3521,Z927⟩,⟨(R u84 Z1227 84),Z2486,Z4141,(R u84 Z1227 84)⟩⟩,⟨⟨(R u1 Z104 1),(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160),Z2851,(R u1 Z104 1)⟩,⟨(R u79 Z551 79),(R u101 Z1988 101),(R (R (R Z3232 u59 59) u64 64) u191 191),(R u79 Z551 79)⟩,⟨(R u92 (R u84 Z1020 84) 92),(R u37 Z2291 37),Z3670,(R u92 (R u84 Z1020 84) 92)⟩,⟨(R (R (R Z1310 u28 28) u58 58) u154 154),Z2594,(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R (R Z1310 u28 28) u58 58) u154 154)⟩⟩,⟨⟨Z287,(R u36 Z1773 36),Z2911,Z287⟩,⟨Z674,(R u36 Z2028 36),Z3307,Z674⟩,⟨(R u85 Z1106 85),Z2385,Z3817,(R u85 Z1106 85)⟩,⟨Z1393,Z2649,Z1393,Z1393⟩⟩,⟨⟨(R Z429 u137 137),(R (R (R u36 Z1843 36) u44 44) u164 164),(R u121 Z2938 121),(R Z429 u137 137)⟩,⟨(R u79 Z805 79),(R u57 Z2080 57),Z3427,(R u79 Z805 79)⟩,⟨(R u85 Z1168 85),(R u79 Z2421 79),Z4046,(R u85 Z1168 85)⟩,⟨Z1500,(R u84 Z2686 84),Z1500,Z1500⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1592,Z2824,(R u1 Z45 1)⟩,⟨Z491,(R u101 Z1938 101),Z3052,Z491⟩,⟨Z956,Z2221,Z3545,Z956⟩,⟨(R u57 Z1245 57),(R u121 Z2516 121),Z4150,(R u57 Z1245 57)⟩⟩,⟨⟨(R u65 Z130 65),(R u36 Z1724 36),Z2859,(R u65 Z130 65)⟩,⟨(R u12 Z566 12),(R u101 Z1998 101),Z3239,(R u12 Z566 12)⟩,⟨(R u21 Z1044 21),Z2325,Z3745,(R u21 Z1044 21)⟩,⟨(R u92 Z1325 92),(R (R Z2616 u59 59) u179 179),(R u92 Z1325 92),(R u92 Z1325 92)⟩⟩,⟨⟨(R u79 Z335 79),(R Z1791 u33 33),(R u57 Z2926 57),(R u79 Z335 79)⟩,⟨Z718,Z2045,Z3317,Z718⟩,⟨Z1129,Z2394,Z3854,Z1129⟩,⟨(R u92 (R u84 Z1435 84) 92),(R u36 Z2655 36),(R u92 (R u84 Z1435 84) 92),(R u92 (R u84 Z1435 84) 92)⟩⟩,⟨⟨Z455,(R u37 Z1879 37),(R u121 Z2942 121),Z455⟩,⟨Z883,(R (R Z2112 u97 97) u106 106),Z3449,Z883⟩,⟨Z1182,Z2435,Z4057,Z1182⟩,⟨(R u32 Z1511 32),Z2765,(R u32 Z1511 32),(R u32 Z1511 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z1532,Z2792,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨(R u42 Z466 42),Z1905,(R u121 Z2976 121),(R u42 Z466 42)⟩,⟨(R (R Z906 u17 17) u20 20),(R (R (R (R u42 Z2141 42) u44 44) u58 58) u170 170),Z3498,(R (R Z906 u17 17) u20 20)⟩,⟨(R Z1205 u20 20),Z2466,Z4129,(R Z1205 u20 20)⟩⟩,⟨⟨(R u65 Z71 65),(R u79 Z1599 79),Z2838,(R u65 Z71 65)⟩,⟨(R u12 Z520 12),(R u37 Z1961 37),(R (R Z3129 u53 53) u62 62),(R u12 Z520 12)⟩,⟨(R u84 Z970 84),(R (R (R Z2275 u76 76) u100 100) u106 106),Z3649,(R u84 Z970 84)⟩,⟨(R u121 Z1271 121),(R (R Z2565 u58 58) u178 178),(R (R Z4167 u62 62) u126 126),(R u121 Z1271 121)⟩⟩,⟨⟨(R u36 (R u12 Z156 12) 36),(R u42 Z1732 42),(R (R Z2885 u64 64) u184 184),(R u36 (R u12 Z156 12) 36)⟩,⟨(R (R Z642 u5 5) u15 15),(R u36 Z2017 36),Z3260,(R (R Z642 u5 5) u15 15)⟩,⟨Z1076,(R u42 Z2342 42),Z3754,Z1076⟩,⟨(R (R (R Z1363 u28 28) u59 59) u155 155),Z2639,(R (R (R Z1363 u28 28) u59 59) u155 155),(R (R (R Z1363 u28 28) u59 59) u155 155)⟩⟩,⟨⟨Z401,(R u36 Z1819 36),(R u121 Z2931 121),Z401⟩,⟨(R u79 Z774 79),Z2053,Z3323,(R u79 Z774 79)⟩,⟨(R u21 Z1141 21),Z2409,(R (R Z3916 u62 62) u126 126),(R u21 Z1141 21)⟩,⟨(R u21 Z1456 21),Z2674,(R u21 Z1456 21),(R u21 Z1456 21)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u32 Z1557 32),(R (R Z2804 u117 117) u126 126),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨(R u42 (R u12 Z472 12) 42),(R u37 Z1910 37),(R u121 Z3028 121),(R u42 (R u12 Z472 12) 42)⟩,⟨(R u84 Z924 84),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3506,(R u84 Z924 84)⟩,⟨(R u84 Z1220 84),Z2483,Z4137,(R u84 Z1220 84)⟩⟩,⟨⟨(R u1 Z92 1),(R u32 Z1620 32),Z2842,(R u1 Z92 1)⟩,⟨Z532,(R u37 Z1973 37),Z3211,Z532⟩,⟨Z982,(R u37 Z2285 37),Z3665,Z982⟩,⟨(R Z1282 u81 81),Z2591,(R Z1282 u81 81),(R Z1282 u81 81)⟩⟩,⟨⟨(R Z270 u5 5),Z1765,Z2906,(R Z270 u5 5)⟩,⟨(R u79 Z648 79),(R u36 Z2023 36),Z3295,(R u79 Z648 79)⟩,⟨(R u21 Z1082 21),Z2370,Z3765,(R u21 Z1082 21)⟩,⟨(R u92 Z1372 92),Z2644,(R u92 Z1372 92),(R u92 Z1372 92)⟩⟩,⟨⟨Z406,(R u36 Z1834 36),(R u121 Z2935 121),Z406⟩,⟨(R u12 Z790 12),(R u57 (R u42 Z2067 42) 57),Z3328,(R u12 Z790 12)⟩,⟨(R Z1154 u151 151),(R u79 Z2415 79),(R (R Z3959 u62 62) u126 126),(R Z1154 u151 151)⟩,⟨(R u85 Z1490 85),(R u84 Z2680 84),(R u85 Z1490 85),(R u85 Z1490 85)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1566,Z2813,(R u1 Z39 1)⟩,⟨(R u42 Z477 42),(R u101 Z1935 101),(R u121 Z3039 121),(R u42 Z477 42)⟩,⟨Z929,Z2217,Z3522,Z929⟩,⟨Z1235,Z2488,Z4144,Z1235⟩⟩,⟨⟨(R u65 Z118 65),(R (R (R u32 (R Z1632 u28 28) 32) u64 64) u160 160),Z2852,(R u65 Z118 65)⟩,⟨Z554,(R u101 Z1995 101),(R (R (R Z3233 u59 59) u64 64) u191 191),Z554⟩,⟨(R u92 (R u84 Z1023 84) 92),(R u101 Z2307 101),Z3694,(R u92 (R u84 Z1023 84) 92)⟩,⟨(R (R (R Z1311 u28 28) u58 58) u154 154),Z2607,(R (R (R Z1311 u28 28) u58 58) u154 154),(R (R (R Z1311 u28 28) u58 58) u154 154)⟩⟩,⟨⟨Z288,(R u36 Z1774 36),(R u57 Z2923 57),Z288⟩,⟨Z681,(R u36 Z2029 36),(R (R Z3312 u96 96) u126 126),Z681⟩,⟨(R u85 Z1109 85),Z2387,Z3822,(R u85 Z1109 85)⟩,⟨(R u92 (R u84 Z1422 84) 92),(R u36 Z2650 36),(R u92 (R u84 Z1422 84) 92),(R u92 (R u84 Z1422 84) 92)⟩⟩,⟨⟨(R u65 Z434 65),(R (R (R u36 Z1844 36) u44 44) u164 164),(R u121 Z2939 121),(R u65 Z434 65)⟩,⟨(R u79 Z807 79),(R u121 Z2102 121),Z3428,(R u79 Z807 79)⟩,⟨(R u85 Z1170 85),(R u79 Z2424 79),(R (R Z4048 u62 62) u126 126),(R u85 Z1170 85)⟩,⟨(R u32 Z1501 32),(R u84 Z2688 84),(R u32 Z1501 32),(R u32 Z1501 32)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u79 Z1595 79),Z2826,(R u65 Z62 65)⟩,⟨Z502,(R u101 Z1940 101),(R u92 Z3097 92),Z502⟩,⟨(R (R Z957 u17 17) u20 20),Z2222,Z3546,(R (R Z957 u17 17) u20 20)⟩,⟨(R u57 Z1248 57),Z2541,(R (R Z4152 u62 62) u126 126),(R u57 Z1248 57)⟩⟩,⟨⟨Z139,(R u42 (R u36 Z1726 36) 42),(R (R Z2880 u64 64) u184 184),Z139⟩,⟨(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140),(R u101 Z2000 101),Z3242,(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2329,Z3746,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨(R u92 Z1328 92),(R (R Z2618 u59 59) u179 179),(R u92 Z1328 92),(R u92 Z1328 92)⟩⟩,⟨⟨(R u79 Z346 79),Z1808,(R u57 Z2927 57),(R u79 Z346 79)⟩,⟨Z723,Z2046,Z3318,Z723⟩,⟨(R u21 Z1130 21),Z2399,Z3866,(R u21 Z1130 21)⟩,⟨(R (R u92 (R Z1443 u76 76) 92) u96 96),Z2658,(R (R u92 (R Z1443 u76 76) 92) u96 96),(R (R u92 (R Z1443 u76 76) 92) u96 96)⟩⟩,⟨⟨Z459,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u121 Z2943 121),Z459⟩,⟨Z900,(R u42 Z2126 42),Z3488,Z900⟩,⟨(R u32 Z1190 32),Z2439,Z4058,(R u32 Z1190 32)⟩,⟨(R u32 Z1512 32),Z2766,(R u32 Z1512 32),(R u32 Z1512 32)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2715732 ok2715732)
