import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H4_R1_H3_R1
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
private def s2687961 : Store4 := (node (node (node (node (node (lf 141841429446660) (lf 12685107379) (lf 1843297) (lf 3342691)) (node (lf 5704687637) (lf 9445602264933595480224) (lf 1941739) (lf 1597598)) (node (lf 10847144907794660253730) (lf 14832738501) (lf 16980599003) (lf 138551351017536)) (node (lf 16040468655) (lf 990910679573102740) (lf 3211559) (lf 16040468655))) (node (node (lf 4630814725) (lf 4362575925) (lf 9445746397716005126304) (lf 3408241)) (node (lf 6241624085) (lf 6778691653) (lf 1135037413930401964) (lf 1597603)) (node (lf 101716168335525) (lf 16040730831) (lf 141304224653501) (lf 14363033684)) (node (lf 4362477585) (lf 14967087323) (lf 3375413) (lf 4362477585))) (node (node (lf 73733) (lf 864795044787683500) (lf 130307766132901) (lf 3375485)) (node (lf 319523) (lf 127008023044231) (lf 1657385143260282928) (lf 98967321215016)) (node (lf 1417379) (lf 663569) (lf 141304157438144) (lf 15772418144)) (node (lf 12148170899) (lf 8389369947) (lf 3506497) (lf 12148170899))) (node (node (lf 10035389090457605750792) (lf 1441187619047702576) (lf 127008828350631) (lf 92368640737296)) (node (lf 88255274414894044026257412) (lf 1925325) (lf 137454121795762) (lf 14362771508)) (node (lf 11879686309) (lf 51132995510293) (lf 3211535) (lf 11879686309)) (node (lf 828761849185206420) (lf 139103322218701) (lf 3342667) (lf 828761849185206420)))) (node (node (node (lf 1597573) (lf 12819325083) (lf 193520556818512) (lf 3457381)) (node (lf 117110136283269) (lf 565315) (lf 1941613) (lf 15302115428)) (node (lf 127005338427527) (lf 14832738445) (lf 68726792364093) (lf 1753283)) (node (lf 16040583343) (lf 122060287959250) (lf 3408169) (lf 16040583343))) (node (node (lf 13221601413) (lf 8389140541) (lf 6913040483) (lf 3506545)) (node (lf 122608365609119) (lf 55531042021381) (lf 7449927727) (lf 1753251)) (node (lf 128105521225897) (lf 13893165199) (lf 1139548160517701820) (lf 14227955796)) (node (lf 106114751783057) (lf 14967070931) (lf 3506485) (lf 106114751783057))) (node (node (lf 335881) (lf 4362592303) (lf 1062977070778040484) (lf 3473789)) (node (lf 1368227) (lf 4765294601) (lf 1007699) (lf 116559507521576)) (node (lf 1532079) (lf 123159329751244) (lf 3227907) (lf 15772450916)) (node (lf 1387141674136125476) (lf 68725987057741) (lf 3227975) (lf 1387141674136125476))) (node (node (lf 7674638256168252833928) (lf 141300197744829) (lf 1071984270166769830) (lf 13087408144)) (node (lf 125906229469349) (lf 1794243) (lf 15638143161) (lf 12080472116)) (node (lf 15906218149) (lf 12544200348022960848916) (lf 3408153) (lf 15906218149)) (node (lf 516147) (lf 1826911) (lf 3473749) (lf 516147)))) (node (node (node (lf 1335443) (lf 1548349) (lf 123710025179297) (lf 3408231)) (node (lf 172041) (lf 1614019) (lf 8389501005) (lf 11274616867)) (node (lf 26940786663461) (lf 6376005711) (lf 14020088513050138345532) (lf 15302418532)) (node (lf 35737416622121) (lf 123709622509781) (lf 3522857) (lf 35737416622121))) (node (node (lf 7231862348606289805445) (lf 8389107757) (lf 1876069) (lf 3424627)) (node (lf 999903581619609742) (lf 954875284410613892) (lf 7449927727) (lf 15302156388)) (node (lf 8560118005452542083208) (lf 1712209) (lf 210014909087838) (lf 15302574180)) (node (lf 106114751733905) (lf 16846119067) (lf 3424567) (lf 106114751733905))) (node (node (lf 9887797121270329483268) (lf 516143) (lf 1892455) (lf 3383707)) (node (lf 29140078370853) (lf 1477224662940811272) (lf 679987) (lf 126455112319016)) (node (lf 1053944579064430754) (lf 14430150867) (lf 3350935) (lf 138553901154406)) (node (lf 101716973740197) (lf 6241820749) (lf 3408201) (lf 101716973740197))) (node (node (lf 14161240211) (lf 106115557171361) (lf 15638257833) (lf 125353990062096)) (node (lf 6641602578041397330052) (lf 5436448837) (lf 15571026104) (lf 13087801408)) (node (lf 4228259887) (lf 121510330785941) (lf 3522841) (lf 4228259887)) (node (lf 106115288703145) (lf 123710025195735) (lf 3318163) (lf 106115288703145)))) (node (node (node (lf 1409359877) (lf 4094124085) (lf 141302345375905) (lf 3539303)) (node (lf 102815008776339) (lf 1613893) (lf 139104127590605) (lf 12885426211)) (node (lf 1333088032240467976) (lf 7449862223) (lf 141304224768221) (lf 1925187)) (node (lf 3288703017) (lf 123159866687700) (lf 3309867) (lf 3288703017))) (node (node (lf 13356032135) (lf 106115557138605) (lf 1603336999258325028) (lf 3252619)) (node (lf 123708011454623) (lf 1468229558850871362) (lf 7449976881) (lf 1335403)) (node (lf 368675) (lf 6510223437) (lf 17249050849) (lf 16913186940)) (node (lf 434227) (lf 68725987057755) (lf 3375425) (lf 434227))) (node (node (lf 96217938927759) (lf 35738356260913) (lf 1612349146650951718) (lf 3506559)) (node (lf 55528088969221) (lf 12175328519692063703106) (lf 2056371) (lf 105565196386356)) (node (lf 4094009381) (lf 14430134419) (lf 3514795) (lf 4094009381)) (node (lf 103916265447573) (lf 139103322218715) (lf 3539273) (lf 103916265447573))) (node (node (lf 434197) (lf 141300197630113) (lf 893035) (lf 11275583528)) (node (lf 3154452519) (lf 7315496973) (lf 8389615707) (lf 125357211287616)) (node (lf 4228243471) (lf 990910679573217476) (lf 3522845) (lf 4228243471)) (node (lf 105565532881064) (lf 123710025097375) (lf 3473761) (lf 105565532881064))))) (node (node (node (node (lf 1106053) (lf 12685107355) (lf 1585320401457348688) (lf 3375461)) (node (lf 5704687637) (lf 9445602264933327044768) (lf 1958123) (lf 14228373588)) (node (lf 96218610196615) (lf 15906480325) (lf 16980598971) (lf 14227767363)) (node (lf 12819226791) (lf 119311441748167) (lf 3227943) (lf 12819226791))) (node (node (lf 10000343173) (lf 68723839311925) (lf 9445746397715736690848) (lf 3441009)) (node (lf 1279072875734843412) (lf 5704818693) (lf 1957999) (lf 14227767331)) (node (lf 101716705222823) (lf 14027448463) (lf 1153060609606910172) (lf 123159530176596)) (node (lf 91880723694654925561987088) (lf 14832853203) (lf 3391797) (lf 91880723694654925561987088))) (node (node (lf 2751602697) (lf 1135012671898730668) (lf 128108474179749) (lf 3391869)) (node (lf 417827) (lf 963883583311200390) (lf 202317522141232) (lf 105564391079976)) (node (lf 1532077) (lf 6510223377) (lf 3162371) (lf 138553498501216)) (node (lf 12550824083) (lf 53332555767885) (lf 3522881) (lf 12550824083))) (node (node (lf 97317584773263) (lf 175926223028272) (lf 1071984270166999238) (lf 98965710602256)) (node (lf 99517413531813) (lf 1695939) (lf 17248887001) (lf 123157382692916)) (node (lf 12685025453) (lf 1531274456545771588) (lf 3457297) (lf 12685025453)) (node (lf 846776247694688404) (lf 139103053717709) (lf 3375445) (lf 846776247694688404)))) (node (node (node (lf 1204359) (lf 12550824091) (lf 193520556802128) (lf 3506533)) (node (lf 98966046916740) (lf 581699) (lf 8389501029) (lf 15436333158)) (node (lf 783718705347707014) (lf 15906480269) (lf 1711436586065690716) (lf 15033172035)) (node (lf 16040452239) (lf 118761685926086) (lf 3424553) (lf 16040452239))) (node (node (lf 11074183301) (lf 4094074925) (lf 106993846205060452603936802) (lf 3539313)) (node (lf 855771900802187406) (lf 125908377247941) (lf 909391) (lf 15033172003)) (node (lf 6789194545579406164104) (lf 16040845519) (lf 1153060608667254972) (lf 15772319828)) (node (lf 106114751766697) (lf 16846151899) (lf 3522869) (lf 106114751766697))) (node (node (lf 92918464454791) (lf 532543) (lf 1044961022799544484) (lf 3506557)) (node (lf 1466531) (lf 5436383241) (lf 1007667) (lf 14362673192)) (node (lf 1925295) (lf 114912791199888) (lf 3252619) (lf 138553766936676)) (node (lf 1387141674136125460) (lf 6510321741) (lf 3293511) (lf 1387141674136125460))) (node (node (lf 10403094675) (lf 106115691389105) (lf 1071983720075411622) (lf 116557896908816)) (node (lf 125905424130181) (lf 1925339) (lf 17181769944) (lf 15772057652)) (node (lf 15906349229) (lf 1531274456545656852) (lf 3424537) (lf 15906349229)) (node (lf 417831) (lf 6510338139) (lf 3490133) (lf 417831)))) (node (node (node (lf 1597587) (lf 35738222026805) (lf 141302345490641) (lf 3424615)) (node (lf 18790645768) (lf 1630403) (lf 8389500973) (lf 11275624488)) (node (lf 22542605918217) (lf 7449747535) (lf 14020088513050138345532) (lf 15435874371)) (node (lf 3288719401) (lf 14564384981) (lf 3162411) (lf 3288719401))) (node (node (lf 11208302727) (lf 106115557187765) (lf 59930162274341) (lf 3473779)) (node (lf 999903581552459918) (lf 1026932878448541828) (lf 7449731119) (lf 15435874339)) (node (lf 8560118009301034123400) (lf 6510223439) (lf 210014909087806) (lf 15436791910)) (node (lf 864788446912544936) (lf 9224371956933029675162) (lf 3473719) (lf 864788446912544936))) (node (node (lf 112709673787525) (lf 106115691405471) (lf 1612349146651181126) (lf 3408255)) (node (lf 55528357437477) (lf 180324605132808) (lf 1666398938913718322) (lf 11275165736)) (node (lf 3288703013) (lf 14698586323) (lf 3416479) (lf 16912449643)) (node (lf 101716973740181) (lf 8389369941) (lf 3424585) (lf 101716973740181))) (node (node (lf 945853788618653843) (lf 106115557105825) (lf 15638241449) (lf 15771762704)) (node (lf 8412526040113757855906) (lf 6241787981) (lf 140753059381432) (lf 116561118134336)) (node (lf 7449485359) (lf 117112149942421) (lf 3244315) (lf 7449485359)) (node (lf 12953526453) (lf 123710025195679) (lf 3375457) (lf 12953526453)))) (node (node (node (lf 4630585349) (lf 68723570860085) (lf 9445746397716005191888) (lf 3309933)) (node (lf 119857371898002) (lf 5704884293) (lf 139104127590573) (lf 12886237248)) (node (lf 1333091880732508168) (lf 6375989263) (lf 141304224768189) (lf 1597547)) (node (lf 4362477613) (lf 1794139) (lf 3326251) (lf 4362477613))) (node (node (lf 891803995215036551) (lf 139101174472885) (lf 1603340847750348836) (lf 3449251)) (node (lf 123708011454609) (lf 127008023109831) (lf 7449747505) (lf 1925283)) (node (lf 483375) (lf 663629) (lf 17249050817) (lf 125359358771296)) (node (lf 3959857203) (lf 6510321755) (lf 3408193) (lf 3959857203))) (node (node (lf 96217938911367) (lf 1441187619047702576) (lf 13208364209366475784230) (lf 3539327)) (node (lf 55528894275589) (lf 1695949) (lf 1859795) (lf 12080144436)) (node (lf 7315234853) (lf 8043744303020015894674) (lf 3547567) (lf 7315234853)) (node (lf 101716973625493) (lf 139103053766869) (lf 3195211) (lf 101716973625493))) (node (node (lf 696341) (lf 7121298999747529801888) (lf 909419) (lf 12080889908)) (node (lf 56628003282983) (lf 14027432133) (lf 8389615675) (lf 126456722931776)) (node (lf 7449600047) (lf 990910679573217428) (lf 3178789) (lf 7449600047)) (node (lf 4228358203) (lf 122610245099679) (lf 3490145) (lf 4228358203))))) (node (node (node (node (lf 1204357) (lf 16845873339) (lf 193520556818524) (lf 3391845)) (node (lf 46732801122309) (lf 9445602263833815416992) (lf 1925347) (lf 1753246)) (node (lf 127005338443943) (lf 13758931085) (lf 1135045110511911098) (lf 14228676692)) (node (lf 11745419407) (lf 122610110881991) (lf 3309863) (lf 11745419407))) (node (node (lf 11074084997) (lf 4362575917) (lf 9445746396616225063072) (lf 3457393)) (node (lf 1279072875734794252) (lf 6778560517) (lf 909415) (lf 14228414548)) (node (lf 101716168335497) (lf 14966972615) (lf 1153060609606910140) (lf 125358553464916)) (node (lf 106114751783081) (lf 16846135515) (lf 3424565) (lf 106114751783081))) (node (node (lf 139273) (lf 1564735) (lf 130307497435301) (lf 3416479)) (node (lf 811043) (lf 1035941177349128326) (lf 202317387923504) (lf 11274838056)) (node (lf 1925293) (lf 123709085573265) (lf 3187075) (lf 126459138850916)) (node (lf 837768498751226002) (lf 68725987057749) (lf 3547567) (lf 837768498751226002))) (node (node (lf 7674638247921714299016) (lf 175926223011888) (lf 1071984270166999206) (lf 105562780467216)) (node (lf 125905692598437) (lf 1794255) (lf 17248886969) (lf 125356405981236)) (node (lf 15906250925) (lf 1531274456545771540) (lf 3522833) (lf 15906250925)) (node (lf 846777897163456660) (lf 1008927827197329612) (lf 3391829) (lf 846777897163456660)))) (node (node (node (lf 1335431) (lf 16845856923) (lf 123710025212121) (lf 3539301)) (node (lf 116558232961156) (lf 680003) (lf 7315693645) (lf 1925278)) (node (lf 1035923583015338118) (lf 1695823) (lf 1711436586065690684) (lf 15033983072)) (node (lf 8781505959783715618958) (lf 122060287959238) (lf 3457321) (lf 8781505959783715618958))) (node (node (lf 13221666949) (lf 68723570810925) (lf 15504023779) (lf 3359091)) (node (lf 999903581619609754) (lf 125907840311429) (lf 909359) (lf 15033720928)) (node (lf 8560118009301034123428) (lf 14966972559) (lf 8255299679) (lf 138552693194836)) (node (lf 97318390276241) (lf 14967070875) (lf 3359031) (lf 97318390276241))) (node (node (lf 92918464454789) (lf 4362592303) (lf 1062975421309026468) (lf 3539325)) (node (lf 1859747) (lf 180325276237892) (lf 811091) (lf 123156577386536)) (node (lf 1532067) (lf 1728595) (lf 3293443) (lf 15435915366)) (node (lf 1387137825643986964) (lf 8389402717) (lf 3342663) (lf 1387137825643986964))) (node (node (lf 12013707411) (lf 141300197744817) (lf 15638257893) (lf 14362476560)) (node (lf 125906229502117) (lf 1053962173398220994) (lf 17181769912) (lf 138550545711156)) (node (lf 1433647) (lf 119311307530437) (lf 3473689) (lf 1433647)) (node (lf 516135) (lf 6510338127) (lf 3539285) (lf 516135)))) (node (node (node (lf 873787397950718084) (lf 4362575931) (lf 123709890961569) (lf 3457383)) (node (lf 1269787) (lf 1728707) (lf 68726792429645) (lf 12080021539)) (node (lf 26940786663433) (lf 6375989319) (lf 1711436585126035516) (lf 15436636262)) (node (lf 4362477615) (lf 15101272279) (lf 3195179) (lf 4362477615))) (node (node (lf 13355786375) (lf 139101174472891) (lf 1603340847750594628) (lf 3506547)) (node (lf 106113677910161) (lf 1630279) (lf 131407143362735) (lf 15436374118)) (node (lf 8560118009301034107016) (lf 663631) (lf 210014908956734) (lf 1753195)) (node (lf 797232803100295312) (lf 1810525) (lf 3506487) (lf 797232803100295312))) (node (node (lf 148439304617999) (lf 106115691307167) (lf 1612349146651181094) (lf 3441023)) (node (lf 29139809902597) (lf 180325276237832) (lf 2056419) (lf 15771959336)) (node (lf 4094042157) (lf 14295916691) (lf 3449251) (lf 16913358972)) (node (lf 103915996995749) (lf 8389369933) (lf 3457353) (lf 103915996995749))) (node (node (lf 1220629) (lf 141300197728433) (lf 128108541542568) (lf 138548129792016)) (node (lf 8412490009117514285188) (lf 7315497029) (lf 2056315) (lf 14362869824)) (node (lf 4228243495) (lf 121510599237829) (lf 3440925) (lf 4228243495)) (node (lf 12416622761) (lf 123710025162959) (lf 3408225) (lf 12416622761)))) (node (node (node (lf 2483200005) (lf 8389107771) (lf 8302034753247350751392) (lf 3342701)) (node (lf 119859250970779) (lf 6778626117) (lf 139104127393965) (lf 548899)) (node (lf 1333091880732491784) (lf 14027448519) (lf 139105067180253) (lf 16912449603)) (node (lf 4362477609) (lf 6376104027) (lf 3178801) (lf 4362477609))) (node (node (lf 1122313) (lf 139101174472877) (lf 130307497681061) (lf 3187075)) (node (lf 123158188531856) (lf 118211393151111) (lf 202317522370640) (lf 16912449571)) (node (lf 10994736881380318609442) (lf 6510223437) (lf 141304224555201) (lf 126458870415456)) (node (lf 483379) (lf 68725718605909) (lf 3440961) (lf 483379))) (node (node (lf 113811198828687) (lf 1441187619047702576) (lf 131407277777095) (lf 10604380176)) (node (lf 88253503491431971867082756) (lf 1679555) (lf 1859763) (lf 13087703092)) (node (lf 7315365933) (lf 1744981) (lf 3383707) (lf 7315365933)) (node (lf 846777897163571364) (lf 123709890928845) (lf 3244363) (lf 846777897163571364))) (node (node (lf 3556941829) (lf 9445602264933595545776) (lf 876643) (lf 12886196288)) (node (lf 6912548903) (lf 14832771277) (lf 1007707) (lf 12885778496)) (node (lf 11879702695) (lf 972894631594852500) (lf 3227941) (lf 11879702695)) (node (lf 4094124083) (lf 122609976598687) (lf 3514795) (lf 4094124083))))) (node (node (node (node (lf 1335429) (lf 12819325107) (lf 1585320401457348688) (lf 3424613)) (node (lf 117110136283283) (lf 1597507) (lf 2056427) (lf 15033679968)) (node (lf 127004935774343) (lf 15906611405) (lf 2072701) (lf 1753155)) (node (lf 16040452263) (lf 999917878962176198) (lf 3375401) (lf 16040452263))) (node (node (lf 13221568645) (lf 68723839311917) (lf 1859683) (lf 3482023)) (node (lf 122606352326799) (lf 55531042086981) (lf 7449927759) (lf 1753123)) (node (lf 101716705222821) (lf 16040714439) (lf 1153060609606779068) (lf 126458065109076)) (node (lf 97318524493969) (lf 14832853147) (lf 3473717) (lf 97318524493969))) (node (node (lf 2751602697) (lf 4362592315) (lf 1062977070778040516) (lf 3441021)) (node (lf 1351843) (lf 5436399685) (lf 1007715) (lf 13087604776)) (node (lf 1433763) (lf 123709085556881) (lf 3195139) (lf 15301697636)) (node (lf 1482805) (lf 6510321749) (lf 3211591) (lf 1482805))) (node (node (lf 7674638256168252850312) (lf 106115691421873) (lf 1044962122311188646) (lf 9664225296)) (node (lf 99517145063557) (lf 1925327) (lf 17248755897) (lf 126455917625396)) (node (lf 12684992677) (lf 1531270608053633044) (lf 3375385) (lf 12684992677)) (node (lf 4228276263) (lf 1135030266232520908) (lf 3424597) (lf 4228276263)))) (node (node (node (lf 1597575) (lf 9224227824150620029082) (lf 141302345490653) (lf 3359079)) (node (lf 116560313360530) (lf 811075) (lf 7315693613) (lf 16912728188)) (node (lf 1384489) (lf 5436465223) (lf 1711436586065559612) (lf 15301640259)) (node (lf 1450033) (lf 122060220809414) (lf 3506473) (lf 1450033))) (node (node (lf 13221798021) (lf 8389107765) (lf 8634112179769926238370) (lf 3391859)) (node (lf 8191210140627843104910) (lf 125908377182341) (lf 7449927759) (lf 15301640227)) (node (lf 8560081976655523119240) (lf 16040714383) (lf 7449862207) (lf 15034138720)) (node (lf 106114751766673) (lf 14698569883) (lf 3408183) (lf 106114751766673))) (node (node (lf 92368171745412) (lf 516155) (lf 1062977070777794724) (lf 3359103)) (node (lf 1351717) (lf 1477224662940811272) (lf 811059) (lf 125355600674856)) (node (lf 1925307) (lf 6107603027) (lf 3326211) (lf 15772467302)) (node (lf 1387141674136010772) (lf 68725718556749) (lf 3375433) (lf 1387141674136010772))) (node (node (lf 12013756563) (lf 106115557171377) (lf 128108608659625) (lf 123154966773776)) (node (lf 125906229436549) (lf 1679437) (lf 17181638840) (lf 12885450816)) (node (lf 3288719399) (lf 121510330785989) (lf 3490073) (lf 3288719399)) (node (lf 170428463464486) (lf 1576312652513886286) (lf 3211615) (lf 170428463464486)))) (node (node (node (lf 1089541) (lf 68723839311931) (lf 141302345474257) (lf 3506535)) (node (lf 155037179789339) (lf 1859779) (lf 110016824868412175078228012) (lf 12080930868)) (node (lf 1333091880732508196) (lf 7449731143) (lf 141304224768237) (lf 876611)) (node (lf 35737416605737) (lf 15101272277) (lf 3244331) (lf 35737416605737))) (node (node (lf 13355835527) (lf 139100906021045) (lf 1603340847750594596) (lf 3539315)) (node (lf 123705863954577) (lf 6912860231) (lf 131407344681134) (lf 876579)) (node (lf 385069) (lf 6510223439) (lf 210014103650366) (lf 1925334)) (node (lf 1466419) (lf 53332555817045) (lf 3522871) (lf 1466419))) (node (node (lf 87420906365063) (lf 1581121) (lf 1612345298024710182) (lf 3473791)) (node (lf 55528894308389) (lf 180325276221448) (lf 2056403) (lf 138549740404776)) (node (lf 7315267629) (lf 14698602707) (lf 3482023) (lf 7315267629)) (node (lf 103916265447589) (lf 123709890978005) (lf 3490121) (lf 103916265447589))) (node (node (lf 172037) (lf 141300197728417) (lf 1925227) (lf 1335454)) (node (lf 1368103) (lf 7315628109) (lf 1024123) (lf 123158187999296)) (node (lf 7449468967) (lf 119311307415701) (lf 3490077) (lf 7449468967)) (node (lf 12953526441) (lf 123710025162911) (lf 3440993) (lf 12953526441)))) (node (node (node (lf 4630683653) (lf 35738221977645) (lf 9445746397716005191840) (lf 3375473)) (node (lf 119859250946194) (lf 5167947781) (lf 1067481769849749676) (lf 1335363)) (node (lf 97318121824421) (lf 14966989007) (lf 141304224653533) (lf 16913031292)) (node (lf 3288670225) (lf 8255168603) (lf 3309873) (lf 3288670225))) (node (node (lf 2751537157) (lf 139100905971885) (lf 130307766132933) (lf 3219847)) (node (lf 303139) (lf 127007486173319) (lf 202317522370608) (lf 16912769148)) (node (lf 1433773) (lf 794705) (lf 17248821441) (lf 15033262176)) (node (lf 12550840499) (lf 6241869909) (lf 3473729) (lf 12550840499))) (node (node (lf 927837190414786694) (lf 175926223028284) (lf 128108608413863) (lf 10939924496)) (node (lf 88255274378863047984037892) (lf 1794253) (lf 1728691) (lf 116560312827956)) (node (lf 7315234829) (lf 46734814781461) (lf 3244301) (lf 7315234829)) (node (lf 846777897163571348) (lf 139103322218709) (lf 3293515) (lf 846777897163571348))) (node (node (lf 5704425477) (lf 9445602264933595545760) (lf 1007723) (lf 1294403)) (node (lf 6912598055) (lf 15906513101) (lf 1007675) (lf 15772155968)) (node (lf 12819243183) (lf 990909030104334484) (lf 3309861) (lf 12819243183)) (node (lf 4228341787) (lf 1008928926708973774) (lf 3539297) (lf 4228341787))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d5e2b5863b0bed 0x1d6628584c906c5 0x15542ab86470bd2 0xa8421d86070c12) (w 0x132429a475b8916 0x1d7e32286048ebb 0x131421d87618c42 0x1d9604081ca8ec7)) (q (w 0x19442d647678372 0x190a3b5c5670ed3 0x1dbe2fa876d8c8a 0x1dce20287718a16) (w 0x4f412880f903dd 0x152c2bd859701be 0x42a185490a8a 0x1dde25285328eeb))) (q (q (w 0x1de629184d706f5 0x19043bdc6510c9d 0x1dfe3b686208efb 0x72a3c0c4bd0a16) (w 0x1e16110878380f2 0x1e1e2ae864f0a6d 0x1e2629d85390ded 0x1e243a1853f0e01)) (q (w 0x1c0405c868e8f17 0x9540a8478d8e86 0x10a4229425584a6 0x169431d85748f1f) (w 0x1e4632285ba8aeb 0x1e4e32786510be5 0x18b426947958812 0x193c29a462d8aba)))) (q (q (q (w 0x16923cbc5b90aba 0x133421c47998c76 0x1e7632285e48f37 0x1e1c2f9479f8bea) (w 0x17ee2fe85fa8f0f 0x1e442d147a18b82 0x101a3d2c25b0f47 0x14c2203c6590bf6)) (q (w 0x640e647a789ee 0x1eae31d85e68f53 0x17ac2ac85a90399 0x1ebe1fb83888f5b) (w 0x17942a985f50815 0x1ece27b85328f63 0x38c074874902a1 0x92c29a47b5818e))) (q (q (w 0x16e23dcc4f70f6f 0x16e413147bb8ca2 0x16e23dec64f0aba 0x98c0f787bf8ed2) (w 0x1f0e07181508f83 0x98a3e2c1ab02a1 0x16b40f747c78496 0x1f2e0dc81cc8f93)) (q (w 0xb623e6c6510c3d 0x15da3e7c3bb0796 0x86409e45778ab2 0x17c42ef47d18456) (w 0x1f4e09e82d90b32 0x149a3eac0870029 0x15442cd47d78476 0x1f662f0859b827a))))) (q (q (q (q (w 0x14da3edc50302a1 0x16f43e347dd894a 0x1f8632285a28fbf 0x1f8e2f585fd0b51) (w 0x6e43d6c7ad06cd 0x182431385e88fcb 0x1fa621c83670fcf 0x14da3ddc7bb0c9d)) (q (w 0x1ec41b547eb8f7a 0x1fbe2fe85ea8fdb 0x4c23f8c1f509d9 0x14aa3f9c0c70192) (w 0x5940a847f58912 0x1fe6328860e8fef 0x13f429a47fb8c06 0x1ffe26585348ffb))) (q (q (w 0xd9a400c5010765 0x166409e480389a2 0x1f363e6864e8b33 0x1f3429948058986) (w 0xe8418082ec900f 0x157430784529013 0x4d2405c429094a 0x1dda406c1ab01c6)) (q (w 0x154c2d747bd8f7a 0x19dc3408014901f 0x42c0a481c48d03 0x204606481f703e6) (w 0x191a3dfc7bf04bd 0x143c0e587998f32 0x204e03c83cd045e 0x205e0dc881589ee)))) (q (q (q (w 0x1f5240cc63b0c8d 0x92c12f47d58112 0x1ce429d86f49037 0x143a40ec22f0442) (w 0x20241bd481f89ee 0xeac282480986fa 0x1eda410c14b0292 0x7bc265838907d2)) (q (w 0x16e42ae85ad0c9e 0x7ba411c24b04c6 0x15742d688258496 0x1c92414c5a1104f) (w 0x143c28683c50916 0x202640483889057 0x1efe12587bf03dd 0x190a416c2210372))) (q (q (w 0x19142c4482f8f22 0x16f2419c5a31063 0x128241ac58b0c76 0xeb41ff48378606) (w 0x20e605880ab064a 0x209e3e388270b71 0xe2241dc4d10395 0x202241ec3510756)) (q (w 0xd440fc881100da 0x42c0a485049013 0xde2420c0c9107f 0x18ec2e94843876a) (w 0xb54423c5f7108b 0x18ec2d848498812 0x14d40f785b18caa 0x15542e982d49097)))))) (q (q (q (q (q (w 0x213e31c8548909b 0x1282428c0010b2e 0x214e223844b02d2 0x12840b281690269) (w 0x14841bb81e490ab 0x215e07484490896 0x162a42cc23f02a1 0x216e311858b8c76)) (q (w 0x216242ec4c5022e 0x213c2ee4859846e 0x100a427c2d90002 0x217e1e487718ee2) (w 0x102c430c76f0a1d 0x1f0e3e181e090c7 0x722432c2af10a5 0x19142e848678372))) (q (q (w 0x15743e448698bca 0x102a435c5cf0f93 0x6fc0a8486d878e 0x21c624c844890df) (w 0x70c439c50309c1 0x39400a815110eb 0x12642238449055a 0x21e626781ee90ef)) (q (w 0x10e243dc1b903dd 0x15442a7487d81ae 0x112c0b288368a9f 0x7d40748449026a) (w 0x21540fb85408aa3 0x21fe2668434906f 0x154c2f2860506c6 0x220e114825c9103)))) (q (q (q (w 0x7e2442c2570a81 0x13dc285488783a2 0x222e125887a9113 0xd92446c50109c1) (w 0x10ea447c3c70106 0xcfc204489181ae 0x22563b7840a9127 0x1e8412f48978a16)) (q (w 0x226e15086f89133 0x1e8e0e587a304bd 0x1be404081b90446 0xcfc205489d8dca) (w 0x154c450c5f5113f 0x112444e48a38c86 0x228c28584890916 0x2184202489d878a))) (q (q (w 0x22961c984ea90c3 0x42a453c19d04c5 0x1432454c17d0246 0x22b613288ab905e) (w 0x22be0dc82230f7d 0x7d40fb86e10dea 0x22c607b80c90216 0x7cc39880d70dc1)) (q (w 0x67406786f50892 0x15642c7811b0232 0x12419f82d50bae 0x4fc08286cb0942) (w 0x1cdc16182db1162 0xe407b82b50526 0x22c622f850708c2 0x175a459c4930a19))))) (q (q (q (q (w 0xb542c788b58bfa 0x67419f88b78236 0x22ee25c850c9173 0x7dc36f88af0de5) (w 0x15c245ec0f703ea 0x22fe04985718ab6 0x12407b82b51171 0x204a45ec8bd0d92)) (q (w 0x7cc36f88c18372 0x229427b88bd0de6 0xb52458c45f1162 0x117c27648bd8092) (w 0xa841b548b19162 0x231615083629187 0x2272463c07b1185 0x7dc09086d90496))) (q (q (w 0x118422f84f709da 0x23263d58646913b 0xa64465c50b06d6 0x2336224844b0912) (w 0x191c2aa85e71185 0x122c28548cf878a 0x233437c88cf11a3 0x118407b84f7115e)) (q (w 0x22be22f8081078a 0x17ac28784c906c9 0x16a42aa85590c8e 0x22bc44e45a58b4a) (w 0x13b409081f70fe2 0x152400045eb88be 0x179c1b2489d8a96 0x72c32384d10aaa)))) (q (q (q (w 0x24a457c5a50a1e 0x20c42f248cf8ad2 0x20c6150836b0232 0x3dc08c48d38df2) (w 0x13dc11788ae91ab 0x22c446bc081078a 0x155432388d091b3 0x1b3c150836b0bce)) (q (w 0x1ca46dc0cf119a 0x138400a85050762 0x5240e881db01de 0xb7c42940738296) (w 0x204427088dd8a0a 0x7e40788005005e 0x4fc0a4814b00e6 0x13b428380c90216))) (q (q (w 0x233427583990706 0x117c01c84010526 0x17ac1e2835d08c2 0x20c2039c4f71162) (w 0x20c636086e50092 0x1be445cc0491171 0x7cc3ad88df8d9e 0xad403984ed1062)) (q (w 0x17ac1e2845f01ee 0x2332039c8d91162 0x233a418c3c509ee 0x7cc46f48cd8092) (w 0x236a467c0f70dca 0x17942a988cd09ee 0x13b446782a106d6 0xad403980cf1062))))))) (q (q (q (q (q (q (w 0x17ac1e2846108be 0x22c403d88d91162 0x17ae12588a680e7 0x1b92418c04905a5) (w 0x88c45748b18542 0x112c45848cd8102 0x63c13148cf8532 0x236e114825e91b3)) (q (w 0x1b3a442c5071109 0x174c16648e18542 0x102c471c5f70aaa 0x16462ad859091cb) (w 0x7bc2dbc55b0b6d 0x21ae125886a91cf 0x542474c1c10029 0x122c37248eb820a))) (q (q (w 0x23be24586ce91db 0x174c2aa85f70815 0xcfc479c2d511e3 0x23de1e288f58092) (w 0x12447cc33f05a9 0x23f604087ca91f7 0x111c24488a30a15 0xb3a47fc3c509ee)) (q (w 0x17942e9836b0122 0x17d42fb85530aaa 0xf1415a833f113e 0x16aa47fc8ff0532) (w 0x17b447e855b8ab6 0x240619f87ec8b57 0xb32428c8510279 0x190c19f85530ba2)))) (q (q (q (w 0x205c47688b10a16 0x118422f82b511fe 0x24a476c3c509ee 0xc0c15848ff80f6) (w 0x1544224844b004e 0x20fc270490381d2 0xac41ac81c105be 0x111c224802f002a)) (q (w 0x20fe01c80c90526 0x324085814911b9 0xd640e084e10a0e 0x32422580ef002a) (w 0x42c09f84a091bb 0x120448188dd0606 0x117c01c80c90526 0x23b4283835d08c2))) (q (q (w 0xac4170883e91bb 0x111c224802f01d2 0x117c14988ed11ba 0x20fe283835d08c2) (w 0x72a46ec2990895 0x2042d2c4cb0b4a 0xb32466c8cd0446 0x165c09e4905867e)) (q (w 0xd94264850a920f 0x10d2484c5e30c82 0x23ec477490b898e 0x15542e886470a16) (w 0xf142f285e70aa6 0x17762ee82d88bcf 0x179c1b588f711c1 0x17a2f3c4f7078a))))) (q (q (q (q (w 0x2cc13d805f816a 0x1ed408f806b04a6 0x47e0e081dd03be 0x6fc011880d02a1) (w 0x5407381dd03ca 0x190c4158211023e 0x1a2420585f50aa6 0xd741508749067e)) (q (w 0x15040f984f7078a 0x47e06484010a0e 0x240213dc23302a1 0xe142f38105023e) (w 0x23b42a081f309e2 0xe420082b50526 0xf1428382bb08be 0x47e03d883f00e6))) (q (q (w 0x7940ef80e711d1 0x1ed641785148bcf 0x121c26c82050f85 0xd8c264850e840b) (w 0x1f0e2a985e50c86 0x17e4312c6270c49 0xcfc15088e4901b 0x1fb2470c6cf107f)) (q (w 0x1d2c37682a10102 0x23a615082cc91cb 0xf404948ed867e 0xac4013883691df) (w 0x20de224844b0606 0x540a8835910e9 0x1fb243ac0eb01ca 0x19142b448f7878e)))) (q (q (q (w 0x59c078490d8b46 0xac4180852b03ae 0x221a487c447005e 0x1d7c2e848878242) (w 0x20c4489c43b1223 0x245e24c890e922b 0x19840d083430ec5 0x9415080651172)) (q (w 0x3d446f818502fa 0x127418582ff02a2 0x33c07b80c90912 0xc2e281848704ae) (w 0xad41da883f11bd 0x75c0b380f2893b 0xc2c24e852b0ec7 0x140424382ed122e))) (q (q (w 0xa4c12b888709c2 0xd7407b80c9056a 0x234a185c4ed0242 0x1276361807b0092) (w 0x7cc079813f0215 0x1274469c1210192 0x243c3b1852b076a 0x33c1ae80f70192)) (q (w 0x2454361449d8242 0x33c46986f91136 0x1440848d38242 0x13840e8888701e2) (w 0x234c24c82ed0a02 0x1274240848902d2 0x32415a82930616 0xe0c27681210072)))))) (q (q (q (q (q (w 0xaec230845f09d6 0x17642c881188617 0x1276361804911f2 0x168c2f288030399) (w 0x192469c5531023 0xbc17d8305009e 0x33c45c849c921f 0xf1c41f4915856a)) (q (w 0x243c22388df122f 0x245441181a10cc2 0xbb4085818502fa 0xa4c27084870a02) (w 0x118422f80390192 0x127444384e70576 0x33c185853b0242 0xd92411c2b501ee))) (q (q (w 0x162432285e500f6 0xad4470819d022e 0x111c3b18529076a 0x135c1ac8015005e) (w 0x3241498823069a 0x1274230845f0072 0x33c185853b0242 0x16223b1c2b501ee)) (q (w 0x244c47448238ebe 0x126446f833f0542 0x145c270835705da 0x221c3b184810912) (w 0x3dc15a82930242 0x14ec06782bb08c2 0x243c05e47638616 0x3cc01581de817b)))) (q (q (q (w 0x2c405e844701ea 0x146c28082ed0cf2 0x14ec20084e10a2e 0x17cc43640bd8daa) (w 0x6dc0f785ad0aba 0x60c0be824b017a 0x324085813f030a 0x234c2e840bd81ee)) (q (w 0x2f2079c8e90102 0x3dc15a849d1172 0xcfc1c2853b019e 0xc2c3b184f10706) (w 0xe422f84610576 0x21cc0a840bd8526 0x204224ec0e30382 0x203e040887b101e))) (q (q (w 0x181421c84cf1049 0x17442ae85530b5a 0x203a302c8e90b9e 0x181630286e50496) (w 0x22c40dc882911f9 0x1be2302c0f70c0a 0x181436c889b01e6 0xac422340f3867e)) (q (w 0x181643a82e10902 0x70424e848709c1 0xa4c00a860501e6 0x117c01c80c9056a) (w 0x414067835d08c2 0x39c07580f28c0b 0x13c41c180bd0c0a 0x33c185853b0ec6))))) (q (q (q (q (w 0x73205ec45f056a 0x8843df40f38102 0x14ec0fb84ec8617 0x77428d84e08c0b) (w 0x3dc10887be8a37 0x203e07b88268ec7 0x1140a881ad0cc9 0x4d40c7880f0dfe)) (q (w 0x1be2408c0c9007a 0x23a4167882991ba 0x8c09a4873867e 0x1d8c40785e7031e) (w 0x15b42ab85d510e6 0xad414988110126 0x1be2407c0390192 0xb41e3844b107e))) (q (q (w 0x1bfc0a8823f0bce 0x179a408c2b50526 0x20443b1880f00ea 0x5401c80c90526) (w 0x146c0db81c1037e 0x1d8e01c80c90526 0x15b4407c6270ba9 0x21ce04988731023)) (q (w 0x81c05980630159 0x54428184e10416 0x11409a8665035a 0x20433e8873007a) (w 0x21b2031c6ff0db2 0x15ac2aa85f7067e 0x221e03d88758126 0x21aa469c06f0389)))) (q (q (q (w 0x198c19f88e90372 0xf444346718ce2 0x1f02435c1ad026a 0x13409a824b031e) (w 0x13840db81c3002a 0xa4c43581510a06 0x118422f80f70192 0x542435c039020a)) (q (w 0x126c1d984e10416 0x1124176851f0a2e 0x21ac338487790ee 0xe403180f710ee) (w 0x118408287630526 0x19c615a80c908be 0x3dc338882d0dd5 0x1184082876300c6))) (q (q (w 0x19c615a80c908be 0x21ae37581b9104d 0x1b942aa85d311d1 0x209c13181b90b7a) (w 0x204404948dd8496 0x21ac43b88dc9023 0x18c33881a10686 0x13c41c283830ec6)) (q (w 0x3dc06482b50526 0x41415d84610072 0x1fb2031c45f0c0a 0x23c1e380310532) (w 0x21cc022866500a6 0x1b6419f82ed0102 0x541ae82b50dfe 0x19c614980390192)))))))) (q (q (q (q (q (q (q (w 0x15142bd88ed01bd 0x2fc14480010a86 0x173c2f180f306ce 0x16b40cd855d0b42) (w 0x2040dc887b104e 0x23c01847638496 0xe4064801506ba 0x245c37240318526)) (q (w 0xad40298031055a 0xa4c01c80c9002a 0x68443888dc8063 0xbb419f80310cc6) (w 0x3dc15a87630dd6 0xe40648015002e 0xd9a018c6710526 0xd5c018405390d2))) (q (q (w 0x117c1c4834d06b2 0xc608782bb08c2 0x23e1f483c70805 0x23a437c888b0dc9) (w 0x15742aa85ad0ba6 0xcfc04785f30bee 0x209426587b6811f 0x19c62ae85ad0c9e)) (q (w 0x23a3b1c4090be6 0x19f2047c0f7056a 0xbb41fd833f0ec6 0x23c22488710902) (w 0x7d4273803107d2 0x3dc1498063024a 0x181405e82bb08c2 0x233c47b403188be)))) (q (q (q (w 0x18e19f807b105a 0xf1c41f88290fd9 0x1fc403d8063067e 0x3dc15a86050062) (w 0xc605e846108be 0xa642a985e506d5 0x2384205844b0bea 0xcfc45c83c700f6)) (q (w 0x12403d887280c7 0x98a031c0630d86 0x3dc031408f8b7a 0x2f4230845f056a) (w 0x15b447f40638062 0x23e405ec5d50aae 0x1982092c6c10092 0x2d443a8049008a))) (q (q (w 0x204447c45578162 0x2042ab86790092 0x42c0c28183024a 0x13ac276838503e6) (w 0x32415a80630a76 0xc6018845f0072 0x18e04987570815 0x1012092c49b0891)) (q (w 0x1dac0494557878e 0x1dae040887b0bab 0x15a2408c0d50ee9 0xf0c1b148298f3a) (w 0x15142a18000907f 0x15161e3836a8a87 0x1d2a435c0b50161 0xad41498903122e))))) (q (q (q (q (w 0x2392439c75506ba 0x2ca43ac33f078e 0x95404c80ad00be 0x3ac072801502a2) (w 0xa4c3478875106e 0x117c01c80c90802 0x1d5415d835d08c2 0x13b42308873020a)) (q (w 0x17e22f84f1070a 0x67c33a886b0d1d 0x175c2ac858f0236 0x12447c81850306) (w 0xe1402f86d70216 0x3dc06482b509e2 0x204202fc45f0072 0x93c0ac881181ae))) (q (q (w 0x168c0f7876711fa 0x17442ae85530b5a 0x12447c81b90b9e 0x7dc0f986d70dda) (w 0x1d4c07b82b500be 0x214202fc71d0d7a 0x10410f8213032a 0x6e43b587bf104e)) (q (w 0x13b436b81f50dda 0x1c042a088b90496 0x3dc20082b500be 0x1c7435e875308be) (w 0x124040809280bf 0x47c018805e8ed7 0x17e1e383648063 0x163208fc0310e71)))) (q (q (q (w 0x20de2b6858d8c4e 0x13c2439c4010a81 0x100443981f30732 0x235c370835d08be) (w 0x1ce018811f00e6 0x16ec2a98643103d 0x1bd2321c81b023f 0x1ce039853b0062)) (q (w 0x16f440fc63b0ad5 0x98c25d840a90eb 0x17942a985bb0bea 0x209426583650a66) (w 0xf1c03980f70496 0x12ee32785ad00f6 0x3dc25d84d11049 0x102a039c5ad00e6))) (q (q (w 0x17cc049836b0596 0x1cc2ae85670bc6 0x22a2039c3c700f6 0x1e442f244bb8192) (w 0x1cc1cc84ea8f23 0x10041ae803108be 0x1bcc1c986f48063 0x21de14982c280e7)) (q (w 0xaec454c8b90d95 0x22e436448cf856a 0x233c43b88a511af 0xc401c80f7056a) (w 0xc4082807308be 0x24a46ec45f09d6 0x17cc44948df80f2 0x24c48681cc91c3)))))) (q (q (q (q (q (w 0x23b6020809291cb 0xe4487c0c90215 0x245641686de9227 0x7d401880f70de6) (w 0x1b8248cc45f09da 0x24641c986f5105a 0x13b40fa84eb01ee 0x32446e810b08be)) (q (w 0x66440848dd8072 0x7bc08d8119049e 0x15742ac85ad0b1e 0x12447c85cf0bae) (w 0x1b2c37085598372 0xe4c38386a70e6a 0x1b7a408c4eb056a 0x1c0c39486c90ab2))) (q (q (w 0x18140f988110d46 0x3dc15a84ed11ba 0x20b2302c03108be 0x181429d86f301ee) (w 0x235a408c0310dbe 0x3dc15a881103ea 0xc4302853b0de6 0x1f3c10a87d89023)) (q (w 0x97c205819b032a 0x1a8c2dc85f304c6 0x523e7c7290e06 0x6dc28d849d01ce) (w 0x1f3c2ae85ad104a 0x1b243b1810507da 0x1c841c188b9067e 0x32415a82930496)))) (q (q (q (w 0x1cac230803901ee 0xc4302853b0de6 0x245422f881109e2 0x14ec01880f70de6) (w 0x20743df449d8c0a 0x3dc37a86e10372 0x1f3e1a883888a37 0x14ec28d87d98726)) (q (w 0x22a437a451b87d2 0xcfc47184089023 0x146c19f8762903b 0x1f440e5476381ee) (w 0x42a4854b0b2e 0x7bc04982510082 0x15542d685a30ad6 0x17d42fb855d0aa6))) (q (q (w 0x1e419f84090be6 0x1bbc37e86d90372 0x146c07b87630d32 0x146e302849d0a76) (w 0x4140fa88590bcd 0xf6c17645498192 0xd441be837b0602 0x152e14982c30726)) (q (w 0x152e2a582bb1021 0x1f5429d80f7056a 0x146c14980c90072 0x154e0878605093a) (w 0xad42a988b90dfd 0x154e302853b01ee 0x3dc15a86d50a95 0xa4c06480390faa))))) (q (q (q (q (w 0x13c41c987368a97 0x152c0fa85490aab 0x127428d87d50aa6 0x32414986050a76) (w 0x5224ec45f0072 0x137c0e0837f004e 0x38c0b181e1026a 0x520b1c7d50bce)) (q (w 0x78427080e706aa 0xf9c0b1886f0faa 0xb0c16d82e505ce 0x179c27882050726) (w 0x118422f810503ea 0xa4c06480390faa 0x816157844a82c7 0x3dc15a81f31021))) (q (q (w 0x146e200849d02c6 0x9dc04f80af0d09 0x7840e080af8a82 0xc9417287d50802) (w 0x152627682930586 0xb942708355015d 0x13b414982c3064a 0x60c28d854903aa)) (q (w 0x12742008149030a 0x32401c845f08c2 0xb940a4849d0a0a 0xe40a582930586) (w 0x13c40f98242815f 0x127422f80af0726 0x1502057c149027e 0x22941c984f103e6)))) (q (q (q (w 0x75624e845f0802 0xc407b88cf00e5 0x1ce01c82930586 0xd540f1802f0029) (w 0x1f541bd838109be 0xa4c064803900e6 0x2bc200849d02c6 0x100424e83e703aa)) (q (w 0x75416182e505b6 0xdfa039c0390526 0x70400a802f07ce 0x7cc0ef81e509be) (w 0xb0c16d82e500e6 0xe43ea80af03aa 0x100424e82930192 0x32420081630216))) (q (q (w 0x190a039c49d0072 0x1cb4057c229079a 0x58e24e803100e6 0xcfc024819f116d) (w 0x1c841c2886b0cd6 0x7cc27880f7056a 0x60c0c286f308be 0x58c34181050d92)) (q (w 0x225a0b1c03100e6 0x1c942458183879a 0xcfc396872b1206 0xe406482930216) (w 0x1cb422f84f708c2 0x58c0188073093a 0x42e03e809280e7 0x1b7a0b1c0d70231))))))) (q (q (q (q (q (q (w 0x1274018872d102e 0x156436b403180e6 0x1af438e870103ee 0xad40dc88130ea6) (w 0x20f442041d581ee 0x146e0fb880909c2 0x75607b882d03a9 0x20240fb830b0e01)) (q (w 0x13d427b84e10eaa 0xd4427881d50996 0x3dc14982bb0726 0x1274230845f0072) (w 0x1ce20eac03100e6 0x12740ea8549902e 0xaec03986e103ab 0x154e45f85fe8a97))) (q (q (w 0x190a2acc40500ea 0x2bc376455d8452 0x15ac28d86d88ad7 0xe4c27881d50dd6) (w 0x118414982c306a2 0xc42a58073093a 0x1442018c03908be 0x1e84205407389ee)) (q (w 0xb0e328858683ab 0x82c270445f8b5a 0x8b42864461841a 0x192c468449d8926) (w 0x146e230809e8a23 0x90a13dc23904f5 0x1dc22a5c13f0292 0x122c27b856b879a)))) (q (q (q (w 0x1f3425f4597867e 0xc0c22445a38a62 0xe022f3c44b0b5b 0x216c08d46058532) (w 0x1f4611482648ec7 0x10da328c6510c05 0x20260e687d5899e 0x13c2408c8c90a1d)) (q (w 0x20dc04948138726 0xe62416c0490236 0x12408d483d8576 0x201e40384be9083) (w 0x114a435c3870dc1 0x6a413d486f899a 0x13ba44bc28304fe 0x5840ee48a9872a))) (q (q (w 0x5860b2852509b2 0x13dc1e9881106c9 0x19e02c80669023 0xd9245bc4a50a61) (w 0x194432748b987a6 0x194640285308c9f 0x13ba402c63b0ca9 0x10b423348cf872e)) (q (w 0x21a416b48d788da 0x237629f88a890d3 0xe1a40cc8190c0d 0x1e6c1b348f987ea) (w 0x131c28549038542 0x204603d8810922b 0x246611d875504f5 0x175e2eb85fd0c2d))))) (q (q (q (q (w 0x79248dc6450c21 0xc9c25b491d819e 0x12bc25887d2923f 0x248e31d86229243) (w 0x122c22a8613097e 0x12fa492c429094a 0x129422949278ec2 0x24ae26384529253)) (q (w 0x24b61b488c90a25 0x10d2303c63b0c0d 0x201430947e78fce 0x194627b8650900b) (w 0x179230ac6270c29 0xfdc21145e59236 0xb0e161860e9237 0x11aa307c48b0a19))) (q (q (w 0xb2c21d492f856a 0x24c63f183688597 0xe02304c6270c11 0x11b42784933876a) (w 0x174e49185d2926b 0x11c1a082d7098a 0x9540be82829247 0x95249bc23904f6)) (q (w 0x24e613f8285035e 0x9540d480590319 0x24e411c827b126e 0x6361c887ce80b3) (w 0x8e011802503c9 0x1c9a012c0751239 0x129422a4239894a 0x24de01a8466923b)))) (q (q (q (w 0x24ee285877f0989 0x77249ec27500cd 0x2506224893f89ba 0x7824a1c34105ad) (w 0xbfc21244dd89ba 0x153e2a78000928b 0x9fa49dc4f71275 0x143a4a3c211048a)) (q (w 0x10a422a494987a6 0x14e02982d29297 0x170a4a6c48b1155 0x98613085c38b8a) (w 0xd04262494f8cb6 0x254e27a852492a3 0x19aa4aac19f0ce9 0x9541414957833e))) (q (q (w 0xc04649598172 0x201429b495b8016 0x184e31d861292bb 0x5424afc3df06f5) (w 0x22e24b0c23d046a 0x67c33249638106 0x259e21f852292cb 0x25a629184d50899)) (q (w 0x7124b5c2a10e95 0x121c28241c58196 0xb1614982c48a0b 0xd6a217c297085d) (w 0xa44158435b852a 0xace14882b28563 0x12da086c0c90219 0x120424f44b78906)))))) (q (q (q (q (q (w 0x128624084a0893f 0x3c207ac0c701e9 0x82c46940f1818e 0x247e241891e91a7) (w 0x40224bc479092d 0xa2c15c41018182 0x37605f80dc8573 0x37a215c47d0855)) (q (w 0x2fc07040df817e 0x58611f816081c3 0x24e211fc48110a9 0x67c4914855816a) (w 0x248623d89209247 0x1dd202cc0b500b1 0x15340004775817e 0x62a380008a9b))) (q (q (w 0x4f22a3c5930279 0x176c16c413d8b2a 0x16562ef82d88b27 0x10aa16cc5e105b1) (w 0x18bc269442b8c02 0x177e31884d28bb7 0x134a2f0c63709a5 0x18cc26946018c6a)) (q (w 0x176e32285da89a7 0x177a2b1c6270ac5 0x17f42b745df8c76 0x15e62e285788adf) (w 0x151a2b2c5c50ac9 0x18fc00045478c7a 0x4f631f813c8003 0x15f22c9c63f0b25)))) (q (q (q (w 0x18e42c1457d8c72 0x171631c85c88b07 0x15322e4c5f10b95 0x17c42ca454d8be2) (w 0xb8e17180148b2b 0x5214ac2950029 0x1c6c00a42918522 0xa1e14380148b97)) (q (w 0x52149c2930029 0xb7400a4297852e 0xba6174801485bb 0x522f8c6c70029) (w 0x1c1400a45fd8e22 0x18be37880148c4f 0x52318c71f0029 0x1c5400a46338e12))) (q (q (w 0x18de38680148c6b 0x5231cc6dd0029 0x4c17640158cd2 0x18ee35082ec8027) (w 0xbb2004c00905d9 0x1aec31d400f801e 0x10be066842e85db 0x172a31dc0cb11a5)) (q (w 0x1a7c14345cb8d72 0xa5e0668296850f 0x17c2215c0c50855 0x1ac42fe45f18d26) (w 0x189e35286268bfb 0x18c2317c69b0c5d 0x1aa431946318d7e 0x18d635a86348c67))))) (q (q (q (q (w 0x18e231bc6ad0c6d 0x197c00a46398d2e 0x15462398550802b 0x214231ec0d71011) (w 0x73c0e580d50376 0x181c3ea81c88c7f 0x143432686470ab6 0x149a322c0d70916)) (q (w 0x135c32fc49f02d6 0x1de41bd83810606 0x122c4a8466987be 0x129437346a18342) (w 0x197e32f85228d77 0x1b1e08e885b0989 0x1b760cf80430686 0x131c2d38609086d))) (q (q (w 0x122c06b86450392 0x1c161da84048de3 0x191632284cb0de1 0x772378c4a30a65) (w 0x245421b47098056 0x213a386c75f0eda 0xcfc16b4711869e 0x25ac38dc0490e2b)) (q (w 0x1ec3f6471f8e5a 0x20a41b547d5878e 0xf1c03d88098126 0x234e47882d69053) (w 0x794478c0cf0871 0xdac1b18075099a 0x24e60b4849e922b 0x24563ce875f1229)))) (q (q (q (w 0xe3a49cc3071271 0x200c0e5495187d2 0x1f6a401c7e10f3a 0x596295852702ca) (w 0x13ba2d2c5a5115d 0x5a407a47db8726 0x13640ee81df0056 0x5420b4c52b0a4e)) (q (w 0x11520d4c1af0352 0x6be21484a501fa 0xb623fec3eb0ff9 0x12f2457c337067a) (w 0x135c1c5496d891a 0x25c607e894a92df 0x10224b9c1ed0235 0x9924bac4c30a5e))) (q (q (w 0x2fc08b4977833a 0x15c431549798182 0x25ce2c8897292f7 0xa34144807b06cd) (w 0x17fc315897492fb 0x125a4bfc97312eb 0x153a30dc5950c36 0x153a4c0c09300fe)) (q (w 0xb624c1c981007e 0x102c20483c307da 0x1e4c2024985915e 0x261e1db83eb0ffa) (w 0xedc4c4c3eb0809 0x26361da87f49317 0xd924c7c307093d 0x17cc3ce877b0eba))))))))) (q (q (q (q (q (q (q (q (w 0x149a4c8c4050bea 0x262c4c249938a06 0x262e02b80b0930b 0x22bc4c4c3bb1311) (w 0x265e07e8456932b 0x26660438089050d 0x4724cdc24b0ddd 0x2241bd499d8092)) (q (w 0x24a62148928933f 0x2400780130c5d 0x47421984c49343 0x268e024833f05ae) (w 0xb5a4d2c4cb03dd 0x12f24d3c0490542 0xcf420549a98912 0x11ec25e49ab878e))) (q (q (w 0x10dc35749ad88f2 0x153a4d7c0bf018a 0x159a4d8c09300ee 0x122c21a49b38ef6) (w 0xa3c387871d136b 0xf1420549b78512 0x26ee27b860e9373 0x143a4dec72d0e4a)) (q (w 0x122c44449bf89f6 0x5c40b985329113 0xa3414483629383 0x27164c182d89387) (w 0x271e23f847b0a65 0x5c40b789a51381 0xa2c14488309393 0x273623e84369397)))) (q (q (q (w 0x273e06080bf0231 0x252a4e8c217137d 0x24a4e9c17302de 0x10d24eac03f00fe) (w 0xccc2ee49d78852 0x276e02489ce93b3 0x97a4eec4ff0a69 0x11e44e649df8422)) (q (w 0x242e485850c939b 0x17f24f0c01d0231 0x278e0048013001e 0xfe06c803f0239) (w 0x4724f2c5c30f8d 0x246241bc093106e 0xe3248cc23b0d7e 0x25cc13149e787d2))) (q (q (w 0x1bfc4d049738b86 0x279e15a89e69343 0x27a623c847d0869 0xf9a4f5c4ff0a65) (w 0x16624f6c37d0602 0x18ca0c8c191032e 0x1cdc0098009001e 0x102442382d693df)) (q (w 0x27c62e187d0908f 0x20d613188350235 0x97a4f9c22910c1 0x1e5c12f49f58b86) (w 0x27de1a783628f2f 0x234c152829d109d 0x15c447f49f98092 0x21d404948ff8bfe))))) (q (q (q (q (w 0x27ee03d899090eb 0xb4a4fec5fb0815 0xfb44fc49ff854a 0x3f408c49f987d6) (w 0x280e15088289403 0xe32502c8190869 0xc041594a07856a 0x14043837b06fa)) (q (w 0x282e17283e69413 0xb4a506c87504c5 0x16dc30c4a0f8532 0x22ac12f4a1183de) (w 0xfb41f585949157 0xfb41f585dc9427 0x285e1da8808942b 0xd9a4fdc3c713f5))) (q (q (w 0x1f242c34a198f3a 0x273c41184388f93 0x20c250dc0bf018a 0x1e1a50ec5e9101e) (w 0xccc4248409062e 0xa6c44e884f142a 0x15623c3c9870546 0xe4c1bc837d076a)) (q (w 0xe4c1bd455986a2 0xad41c54a1f86a2 0x288e1c983889443 0x15662ac8299108d) (w 0x268a512c33f108d 0x16fc2c588450c4a 0x1c94513c7c70b7a 0xd8444f4a29833a)))) (q (q (q (w 0x21142fd809305ae 0xcfc2de85c1103e 0x1f640ce8a290f8e 0x1bf4377898486c3) (w 0xcfc16b880f0bf2 0xb5c2ec85711302 0x1bbc379889b067e 0x1243ec83610d32)) (q (w 0x10244b985fe86c3 0xfa42ac4981833a 0xa844234985867e 0x260437c89850de6) (w 0x1241b083e9067e 0x225c0c4827a86c3 0x16605a885500b2 0x77244bc0491405))) (q (q (w 0xe3a4c0c0cb018e 0x77c16984df056a 0x202448a80750ba2 0x1d5c20449858542) (w 0x136c2334a038126 0x27e43b84a29871e 0x1ca435183cd09ee 0x27e6245833f0e06)) (q (w 0x27f2515c53b0e5a 0x1c92516c64b079a 0x15c44e24a2b9456 0x1c7c42385d907da) (w 0xf0c3a9871d067e 0x261450d83b7078a 0x18b238fc0490542 0xd7c215878703d2)))))) (q (q (q (q (q (w 0x17cc2b880931306 0xf14469840b0bfe 0x1c3c3a5833f09ee 0x12438f87470d5e) (w 0x102c3b7882a83d3 0x1d2c19f84f7078a 0x7a43b7c211112e 0x1f640f984511456)) (q (w 0x1e023c3c3610a76 0x129427b848b079a 0x1cb43938983867e 0x285429849858e4a) (w 0xa6c2f9889d0ef6 0xf14469840b0546 0x1d2c19f84a509ee 0x1c7c3a386af0e1e))) (q (q (w 0x1dbc0f4c04903d2 0x14ec3ec8787130a 0x1a0a38fc36103e6 0x18944d1895700b2) (w 0x17dc2fc8591108a 0x5a41da840b0bfe 0x1a9408789f90e5a 0x1f6c19f872b0e4a)) (q (w 0x28b4396476f83e6 0x1dbc108823b137a 0x1dbe0f987db067e 0x1d41c784df03bd) (w 0xad42ff85710126 0xed419f88f30816 0x12408781e902d2 0x13dc1e2886283d3)))) (q (q (q (w 0x8ec19f88970e96 0x1f6c3b781e90422 0x7a61b081f30e3e 0xfa4024833f0ab1) (w 0x20ac05087708ab3 0x1db427b848b0126 0x17fc2fa872d0ae2 0xcfc42384090542)) (q (w 0x23fc20440a18a76 0x1240508725067e 0x2892050c3e90ab2 0x6dc2ef45598542) (w 0xd7c2a781df0856 0x8442b8809300ea 0x218415185ff0bee 0x13dc1e288470812))) (q (q (w 0x1abc387874b067e 0x24e4292435f8ab2 0x1d40ef81e509b2 0x10142ff85710126) (w 0xd7c11d8169076a 0x11d4024876f08a2 0x7a41f480a109da 0x286087836103e6)) (q (w 0x7a61e2848b1101 0x1cac34180590cd5 0x1ed4132435f8d4a 0xbb21b0c2270926) (w 0xa5c14980cb111a 0x118c0c3890e8ab3 0x3f441a45df88ce 0x1e7c1b2471f8496))))) (q (q (q (q (w 0x1c240ef476f880a 0x1e1e07e89248e13 0x14123dac4f70f79 0x44425f43a5874a) (w 0x1ef631284371296 0x14c2415c3590529 0x28a430c4050f26 0x67451348818af2)) (q (w 0x225e05086f50e62 0x1e1a47fc6130b79 0x23fc1314787833a 0x23fe0ce824b035e) (w 0x13dc245833f0305 0x24e62fd889e8307 0x2844c2c1830e61 0x26f61e2875a9347))) (q (q (w 0xc344e2c5cd0571 0x17fc4f785711362 0x11441f183db11e6 0xe64024833f113e) (w 0x1a9c087840108ea 0x13b427783b50e0e 0x1ce429d823b02d2 0x28444b81f31346)) (q (w 0x125421a4169821e 0x160c0804495853a 0xad41c34583920e 0x268e18182b291e7) (w 0x114a4d8c2b90599 0xb32189c313061e 0x3724fcc28b0512 0xc9c162415b82b6)))) (q (q (q (w 0x13dc3c0445d88ba 0x176c3294a1b894a 0x129427b85a2944b 0x289e29c84ee8b47) (w 0x201e24584f7100d 0x24b2515c3df0701 0xda2496c4c7099a 0x10d4264860b0fde)) (q (w 0x27a496c92d0a26 0xcc49b4a2d8406 0x28be30a8928926f 0x1312518c53b09dd) (w 0xc941624a338686 0xd641c58a358712 0x129c15b8452946f 0x130c406840a894f))) (q (q (w 0x145644a85149473 0x2256231803108c9 0x28ee236842d088d 0xd441c54a3d8912) (w 0x11b42168894947f 0x290e23684ec9483 0x14c2522c53b0fb5 0x10a44da4a478956)) (q (w 0x1f363e684bc936b 0xde2524c4a5116e 0x122c3c04a4b8532 0x250e0228942949b) (w 0x14ca527c3df0a55 0x21fc1b34a51900a 0x2956214843694a7 0x295e06080c303dd))))))) (q (q (q (q (q (q (w 0x72a52cc42d09c1 0xeb41c44a5b8372 0x149c38e4a5d875e 0x156c3b382110446) (w 0x1c0c04083670bda 0xa24146839309ce 0xe9e1d383b114ba 0x1c0c1d8c0491051)) (q (w 0x297e1ca83930e16 0xeb41d782890712 0x124040805294c3 0xa3414583930e06) (w 0x14fc20f40538512 0xde4016837a94c7 0x1b14029838894cb 0xebc1d386ef03ee))) (q (q (w 0x297c52e43a7875a 0xe9c36d81f50d8a 0xf4c32143a78512 0x199a533c22914bf) (w 0xf402281330362 0xb1423880311052 0xe4c3858703071e 0xebc1728289072a)) (q (w 0x298436283a7075a 0x170c46c4a6994ba 0xdac01e85ed0266 0xc403d83c71052) (w 0x1c0c1c782c508e2 0xb941448a5d0726 0x1b141d383ad075e 0x29a4377824b14c2)))) (q (q (q (w 0x1c2c1ca8a5c874f 0xf144e143a7874e 0x266e531899a91b3 0x24122a2c07b0a89) (w 0x203c4e1c2890516 0x97445d853294c3 0x18b42dd86530c82 0xa340dc82230bb6)) (q (w 0x22ee12584f7051e 0x1c1a534c4a31481 0x14ec3eb43a7874e 0x1f8e3f181ca94d7) (w 0x1512536c2110f05 0xcc44fc4a6f8f3a 0x29ce21c870e94e3 0x29d60098009050d))) (q (q (w 0x2c2498c9310395 0x21f2058c4230646 0xd9a191c28f0512 0xa241468a778106) (w 0xa3c145899694f3 0x241fe8388932f 0xd4453283e30136 0xa1c38c87070726)) (q (w 0x135c516852694f7 0x14e41cb83df14ca 0x1e4412f4a7d850e 0xa34041822106d2) (w 0xec436247918512 0x1e4436d870903ea 0x27c1e382030496 0x40253fc6ef0512))))) (q (q (q (q (w 0x23f4404811308a6 0x14b409e85810102 0x13fc202821f1392 0x17d412f826310f6) (w 0x156c3fc877b0c5a 0x178c3ce85c30b6e 0xa3414583630bda 0xa3c14487170d3a)) (q (w 0x18b2296c1b90496 0x2726147828d09ea 0x1b1409784e50255 0x98c07b8113031e) (w 0x2724293824b1116 0x24c3b3803d0422 0x170c2db85710ab6 0x1f942f685e3019e))) (q (q (w 0xa24146808106ce 0x29fc14341138372 0x4ae1d38a7b0e06 0x1b123f2c3950e0d) (w 0x1b6c38481f51246 0x108c1a286670f22 0x1f941fc824b0512 0x1144044791876a)) (q (w 0x1e4405b866700f6 0xed41f084890012 0x26c10685270a4a 0x1c2c29c8a2d013e) (w 0x1c6453d87030256 0x1bbc14383a70512 0x4ac105809e8257 0x7cc384412b874e)))) (q (q (q (w 0x27242f183668417 0x6e4144828d0102 0x108a491c7030f23 0xe540da89c9868a) (w 0x9fc14081f70e0e 0xd741f280b907f2 0x127a53dc3070a76 0x29fe0fb84f308e6)) (q (w 0x734540c55b0c19 0xed414588f49507 0xc1c53f86c50a4e 0x23d629d85270a4a) (w 0x1c2c47a83930e0d 0x2453d870314fa 0x8242938525060e 0x50c0a48203041a))) (q (q (w 0x4ac29d809f0136 0x27e1d38719050e 0x4ae1c483250715 0x19fa104c1df0db5) (w 0x5fc3fb420d8132 0x1c6434f827f050a 0xf943ed87068fef 0xc1c3fb809d0172)) (q (w 0x1c1c029812a8fef 0x7cc0fb86db0d8a 0xc1c009820d0fee 0x1c6429d85270a4a) (w 0xff433f405380e2 0x1c0c296870a841b 0x8341c48a23072a 0x287c08987028fef)))))) (q (q (q (q (q (w 0x1fde3fb83b511eb 0x1494385843d112d 0x8341c484e7072a 0x1b6c0f181f50d8a) (w 0x10f637784e10fee 0xe24511839507c9 0x1c640098071041a 0x10f40ef86db11ea)) (q (w 0x1bbc037807100d6 0x1c3a106c7190026 0x1264381870b122e 0x149c2948a1f0a72) (w 0x151221ec06b0516 0x1c0c202879f8f3e 0xed41f083e30e16 0x139c10447f78512))) (q (q (w 0x14941f483890a5a 0xc1c3fb870b0e06 0x10f41da83e107c6 0x1bc038806b041a) (w 0x15d405142098dde 0x824383420d8396 0x16840e5405380a6 0x6e411080830c5a)) (q (w 0x10d2104c28f051a 0x1c3c29a843d8c9e 0xf8429584890932 0xe241f483f50026) (w 0x1c6429c8707072a 0x92c038828f0512 0x7d40ce86c48a5b 0x98c11086db03be)))) (q (q (q (w 0x14d432d85c304be 0x7d4362457587d2 0x20a436d804903be 0x15d451187030412) (w 0x1c2c12582890e0e 0x1bc038806b0a5a 0x14b60f981de8413 0x287a2bac3950f5d)) (q (w 0x1e4438187af87c6 0x1c641c483fd0026 0x1e441c989228f23 0x1b6c038809d0e0e) (w 0x140c10486ef0a5a 0x14c035806f09ea 0xa34041893080a7 0x29bc2dd406f8512))) (q (q (w 0x1c2c104c24b04be 0x1c0c144809d0aea 0xe2c19280130f5e 0x1c403587190712) (w 0x17b23c8c2030422 0x1ec2a283c71102 0xe541c9870b0e06 0x84404a82890f22)) (q (w 0xf1c03747918e0e 0x1ebc1fe80128fef 0x1c2c3fb87031446 0x1b6c0dc87070aea) (w 0x1e44377823b013a 0x1c402982110406 0xe9c38c809f00d6 0x8bc03c820c80a7))))) (q (q (q (q (w 0xc041be409d8372 0x287c1c989ec813f 0x27c1bd420386a2 0x8364f6837a813f) (w 0x1b6c4cc82030e0d 0x1c741e68095013a 0x265c36240958e16 0xe9c04a409d8e26)) (q (w 0x8a4377409580a6 0x84438e820b0407 0x1ac2968202874f 0x84436d83a7050e) (w 0x18b428781b70372 0x1c74147828d09ee 0xf143f7864b0bc6 0x1c0c38e870b11b2))) (q (q (w 0x1ee2035c053012a 0xa341f484f7144a 0x114a04ac1b9051e 0x12943bb8203900a) (w 0x26da1d3c28f0516 0x13dc1d38713126a 0x80c45b452d8e3a 0x13dc147828b094a)) (q (w 0x185c45a88308f23 0x18323fbc6c5132e 0x8a4296825f0b86 0x1c1a296c71d0496) (w 0x14b437748819152 0x14b63f288810a7e 0x1c4c44bc46d09d5 0x18443018997136e)))) (q (q (q (w 0x1b6c0dc85db0c5a 0x7dc29f81f30d8a 0x1c7427b828f051a 0x245e2e1826291eb) (w 0x11b4491c9b70c1a 0x1c72498c19d09d6 0x2102441c0531106 0x3dc44185bd0b16)) (q (w 0x196c29984a308ca 0x1394491842d13e2 0x7d4362819d1262 0x22ec1d386db0e26) (w 0x14b447a86ef0496 0x1c7427b806b0fca 0x229c362405380a6 0x1b6c32d81f50b86))) (q (q (w 0x1bbc12580950f72 0xfa438e87e511ea 0x2561fb867e80d7 0x6e4300452d8e0e) (w 0x180627b828f051a 0xc8e19180d71505 0x26da441c0b70845 0x1fe44cb871308da)) (q (w 0xb4c2e885cf0ebe 0x229e144828b0092 0x1c4c4db880b0c05 0x1b1423984710e1e) (w 0x146a453c28b114e 0xe241d6800b085e 0x1c64029839306a2 0x23ec04a870a875b)))))))) (q (q (q (q (q (q (q (w 0x1b144cb8617116a 0xa2c38983ad08e6 0xeb61c983510712 0xeb4217c2c10715) (w 0xeb602983510726 0x26e029800b0135 0x29842f483c71189 0xa3404d83f70e16)) (q (w 0xeb4381846d0e1e 0xe54050870a8137 0x6e404083228143 0x28638780a10db6) (w 0x14c160809b0719 0x11b423886c50142 0x28452e83ad0e06 0x1c0c238846d0d8a))) (q (q (w 0xaf41c6409b875a 0x106a15ec3e1001e 0xd5c38c82bd14e2 0x1c2c29c83950712) (w 0xa242a242bd9386 0x22d415e80950e16 0x265c30886170f3a 0x17a44be40958d8a)) (q (w 0x11cc387828b145e 0x1c0c04d8713012a 0x25602988a7075a 0xa343f88a770db5) (w 0x270c385409b8512 0x26c30b88b50a72 0x129422986110f3a 0xa2c3fb828f0516)))) (q (q (q (w 0xaf63ec87030512 0x1b6c37782230ecd 0xeb627687f103ee 0x77406780e914e5) (w 0x143c36d81b70422 0x139c27b86010c5a 0xa3c144828d075a 0x18242f6855b078a)) (q (w 0x1b143f7864b0bd2 0x23642f187f9132e 0x146e30086da875b 0x229e1ca83ad0e15) (w 0x1bba300c7ef0c01 0x18041b348f59176 0x1806144828d0102 0x1bbc27b824b074d))) (q (q (w 0x180436d81f31263 0xaf438e88a709e2 0x1e4215ec7d90e06 0x17a23c8c2bd07d2) (w 0x1c0c040836714c2 0xa341ca83930e16 0x257422948a78512 0x14ec37784a50496)) (q (w 0xa2c45384eb12fb 0x229e36d83e9051e 0x25f6147828b12f9 0x229c4be87f10fed) (w 0x1c741f482890516 0xaf604a82bd0f22 0x118c084832b096d 0x137436d479188ce))))) (q (q (q (q (w 0x139c03a8081019e 0x1d7c04d83670872 0x270c36285d10f3a 0xa341c987030142) (w 0xe2c387828f0512 0x10b426d82c10e16 0xe2429c806a8137 0x26c1ca84eb09e2)) (q (w 0x1e441c6406b89b6 0x1e4616083950137 0x1c7443882b10895 0x1e7408c88d9019e) (w 0x174405080490b22 0xe4c4fc87030bb2 0x1e44385833f0136 0x119c07b81070d8a))) (q (q (w 0xaf438982c100d6 0x14e0298003012a 0x1ae1c980a10e05 0x25621a87610979) (w 0xa2c0fb88fb0d89 0x7cc28d871c8137 0x92c49140a18a76 0x67449142bd833a)) (q (w 0x1c1a28dc4710d8a 0x18244db405380a6 0xb3448889b68fef 0x1c72453c2890516) (w 0x244629c853f1262 0x24c6001800b0115 0x1de4515843f09d5 0x18642db88248ef3)))) (q (q (q (w 0x12941d3845b0996 0x92c07e828f0516 0x25f626b838888b7 0x236a4a2c9450a55) (w 0x3c53a48db8b86 0x10b422549998e32 0xa343f183669387 0xfd44cc49ed8512)) (q (w 0x1e1437749f187e2 0x1c74117806e8f0b 0x148a037c3b507c2 0xbfc1bc8a2389ae) (w 0x23d438e4a2b85f6 0x106a47ac5390a7e 0x1bc3814a2f8a5a 0x6e447a8a2f07ba))) (q (q (w 0x66c0ce858280df 0x22ca2c1c7170d3a 0x1f643814717844e 0x8a4321870707a6) (w 0x14e429f871d0dde 0x8a44bb48b38a5a 0x7d40f986c50dde 0x17b42e187071152)) (q (w 0x1c0c38e807b06d2 0x106c1da83dd07c2 0x1bc36d852d1166 0x992037c289051a) (w 0x67408fc229023e 0x1c1c15d838c86d3 0xda438e83d91332 0x265c389841b076a)))))) (q (q (q (q (q (w 0x27c40f986ef0ff2 0x1e419148b38e0e 0x1c3c45986db0372 0x1bc4cb871308da) (w 0x24a438743238ff2 0x1b1423884730e26 0x1fe414584ef0646 0x116c377432389d6)) (q (w 0x1b6c0fa81f30d8a 0x16840fb87849167 0x1c1a3c2c1b90646 0x1bbc33f80b91236) (w 0x22cc3c286c508b6 0x6841a084c288b7 0x116e22d88808cff 0x1c4c23889cb0d89))) (q (q (w 0xc8c2e784eb08b6 0x116e4f887068647 0xe9a3c2c16b0941 0x146a1d3c71d09ee) (w 0xd5c1c4451b88da 0x177c15d89991103 0x1b1415e842d0f22 0x1c4c28d84f103ea)) (q (w 0x23d436d824b074e 0x14fc377845b0e0e 0x1be03783230a72 0x26da15ec8810e0d) (w 0x265c07b871311ae 0x16443af87f90236 0xb442ec85d10b9e 0xc74333819f008e)))) (q (q (q (w 0xa241458999068a 0x1bc15e85070662 0x235c462870e857b 0x46c4cb80f70e26) (w 0x173c2c8879d0ff2 0x11c16885d90ba2 0xd1418e8667033e 0xf7c1ec87031332)) (q (w 0xa24146828b076a 0x135432f43238662 0x3dc38988d708d6 0x16443fc811b132e) (w 0x11c16885d90b9e 0xc8418e8667033e 0xa241458999068a 0x1c1a28dc5390662))) (q (q (w 0x146c28083b306ae 0x1c7403780530646 0x197a029c45b057a 0xaf645d871d07b2) (w 0x13d428087f709a5 0x6e42758473057a 0x7d40fb86db0dde 0x14c362828f051a)) (q (w 0x11c427842bd89de 0xe9c0fa87130647 0x106447a899b0db6 0xaf41d3c539082e) (w 0x14c362806f08b6 0x105e40585ce857b 0xa24145804505a2 0x11c438984730e1e))))) (q (q (q (q (w 0xe9c269c4eb08b7 0x266418f83450cce 0x1b140378331057a 0x22d44fc405380a6) (w 0x114c1d3c617057b 0x146e252828f0516 0x21142de47f78e26 0x11c13282d11017)) (q (w 0x116c37786c5033a 0x84451384eb04e2 0x107c144828b0a56 0x265c51d871288b7) (w 0x173c3af87f9136e 0xa2c02382d10ba2 0x116c26986c50512 0xbec17e83310a5a))) (q (q (w 0x14c1a3866705fe 0x28ec491445b80de 0x266c0d089110e26 0x14fc20c84130dde) (w 0xd1c333845b0a72 0x14c17e82fb05fe 0x1c2a029c7e500de 0x265a037c05302d2)) (q (w 0x11b438983a7874e 0x14c385833f00de 0x1c2c19f83a680df 0xaf430543a780a6) (w 0x1c4c236870f10fa 0xa2403786db074e 0x14c385833f051e 0xa2c20b89f880df)))) (q (q (q (w 0x1c3c029870b067e 0x1b14238871308e6 0x674261406f80de 0x290437784a3057b) (w 0x265c36d871303e6 0x1e743fc862914f2 0x1ac2e885cf116a 0x1c2c19f828b11f6)) (q (w 0x44c38e406b80a6 0x27b43f68223076a 0x1b6c37781b90102 0x1ac36287f103ee) (w 0x13b42758703067e 0xa240378707114a 0x272035c0530e16 0x1fe44db847308da))) (q (q (w 0x27e42e885cf0ebe 0x14c442806a80df 0x28445a809a813b 0x1b1204dc0530e16) (w 0x23ec216803d0aa2 0x203c38986db059e 0x229c2f483ad0c02 0x204c278870311b2)) (q (w 0x1bc04e86ef0136 0x1c2c14487190516 0x141c383806b00a6 0x1be029870b067e) (w 0x132c0ca85831049 0x92c29989eb0986 0xa2425c84348137 0x290438789e5051e))))))) (q (q (q (q (q (w 0x22d4314809b0946 0x17642db85cf0ef6 0x1c4c4fc85d10ebe 0x14c385833f0a36) (w 0x1bc38e853b0dde 0xb40f2405380d6 0x112443882b10a42 0x7d407488130896)) (q (w 0x1be3ca853680d7 0x290204dc1f309d9 0xf7c1bc409d8de2 0x26604c820e8143) (w 0x189a089c3770895 0x1cac00780090026 0xe24160882a841f 0x60425b428b871a))) (q (q (w 0x3a40df81dc859f 0xeb60d287c4874f 0x104e17b839d05b1 0x105e12782510fa5) (w 0x1dca20cc39709d5 0x3c222dc3c509ee 0x13dc43044d3805e 0x16dc2f6452d878a)) (q (w 0x1806116850e8b07 0x13dc333c3cd13e5 0x1c3e46d865a8de3 0x1aba3b9c4a50d65) (w 0x1f1605f84730eb6 0x26ba161c2c308a9 0x67424589791046 0x11c423686910d5e)))) (q (q (q (w 0x26bc40c850a8fcb 0x1aca411c6af0916 0xa8421c482b923a 0x231a43ec0c5017e) (w 0x1fe448e48858f3a 0x22ce114850c914f 0x1f0246cc0430125 0x25e23e0c0c30182)) (q (w 0x30441248db833a 0x137c0f048f58186 0x248e45486a69223 0x161c3b480c31049) (w 0x2fc06080490232 0x1a640f9892292f3 0x248a4cbc53912f2 0x14e44cb869103ea))) (q (q (w 0x21f445386029247 0x11cc23886af0d66 0x1a9c3ed84ed0d46 0x265e0fa80c50182) (w 0x13b40f989790d31 0x4924ccc9970d22 0x229c359499b81da 0x5a44e7846d0b0e)) (q (w 0x31406088a78092 0x265c34889230d56 0x236c34849979332 0x163429d81f50d32) (w 0x1a6246dc9970b66 0x30c46d882503e6 0x185448e48db8182 0x30c06088250b66))))) (q (q (q (q (w 0x247629d8699018a 0x266612585b314ad 0x21f444f83c30c35 0x1a4423888130d46) (w 0xcfc26184bd033a 0x14dc3fe83ed0d4e 0x16d42db85fb0cb6 0x26643048625104a)) (q (w 0x1a7409c80c30182 0x248c35585070d6e 0x265c29d86990496 0x12e412587c08273) (w 0x265c29d8699135e 0x1aac09c84a31482 0x16dc52b41399246 0x1a6412581390c1a))) (q (q (w 0x247435989970a76 0x115209cc99711b6 0x216c26144b992ba 0x7d44bc86908d3b) (w 0x14ca35bc1f30d32 0x209412587c18b62 0x1af406180c109ee 0xc0c158485b8272)) (q (w 0x1adc2a084ee91b7 0x227a48ec4010272 0x24741c986a3078a 0x17ec09c86bd04ae) (w 0x30406188250b6a 0x13c43f28772923b 0x216c48e86ab072a 0x1dce35b81390d7a)))) (q (w 0x11523e2c3c50f89 0x229c34847e58ff2 0x1af406280c10f8a 0xad44a847c58272) (w 0x17ec1a688fb0806 0x16242c785db116a 0x3140618049139e 0x5db867e)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,216058464321540),(4,1053962173398220933),(7,1053962173398220935),(9,1053962173398220947),(10,657604719426961424),(17,846777897163235461),(18,846777897162416149),(24,127006949040225),(31,1333121018260430853),(41,67),(44,633896029395834130855070261393),(47,1531277205324840980),(49,436899746758688776),(51,62870636662092569238446216),(53,636377653311096785368593637545),(55,495449291633590334),(57,1711436585126035516),(71,230901804417072),(74,4058770140507771895876),(76,75564874335441879278280851),(77,140753059193013),(78,14094352929730289475646),(79,972894631594926228),(80,9335065929974743187652),(87,8389402689),(88,633893310382795283698187239583),(94,22079512584),(110,10773132750418941878276),(111,10773348923201055662084),(112,10773348927599370608644),(120,810742502202318980),(121,1387155418031472676),(122,1026915284316102788),(128,1324114368627277863),(133,153935184723973),(134,126455515504774),(137,70126147164367078200475797),(143,68725651284016),(146,9335097462319832473764),(149,118761685926095),(156,16980025379),(158,14499618255385133416482),(173,10773389459995748507652),(176,9445872477612233072813),(177,10920927384338228887560),(178,633901773306272447823716139170),(180,125356473065513),(193,8389435489),(198,123709958054101),(200,122105418783587037975224354),(212,8633945523490613641361),(215,196819494412329),(226,102266662445202),(234,176478126571600),(244,15385147562959034818628),(257,1724939137335443526),(258,8560320698775009263749),(260,436895897663053884),(261,869298094323679365),(262,76170591758970140204089492),(263,981901280825409620),(284,126458065182804),(287,76171071437359852419358856),(298,8633945526239057166495),(304,1950094376940568624),(317,8633945525140149616802),(323,80273342496835),(325,8523395679932774629508),(328,887298196832829572),(329,896305396087570564),(330,950348591616016516),(331,124804368744580),(344,116561924366468),(345,125358017388676),(348,179227241070663),(350,1657385141381111849),(353,1337629569381580838),(354,126457663250566),(357,13134568224771730079753),(359,16040706225),(364,15053020595190753755202),(366,923326993851793540),(369,932334193106534532),(372,986377388634980484),(374,119860593524899),(389,35737685082150),(393,1612345298024800335),(401,127008090030249),(429,981902380739747986),(431,77379074744119415330734096),(432,563000535318659117),(436,68725651284009),(466,138555311235258),(467,8449455565305607004329),(470,8633945523490613698722),(472,53332018757673),(515,1724931989905834064),(521,123314455468334038047637570),(523,262470492037476332793527369762),(524,140753059455189),(533,1837524729771876418),(535,1040450275608510599),(542,1724938037689598020),(557,563009333559541845),(558,131407277514886),(559,2548009),(560,124258908332187),(586,1603350193599430733),(587,13429788191944442740780),(590,1711436586065240109),(591,130307430383788),(592,138554371571884),(595,196819494387791),(603,16040706222),(604,4058747620860099018790),(605,101716705206406),(617,887308094182588581),(622,1022418282630906004),(642,138555311210682),(648,1927609368179417180),(650,4612172460519632535612),(653,6912868419),(662,563010433071169621),(673,213859441065988),(674,186923486978116),(675,14352044302795457003554),(676,138552827191349),(677,138551351550127),(678,222655534088196),(679,224854557343748),(680,76170960743396705706516616),(681,23689592840),(682,129208187265208),(683,193520556818517),(684,626461136084909589234153734276),(685,3547445),(686,8389361729),(689,3481873),(690,3547409),(693,4612235516962065334352),(695,3514649),(696,3547417),(698,123709488251039),(699,3514653),(700,3547421),(702,3252517),(705,2793783),(709,3449129),(710,3481897),(712,3547433),(713,14499618272979467206722),(714,14942340130748496445506),(715,68726255525982),(716,14905446625006743552034),(717,15089914065743839068194),(721,563009333962194992),(722,4612100396326377136148),(725,187472437223460),(726,8560320698774472663204),(728,3137847),(731,3547447),(737,3547457),(738,3252551),(740,3318087),(741,80273342496875),(745,3023177),(746,20871020552),(747,2941257),(749,7932649444182134693923),(750,14610298737421724516418),(751,8560329705973257404550),(752,1945622115810689074),(754,2941269),(755,1044961022799618212),(757,21475369001),(760,756685010740740136),(765,3514721),(766,1026900988382969956),(768,14020088513049064284205),(770,990910679572709445),(771,3449189),(772,3481957),(775,1711436586065633340),(777,3449191),(778,3481959),(781,2515288693821595319438654726225964),(786,3481969),(787,954843394345042004),(790,1860053722890649650),(791,864771401797632064),(792,1134987379439861884),(793,117657543164036),(794,1035908187637710950),(795,1008886589873487968),(796,810728206269186100),(797,12081062043),(798,107605761626495690282967060),(799,51177427936563469212387987541813641236),(801,68725651284028),(802,563005482785480745),(807,3137893),(808,563010432869728304),(815,9445872513899271258316),(819,563017030140936257),(820,77380587534781988810170516),(824,227055459901478),(831,202317522018321),(832,86871217586308),(846,163284859355184),(848,1657393389127606289),(859,12416622627),(861,126455917699124),(867,3984857034282483613704),(878,486442088821719057),(888,68725987065921),(898,193528878342238),(900,846777897163571333),(902,15385147566807594008612),(903,210564865859646),(904,262468981064678267941168627716),(906,180326417072136),(907,1711436586065338413),(909,180326417072169),(911,463906498968625160),(939,2892057),(940,114860497212369227316109380),(941,563005484933226532),(942,210013029818430),(943,3416421),(944,3023205),(945,1661854653530554376),(946,1387155418501259314),(947,169330495422517),(948,3383607),(949,153937332576297),(950,3416445),(951,3579091739247865643028),(952,37783433354953239219109968),(953,118209647222819),(954,6287809450645927053861654672744452),(955,210014909030462),(956,633901773121827542679561085076),(957,3383679),(958,3137917),(959,3121521),(960,4612235518062315143248),(961,169328817643570),(962,138554371571901),(963,563006585048670249),(964,141304223498304),(965,141295566454848),(966,1134995625105686592),(967,1612349146651205702),(968,8560329705975069728903),(969,3137889),(970,210562987049040),(971,549490835948290108),(972,3121461),(973,1603336998251692068),(974,3416405),(975,194070312558660),(976,2892097),(977,2398355985748044693524),(978,1391648023146627120),(979,210015110414430),(980,11363433067675541118981),(981,3449173),(982,25692699239112873404039188),(983,1139528917520588948),(984,187473242849360),(985,210015110414398),(986,563006582632726576),(987,210014908956737),(988,210015110283329),(989,3137857),(990,8620910554218544978298013603348521),(991,35738154844198),(992,170982246301758),(993,15385147558010427047996),(994,1049438225489895459),(995,21475369008),(996,163281637883942),(997,169328347742228),(998,210563859578960),(999,122060287959253),(1000,175930249584688),(1001,2150158270771006118241827568320546),(1002,53332018856004),(1003,9445872513898734166197),(1004,14899929301),(1005,140751918506168),(1006,210013633888318),(1007,28186255408),(1008,3416373),(1009,1535760461839351828),(1010,1860047126156558374),(1011,1535786853340037188),(1012,30528992889958886600376340),(1013,495447640419844144),(1014,3579082728199984545812),(1015,3514709),(1016,140753059094697),(1017,1044936279962443912),(1018,1153060607593250925),(1019,15435694147),(1020,3383655),(1021,2941285),(1022,210013231210558),(1023,210013029646387),(1024,9335052421375286984858),(1025,15384967400829514850324),(1026,3137895),(1027,563010433339342896),(1028,414377899525832712),(1029,2695489),(1030,3023201),(1031,3481929),(1032,68725181661244),(1033,127557778972856),(1034,68725986730034),(1035,8389402677),(1036,3121509),(1037,21475369020),(1038,53332622753860),(1039,3449113),(1040,138555311251631),(1041,1026889442705244195),(1042,170428664791078),(1043,35737483739174),(1044,53332018757640),(1045,1612415117012811811),(1046,26391030841364),(1047,3121473),(1048,180324605132841),(1049,2531625),(1050,2398355979150169522184),(1051,216195324518236168),(1052,67707742001203571661725838),(1053,1387154318989631508),(1054,8523404687681584226503),(1055,12544222866021097775172),(1056,162730942472230),(1057,972894631594852445),(1058,3449161),(1059,436900846270709768),(1060,436900846270726152),(1061,549490835746865190),(1062,231452566929416),(1063,32039854985043497655222276),(1064,32038969451239472898523140),(1065,76170960756909156876255428),(1066,633896029395852146902847185041),(1067,42706581388693543860147165085721600169),(1068,9335106447525834768546),(1070,3984857034282483630116),(1071,37783433354953239219011661),(1072,549499634189058140),(1073,4612235510914415722556),(1074,623992510520599813130888511621),(1075,169328817643556),(1076,187472101801992),(1077,8191327261708562890804),(1078,193520556744784),(1079,1612349146651058246),(1080,9335097462319832735908),(1081,141304157175905),(1082,21542109192),(1083,117661570228358),(1084,170430946590758),(1085,170428463489062),(1086,195719848435747),(1087,1603340847750471748),(1088,122060489294039),(1089,77379554490087314971418769),(1090,229254953140309),(1091,6510256136),(1092,208915598712924),(1093,170428664815654),(1094,1139534965237235890),(1095,1531277205324841013),(1096,13134568224770857803817),(1097,23623114846),(1098,1071984270166999137),(1099,140752992379096),(1100,194068164886588),(1101,1026926273861558336),(1102,218257487577092),(1103,23623114844),(1104,27918082140),(1105,25569271900),(1106,140753059373269),(1108,140752589611192),(1109,4612235516959917588540),(1110,4612235516959917572144),(1111,15053020599039849799746),(1112,1026919676791791668),(1113,1711436586065690689),(1114,3514697),(1115,210014909030494),(1116,1531292598487629844),(1117,68723973562421),(1118,180325276237865),(1119,29058301960),(1120,68727664812085),(1121,1531279404817883156),(1122,1531279404817883218),(1123,186923755470933),(1124,3121493),(1125,37783433354950489835864084),(1126,563000536660975669),(1127,140752589594808),(1128,1711436586065633372),(1129,436899746759081992),(1130,1333157301674344456),(1131,127008962560166),(1132,153934379515921),(1133,130306356584580),(1134,123709488111800),(1135,18790916104),(1136,27649646686),(1137,194069171585092),(1138,238718270457413640),(1139,238048428572710),(1140,1477236208819634246),(1141,70730683680981960566825122),(1142,18790645765),(1143,18791604244),(1144,1603372183831986244),(1145,999917878962176071),(1146,20804280355),(1147,436895898468384788),(1148,8302007728900404797638),(1149,180326417088553),(1150,169330495365156),(1151,56631627358249),(1152,436899747094626324),(1153,13135613059885548470292),(1154,180326417088580),(1155,14610298719827390726178),(1156,15200680126069894455316),(1157,114861087508179586625601596),(1158,2531609),(1159,95668787273862),(1160,950360688592978068),(1161,109413085282471),(1162,1032498819066746063026261762116),(1163,238048629997616),(1164,869298644079460476),(1165,77379554463065167451390111),(1167,16040648878),(1168,274853821881965740856030101538),(1170,563006585048530982),(1171,196270208417840),(1172,196819494412358),(1173,1612356293946564678),(1174,7707625167042179892444456842395668),(1175,1071983720075149383),(1176,12080816263),(1177,972894630654935133),(1178,127008962707640),(1179,1044962122310688903),(1180,28790497372),(1181,563009333223882800),(1182,5213094309532466471032427897823368),(1183,1022420481855627428),(1184,71335183677941003649982628),(1185,22012264465),(1186,633901772974231069891986161824),(1187,9445602261633180622909),(1188,1711436586065502268),(1189,1612349146651205670),(1190,1445724208050774076),(1191,1724914395572043824),(1192,118211594469471),(1193,1153060608666992763),(1194,1134986279256465449),(1195,954842291477291049),(1196,5192876282482411811793592086970527),(1197,14228299911),(1199,9335065929974743187604),(1200,9335106449725394895010),(1201,1531292598487629877),(1202,864770297587703849),(1203,77380587633865579531305157),(1204,77380587570812985120686244),(1205,1135032458745126981),(1206,1657385142790520909),(1207,138003206561990),(1208,1612349146651205673),(1209,1950094376000888840),(1210,1945608370707226672),(1211,175926223011881),(1213,3023129),(1214,138003609223383),(1215,3579028672907680489480),(1216,103366442524835),(1217,68726389776481),(1218,125358687887457),(1219,53332421550142),(1220,23623114843),(1221,8191210140627843031175),(1222,1153060605445120093),(1223,130307430523052),(1224,3579091739247865479188),(1225,1153060607593251003),(1226,15054128489496455028802),(1229,9335097462319832539309),(1230,162730942472228),(1231,8117540287063797440645),(1232,981897982156210240),(1233,130307430326404),(1234,170432557203494),(1235,1477236208819634217),(1236,202326045212752),(1237,193520556744781),(1238,24696938576),(1239,195728371449891),(1240,12102532341912451006532),(1241,3137817),(1242,1603350193733673028),(1244,1585335794821406800),(1245,208915598712892),(1246,563005485268770852),(1247,1711436584052031547),(1248,210014908588079),(1249,1044962122512498852),(1250,224307217809479),(1251,25636462654),(1252,77379554490087314904318097),(1254,195720251220004),(1255,162730472661000),(1256,1711436584052072507),(1257,1612345298225864751),(1258,153937332477957),(1259,1603340847884836932),(1260,119687567288490562035482690),(1261,19864559651),(1262,210013029646395),(1263,175934544551998),(1264,10920657160112907026437),(1265,8634103167071704154212),(1266,29058670640),(1267,118761684983879),(1268,195720251220036),(1269,210014103388219),(1271,119861130412236),(1274,238048629997628),(1275,1531274456948449348),(1277,53332622876734),(1278,235851754471504),(1279,1477236207812411397),(1280,1333122117302255624),(1281,436900846270316552),(1282,1715930838434857028),(1283,122060287959111),(1284,8412688192243150266515),(1285,1135030266232430796),(1286,292768063860932616),(1287,180333127974920),(1288,197366498344998),(1289,14942340134597927993410),(1290,14610298741271156064322),(1291,995342251456626696),(1292,1878047779361161236),(1293,563009333962178640),(1294,187471430713385),(1295,120960709206164),(1296,118761685925959),(1297,1153060608667254995),(1298,1724945734069534770),(1299,139103322177720),(1300,8560329703775375245478),(1301,77380587498748243787522253),(1302,119859452272786),(1304,139102718009528),(1305,1657384043010195473),(1306,8486475169637500248198),(1307,1035946675980624006),(1308,495449291499372592),(1309,129757876101316),(1310,127008962543725),(1311,118761685950662),(1312,130857387728993),(1313,140752992379064),(1314,1139528917520490680),(1315,210014908956751),(1316,549498535080083536),(1317,990910679573217349),(1318,4612235518061845381200),(1319,9445872506202488479932),(1320,197370525368382),(1321,107606942218116409841975316),(1322,1603340847884836900),(1324,1126026915805282482),(1325,169328817643540),(1327,68725181521980),(1329,8302034753247350628512),(1330,990910679573217413),(1331,8389304385),(1332,127008961847393),(1333,1139548159443738805),(1334,169337474687026),(1344,2924853)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2687961,get4 s2687961 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2687961 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x142c10884891281 0x1a4407488a30a1e 0x1f143ad86af0bb6 0x2fc1c986a3078a) (w 0x4e435e84f70d6e 0x129416189ce8bb7 0x11b434886b30092 0xb0e06280c108e6)) (q (w 0x1d6e09c83cd0d79 0x208a3e2c3e9116d 0x1af427b875b0586 0x1adc2ed84f10272) (w 0x4e446e86aa8273 0x4e635b87730d32 0x1a9a161c58d13b5 0x122c4d741398272))) (q (q (w 0xc9c43b45db8d5e 0x7323adc4650d6f 0x11cc2ed477380f2 0x4e43b986948bb7) (w 0x1fd2411c0bf0186 0x21f435747f58422 0xb0e16185a690b7 0x1092033c1a700cd)) (q (w 0x25d4131431f863e 0x229e161882290fb 0x1a5406180c10615 0x204c0fb86990272) (w 0x30e45386910d4e 0x2841da889f0d55 0x10e435e829906f2 0x185c3af85fb0bb6)))) (q (q (q (w 0x1acc25284550c22 0x30c23984710d5e 0x2fc06088a70d22 0x1a9c1c98351018a) (w 0x16843b488f4817f 0x1a8c239885a8187 0x28ec415430b817e 0x1abc040836b0532)) (q (w 0xf1428584890916 0x14fc35e86ab09ee 0x7dc18584ed0a76 0x2fc35180c50182) (w 0x16843fc81390d2a 0x16a43f785a70c12 0x30c34c855b0c9a 0x2fc1618690817f))) (q (q (w 0xbc15840bf9046 0x30e1f089448183 0x3162ad82110391 0x9fa09cca0708ad) (w 0xa3c21542c38422 0xc2e17e8a2a851f 0x28da209c4790825 0x11e430d442b8016)) (q (w 0x186e16d8a0a8bb7 0x1aa1b0c19b06c1 0xd54504406b88e6 0xedc1e182d88d23) (w 0x2fc03b854c8d2b 0x5c40fd88508d33 0x156c43d81170392 0x3f40dc85b70b22))))) (q (q (q (q (w 0x5540e446a3817e 0x16442ad86a3022e 0x45a351c0fd0372 0x3f44e9817b0f92) (w 0x7c2a646a792e2 0x1f843af81cd0872 0x10a402981b90b12 0x1a8a00fc0bf01ae)) (q (w 0x14c0dc855b0f52 0x183416484388d47 0x7c08c82c98d46 0x10a407e84570b32) (w 0x11ec06b81b90d4e 0xb2200fc0bf12e2 0x115c08c897108f6 0x732164c42901fa))) (q (q (w 0x21a41b1445781b6 0x1a9e181852a8d47 0x1aae0e68a810871 0x7ba357c4730259) (w 0x11520fec1fb03fa 0x5cc0b886b390f2 0xbc22182b28d7b 0xcfc24585148887)) (q (w 0x1ea63a489e28a2b 0x122c44f870d0be9 0x208e24684348f93 0x382415c94d04c9) (w 0x4c00a485b82a6 0x19ce339800f0012 0x291a18fc31f083d 0xe4405048798992)))) (q (q (q (w 0x130c0ab85da914f 0x1e5445b45db897a 0xbd424787d291eb 0xbd605f8439086e) (w 0x22130c2610c99 0x101248ec347068a 0x2482491c40905e6 0x2fc31f4921817e)) (q (w 0x150e05f85428c7f 0x1c42000c0bf0001 0x2fc2a74711817e 0x227605f889c8a9f) (w 0x16622a6c0bf0a99 0x2fc2cd4599817e 0x241e05f89068b37 0x4f22a3c0bf0a8d))) (q (q (w 0x2fc3e9413d817e 0x64605f81908fa7 0x2142427c0bf109d 0x2fc20b4851817e) (w 0x15342c28100817f 0x161604087a2882f 0x15fa4a0c9f50cb5 0x253606f89458a9a)) (q (w 0x130a4aec395144d 0x3c31b4975867e 0x25e63a080130012 0x12c412887c110f5) (w 0xc0435347c181fe 0x1a9e06b81cc8603 0xe32475c0c911d5 0x25324cbc28b058a)))))) (q (q (q (q (q (w 0x760e481cb003a 0x266608382c108cd 0x213a3b2c2210ec9 0x35c4de49af8536) (w 0x272e2c58654936f 0x129407e8533022e 0xac422649cf89ee 0x290c3a789cf019e)) (q (w 0x274e242848105c2 0x232a497c0f7125d 0x1cda465c2a107a6 0x232c39589db8fb6) (w 0x13dc245826d04d6 0x120424385250eaa 0xb841758a430f52 0x79403a826d05ce))) (q (q (w 0x25e2465c26b04ce 0xe4c1ca872b137a 0xc487846b10ee 0x120c0a280cf01ea) (w 0xbac3d484850296 0x25e207ac2e705c2 0xb841ca89bd82d2 0x232a4f1c2eb05ce)) (q (w 0x13bc238875501ea 0x121c04d85251486 0x99c136826b0902 0x14944db875481eb) (w 0x22543d484710daa 0xb8424184871482 0x121424082eb05ce 0x27b61ca87369197)))) (q (q (q (w 0x232e46589f18e82 0x122c02480d70d8d 0x1ea423886d5067e 0x290c27689790eaa) (w 0x232c39588cf0a4a 0xb9c1708487031e 0x9b4135848105d6 0x13bc07a86eb04ce)) (q (w 0x149207ac26d04d6 0x1122363c481090e 0xb8422380c18182 0x2102465c4850902) (w 0x121424188bd125e 0x27ce07b8464925f 0x21da4fcc33f0805 0x35c08e4a09806a))) (q (q (w 0x119401c84629417 0x28be24284831457 0x25d251bc0fd10f5 0x13dc3bb4a47894a) (w 0x201a52ec77b14af 0x9140c78a61894a 0x1b1c3aa80f50e9e 0x13b2537c26d04ce)) (q (w 0x9b41358a7188e6 0x274a539ca6f0e92 0x6dc4f7820b0fb6 0x1da451b81ef0dd6) (w 0xb8407e88410b0e 0x1d5412282eb05ce 0x1d2453986d50d8e 0x99c07a874f14de))))) (q (q (q (q (w 0x3d60c7826b04da 0x63c07e88410da9 0x291c4bc420b8daa 0x82c2c8862b0a7e) (w 0xbac17382e1031e 0x99e40988ca8417 0xb0a135c625148d 0x1db4346850f016a)) (q (w 0x1cac1e289750c42 0x13dc07a818f13b6 0xb0e24987d284db 0x93c18a83eb067a) (w 0x116429884c3097e 0x1fe43bd862b146e 0x21042c385910ed2 0x7cc37580fd0f82))) (q (q (w 0x1c6423b818f04da 0x1b540a58145036a 0x9b627b84a50416 0x1dec22c89e70a61) (w 0x3f442085870ff2 0x1d0439b84a5072a 0x1b540c784f704da 0x22a43ed83e484db)) (q (w 0x1b1c291826f13de 0xb84243826d0eaa 0x82c24082eb05ce 0x9b629d86c68417) (w 0x52c3aa89190d8d 0x24660fb820a9197 0xf944e9c8a90e6d 0x148c4ed82eb05c2)))) (q (q (q (w 0x121c3aa853b13b7 0x1f4a523c9190902 0x10dc0ac81fb073a 0x183c25381750a16) (w 0x10a4492848b092a 0x29be27b871908ee 0x29ce23982670e6d 0x14cc5398a6f0f51)) (q (w 0x1d7c3b687f90ef6 0x194426186210c3e 0xbac17382e10682 0x19cc0c784f7094a) (w 0xb8417582e70362 0x82e1058a471232 0x1caa328c4bb09e5 0x10ec1da80750c0a))) (q (q (w 0x1d7c386863d11fa 0x122c08e85890fc2 0x9b4375875501ae 0x9be0c7826f03e6) (w 0x188c2c88845125d 0xcfc302c4c50c56 0x122c277853f12f2 0x63c1378a310eaa)) (q (w 0xb84175846d0f52 0x11c436a804905ce 0x1d02137c20b0e9e 0x84419f827f0176) (w 0x13dc245860f098a 0x16243b680f5031e 0x72207ac5910c56 0x35c0dc811d1066))))))) (q (q (q (q (q (q (w 0x232c13686eb0422 0x278c39b426d8eaa 0x3d408e80d70dd6 0x9bc27484e304da) (w 0x1ea436a81b50092 0x5140c7846d08e2 0xbac17382e10296 0x194207ac20b0e9e)) (q (w 0x21dc3a0853f072a 0x11942318a2f112a 0x1214173848301ea 0x12fa07ac20b0e9e) (w 0x121c29141b58916 0x134c223420b8902 0x12040a2826d8892 0x28bc487426f890a))) (q (q (w 0xbae188884e85c3 0x3d40a581450365 0x120c44a84710367 0x21da188c741090a) (w 0x48c27884d3872a 0x11c42328a2f08c6 0x6cc24282e70906 0xd4445341238622)) (q (w 0xc461a88a6485cf 0x57421b465187be 0x9ac2df467382b2 0x48c3a7818f04c6) (w 0x1d0407a86ff0496 0x87c2cd426b93da 0x82c3aa47a98426 0x1f8422b88508417)))) (q (q (q (w 0x16ec109821f01fe 0x11dc1318585104e 0x48c3a7818f0e32 0x2040dc80f50dfe) (w 0x7d422486eb0e92 0x121424084f1024e 0x1d043828a1e824f 0x15d41f481c500da)) (q (w 0x1a341a887d909c2 0x9742e085fb0e6e 0x53c24386eb0442 0x1bfc125818f090a) (w 0x7d42aa470581ea 0x92c093872b0e0a 0x49e07a826b0dfe 0x92c135c0491069))) (q (q (w 0x49c0d9455581fa 0x85c11387d2824f 0xed41e2820a8e0b 0x229e2be89068417) (w 0x245e4ba89170c55 0x29843aa895d0e82 0x11cc3a48129031e 0x6cc25280f50dfe)) (q (w 0x92c091874f024e 0x3d639b80f50dfe 0x48e24284810891 0x1d3c093c2e108c9) (w 0x73c2d087f9035e 0x1b543a4807901ae 0x232c0fb86eb04de 0x84424184850296))))) (q (q (q (q (w 0x13aa094c7550d8e 0x227c3a08737072a 0x84412f85c10bf6 0x120429183b50d8e) (w 0x4a437f824b090e 0x1fec00f41298eaa 0x49a00fc0d714aa 0x49e242814b0906)) (q (w 0x1914116821b003d 0x9bc3a4801f8916 0x1bac36a81270e9e 0x1cda0a5c1f303ee) (w 0x92c2c2872b114a 0x7d437582230372 0x6ce094814b0dfe 0x48a135c19d04d5))) (q (q (w 0x24944e78749019e 0x49c0ce874f01fa 0x1bfc12581b30daa 0x4a627681290296) (w 0x99c19f8a4d0e91 0x22543a784a509ee 0x1cac1e284850906 0x1d5429f87411026)) (q (w 0x6ce39b81290a76 0x4a429d814b0ea9 0x66c3e9414b8366 0xb8615087d48367) (w 0x1cac133833f0e92 0x14e43a087371026 0x48c0b442678252 0x1d040fa81d10daa)))) (q (q (q (w 0x1cdc1a884e10a72 0x4a41338485090e 0x232e03c87a28ff7 0x138411081b70496) (w 0x1fec375848706a2 0x121439b814b0dfe 0x1b5407e826a8ff7 0x1d0444a874f03ea)) (q (w 0x99c24284830a72 0x52c37f81290496 0xd943ce88a09233 0x26441f48389069a) (w 0x1e8c1088529076a 0x246437580810372 0x1bfc24084870496 0x1cac13384e70296))) (q (q (w 0x4a429c87410ff6 0x28dc00e42678e6e 0x88c38b860f0372 0x196c2ad85b709ee) (w 0x92c52b86530eda 0x119407b888a8e2f 0x4a23fdc4850906 0x27c4133814b10e6)) (q (w 0x674530412989e2 0x49c36a824b0e9e 0x1d540a586ff03ea 0x1d3a439c12904ce) (w 0x16dc3fd88a18e2e 0x1bac111860f0c9a 0x52c37f871910e6 0x1fee133875509ee)))))) (q (q (q (q (q (w 0x92c3a7819d139d 0x1bfc0fa81270daa 0x4a413387550296 0x1fec3a48123019e) (w 0x48423288a0824f 0x48c09386eb04de 0x1d5409487fb0e92 0x120c0a586ff04ce)) (q (w 0x276a091c719090a 0x14ec093c4870902 0x1b5421881688253 0x19120a5c12308e2) (w 0x52c3758267845e 0x1d5409184710daa 0xcfc50d414b8252 0x1152241c48b04df))) (q (q (w 0x1d7c3098a550222 0xfa43ec872a8223 0xcfc2418a49078a 0x1fee24584f70e9e) (w 0x19243fc86070f79 0x1ef621486410c8e 0x1d540a587fb0e6d 0x14fc4e9414b8252)) (q (w 0x22720a5c14b0e82 0x14b44698a150546 0x1294024871908ee 0x1fee19f8a1b0922) (w 0x1cdc1c9872b0416 0x11cc36a81290eaa 0x13bc091846d0e9e 0x1d02105c14b0e92)))) (q (q (q (w 0x1162105c20b13a6 0x184c439c0fd1442 0x1f641f488b70caa 0x138c23986d506a2) (w 0x82c252873709ee 0x52c3a4846d0e9e 0x228609181290eaa 0xf1423987fb0da9)) (q (w 0x2284395846d0e9e 0x1d54105853f0e82 0x48c0a587490252 0x12fc12c87768253) (w 0x1db430f86570c1e 0x122c30887f90c2a 0x10f20a5c4f7094a 0x92c3958a570542))) (q (q (w 0x1d5424587370fb6 0x10a409486ff024e 0x11c43a784730e92 0x13e43e941278246) (w 0x96612585368417 0x10f620485f30ef6 0xa8427cc33f0fa9 0xfa43ec872b0ff7)) (q (w 0x12942398749087a 0x4a437f8737067e 0x1d3c09385390e82 0x49e09186d508e2) (w 0x189421a82c70979 0x295c32986570ebe 0x122c0a589290496 0x10a425281270eaa))))) (q (q (q (q (w 0x11c4239874f0e92 0x4a437f81230daa 0x11d42458604824f 0x21f221ec10f0862) (w 0x18162c685910b7e 0x10c406b81690dd5 0x12419f8605023a 0x174c4ba487d833a)) (q (w 0x1d3c14c84a505ae 0x21f43a4846d089a 0x124302811d019e 0x67409184850902) (w 0xcfc09486ff024e 0x123c24687d2890b 0x166401f854c8c0b 0x201c2de84ad0b16))) (q (q (w 0x85c113824b04c6 0x1d5427b882b9056 0x1c6423b873712ba 0x1d0409486ff033a) (w 0x21f63a48127090a 0x25743aa824b0f69 0x4a437f819d0e6e 0x1d3c09384850e82)) (q (w 0x49e091887d08da 0x2312094c87504c9 0x24a2242c50b1192 0xcec262414b8296) (w 0x1d414c89328f6b 0x122c0e688910e1a 0x1c363af87e101ae 0x99439588850b75)))) (q (q (q (w 0x148c10883b507be 0x139424084870d8e 0x16a243ec123024e 0x8441da81c91272) (w 0x120424386c70a46 0x35c0dc812309ca 0x7cc37581f70daa 0xc5c15c4885824e)) (q (w 0x174431082d5097a 0x64c2cc870d0b92 0x10f410d822d0e56 0x1d5432289b70916) (w 0x11dc024833f110a 0x7dc36a812309d2 0x49c0f986eb0372 0x186406286c6887b))) (q (q (w 0x139400f81af0eaa 0x1b5406b81b90246 0x49c0f986eb03ee 0x16a43f788c6803f) (w 0xed41ef81c90e56 0x121c36385230422 0x6e409184e50902 0x1bac0fb86d501ae)) (q (w 0x1d52062c12703e6 0x10f43a080c504ce 0x1bac0fb86d5003e 0x227a00fc12703e6) (w 0xed403c80c58aa6 0x139424084870a46 0x1b5402481f30dd6 0x6be091812703ee)))))))) (q (q (q (q (q (q (q (w 0x99e51b85b114ad 0x6e40d788150ea9 0x6be09381f30dd6 0x1fbc439834d06c9) (w 0x16842d487370ff2 0xf7c39580790ece 0x1b1c2918211076a 0x13a42728481090e)) (q (w 0x1bac0fb86d50246 0x10f6252812703e6 0x1cac1da80810b49 0x1cdc1fb87d914c6) (w 0x1a3405c82810422 0x10f43aa8267048a 0x11b43a781af0e82 0x1bac36a801f0e92))) (q (q (w 0x139407a81f303ee 0x7e091812709d2 0x53c0a281f50481 0x49c27286c7003e) (w 0x24e42e040f58246 0xed4363821104ca 0x139424384810a46 0x1b540ce8123024e)) (q (w 0x51600f86ff01ea 0x6740a2887d0e81 0x7c37f80f50daa 0x11b42aa874e828b) (w 0x1b540ce81450e92 0x7c37f812301ea 0x1d3c38b86ea81eb 0x48c38c847103ea)))) (q (q (q (w 0x1d5400f86ff024e 0x984307412781ea 0x11b44158748828b 0x13dc091871908ee) (w 0x1b540ce80f50eaa 0x48e00f86ff024e 0x3f452b89cb1081 0x295a0a7c19d0496)) (q (w 0x53c3a741af929e 0x1d5409386d50246 0x7e00f86ff01ea 0xd9a07ac0370589) (w 0x10444e41238542 0x10e40ad8434824f 0x9860de81ee82b7 0x99e1f684af0a61))) (q (q (w 0xa0604082a11005 0x10f615083bd13ed 0x11de06981970239 0xfba240c24713d5) (w 0xb5a243c5930bde 0x93c4f544af8092 0x154e0ce825c89cb 0x155627d821b0a19)) (q (w 0x22da2d8c2110a55 0x55c25e45c989ee 0x4f42c0468d8986 0xf3444f41018202) (w 0x93412385988b03 0x1b5649587768d8f 0x22dc375c4c708a9 0x265420446ff894a))))) (q (q (q (q (w 0x5d40bd84548e1b 0x5ee0ae84c482eb 0x1e6a38cc2a11229 0x8a44a4472b8542) (w 0x1d06021811c8e6f 0x14ca27dc4fb0a19 0x216c08d47498496 0x20409141198232)) (q (w 0x8ec29e82848e9f 0x6600c89e08eab 0x1e6e18783170979 0x1dd240ac24f13b9) (w 0x1dd606b81b901a2 0x241a01dc0570075 0x1f2a02bc1990326 0x5e402a47cb81aa))) (q (q (w 0x34411581ce82f3 0x216e07e84589057 0x54243ec49b01e1 0x7c12a4151803e) (w 0x219600f886484ab 0x214a2a8c01f0aa1 0x7c13d4853803e 0x215600f885484f7)) (q (w 0x2582442c01f12b1 0x7c42c4891803e 0x2600f800890b3 0x6a20b2c01f02c9) (w 0x7c00741a9803e 0x4e00f8012801f 0xeb202cc01f00b1 0x7c48e43ad803e)))) (q (q (q (w 0x7e00f88ea9143 0x1312475c0090c71 0x4c3184919833a 0x4c00788ea923b) (w 0x2400985f091d7 0x24be23789c2924b 0x2476004800f1239 0x24ce109821f0b31)) (q (w 0x10ea49cc0810dc5 0x3a4497443b8916 0x253e0b3852a925f 0x2532492c00f1249) (w 0x130a010c021043e 0x6ac12a494d8952 0x8d41d6888492b3 0xa8c4d74885847a))) (q (q (w 0x264603f854e92c3 0x119a4cac15901bd 0x26be238875b8eb6 0x28e24dbc91f08c9) (w 0x282409949c38686 0x17962f289289397 0x1b9a4e7c47109d9 0x274e45b853114d2)) (q (w 0x183a072c0e50249 0x129449549db8efe 0x24fc09281509257 0x4d40be8859074e) (w 0x297432041318262 0xe9e46d844882fb 0x18aa2f2c5e506cd 0x128c23249dd8b86)))))) (q (q (q (q (q (w 0x1fcc09849e18a66 0x21c4158413181d2 0x252c0f38a568fe7 0x23be2b888ee83cf) (w 0x112c224802d11b5 0x6f451289ea805b 0x38c0a848db89fe 0x278e0ef81e5037e)) (q (w 0x27b625480ff08a9 0x26ba161c4910585 0x1f9c1b14937926e 0x1fbc26385108fcf) (w 0x144624583630fce 0x290451d84a31351 0x27c60bb85329353 0x214a4fbc19504c5))) (q (q (w 0x11cc3f84a098562 0x1f9e15087e6944b 0x28be1ec83e111d5 0x992523c5d111d1) (w 0x252a3d0c40b0f42 0xd6c52c494b94a2 0xf3c1de87d2949b 0x29a623984f094bb)) (q (w 0x28f2288c2a10a21 0x97a51ec4bd0532 0x11c42794a6f90ea 0x29d640287dc94e7) (w 0x54253bc1a104c5 0x3ca0d3c1ad034e 0x8604081cb0042 0x17920d6c87708d5)))) (q (q (q (w 0x203420445e58542 0x256413f480d897a 0x221605c8885050a 0x5923bac0d50ee9) (w 0x290c39d417f82fe 0xc7421049598e7a 0x58412a4421864a 0x177a0b0c75504fe)) (q (w 0xa244b046b78d6e 0x73c3fa863c8eab 0x59e0b380f08c7b 0x1fd6223887d0895) (w 0x1bfa43ec65b0dfd 0x119a37fc7f90ef6 0x26543b34961936e 0x24340e7499591fa))) (q (q (w 0x2c61fc80b094f3 0x1efc12f87bb0ffd 0xc07847ff8496 0x14c4123892094f7) (w 0x249c52a4a7d8a6a 0x29560248a02924f 0x197a53fc0030d6d 0x295217fc52305fe)) (q (w 0x1fcc3fa465f867e 0x1fd23f9c007018e 0x295600187f58562 0x492094c0490251) (w 0x9724a7c49b129e 0x654499425d93ba 0x72606881c89503 0x1c603883af06b5))))) (q (q (q (q (w 0x6e412587a50395 0x16c0c581ac875f 0xe44328405b80ba 0x62e146871080bb) (w 0xb0a0d6c98113c5 0x11e4302428d88f2 0x16e0c2805a8587 0x236a0c2c0ff0d79)) (q (w 0x35c1644605849e 0xbd64e682f48593 0x2212328c539119d 0x133c47346bd8a7a) (w 0x12943ee84b90cb6 0x1c4650c85ba8973 0x1f4a3d2c0d50399 0x75453b488589fa))) (q (q (w 0xb0c21a41d58686 0x236e3758776919f 0x239e0cd81950b35 0x5424e6c8590359) (w 0x23924c9c8591326 0x278e02488e581ae 0x35c3f0875f0c79 0x286629c84188c7b)) (q (w 0x2492507c2b5141d 0xe0253bc3db07c6 0xabc1028a838056 0x97c5408262950b) (w 0xf841074a818d8e 0x5fc1424a8787b2 0x14ec4e7417f84fe 0x66c363427f83ee)))) (q (q (q (w 0x10b407582049513 0x85411285989517 0x97c5448264844b 0x86411585989513) (w 0x2a3e17d82b2951b 0x2a0454481371265 0xee025803a826f 0x992025c9b711ad)) (q (w 0x54e10f81cf02a6 0xeba0e7c1f7139d 0x27821d7c21f0336 0xa424dbc4d509ea) (w 0xaac176800f0026 0x67c42049cf855e 0xf6c1f188ea93c3 0x10244c489d89503))) (q (q (w 0x3e443d49239246 0x2a3654689d984a2 0x28201dc2b50075 0xd4c1bc4a918566) (w 0x18541644a9387b6 0x29c2164c5b30b1a 0x22c1bf4a9583ee 0x4c004800f052a)) (q (w 0xdfe24c89cf05da 0x13ba53cca790125 0xa9421c4a9783e6 0x299454840d981b2) (w 0x9c4212443987be 0x2a6629382ff1523 0xde41858a910601 0xf7c54c84d70872))))))) (q (q (q (q (q (q (w 0xc2e26b80a08603 0x22452785271346 0x2a461ef843983b2 0x1de61cb83df0ef1) (w 0x259e28089671525 0x293c293843f0615 0x288c050430b87be 0x2861ef89cf06fe)) (q (w 0xc2e1cb830b1431 0xdfe19c83cb0815 0x1bfa21fc1950449 0x260434b46ff81fa) (w 0x92612489f69303 0x16544fbca89044a 0x288e1128a889433 0x24ce2ca89331511))) (q (q (w 0x1a9a527c37f1431 0x1044ff4a8980ea 0x1d060cf874093ff 0x23b634c88ed0a99) (w 0x4ba222c44503c5 0x151c2ce41818302 0x167654886688a8f 0x1c5448c84330239)) (q (w 0x203c2c6833f033a 0xa743e944338c4a 0x7a615081e89523 0x1fa2549c33f1359) (w 0x35c15086ab09a2 0x27a615089e88fd3 0x1ca254cc53f09dd 0xcfc47a4a9b878e)))) (q (q (q (w 0x2a7e41d8364953b 0x116a550c6250bb5 0x1f444e445b8916 0x27604e86e69547) (w 0x142552c0f910a1 0xf3428a405185f2 0x1824152843a85f3 0x2a8c35385a7113a)) (q (w 0x1914116821b120e 0x14560dc80d713b2 0x191612880ff1295 0x244e232891308c5) (w 0xf4c0e587990a25 0x258a289c22f0106 0x1eb23f1c0830fc6 0xd2a4a5c0d50546))) (q (q (w 0x2dc20d82df05ca 0x1a121a5c3d9083e 0x1b921a5c34b1102 0x13824b1c8b114a6) (w 0x20b2551c0cb019a 0x9c42934aa7833e 0x174045895e9553 0x1aa435283510722)) (q (w 0x1d7c4eb495f8022 0x2ab624c852a9557 0x21fa557c2a113ad 0x1d7c29583670912) (w 0x18f44b1487f8f3a 0xb1231ec79d0ebe 0xb9a4b1c31d001e 0x3c00982ed0522))))) (q (q (q (q (w 0xb9e1a388a1041e 0xd2a4e4c3f51391 0x25bc291434b87e2 0xfb425585369563) (w 0x24c00d836a9567 0x1e742ff857100fe 0x9c0974ab58bea 0x118a097c0eb0896)) (q (w 0x195255bc42d08da 0x12942d186530222 0x44624584290b92 0xe041be83a307cd) (w 0x140c11a80988747 0x273c1ee83788133 0x72611681c887cf 0x168e07784dd0409))) (q (q (w 0x45c17981590fa5 0xf543e94117898a 0xb6208bc1170332 0x6c0c542f38772) (w 0x2ae6049836b06ca 0x51255dc4df070d 0x125a55ec24b09ee 0x25b224bc59b0c3a)) (q (w 0x11b4225461d867a 0x8fe013823e92db 0x6b60f8827b0359 0x48a55fc1690d95) (w 0x119a3f4c7e9099a 0x1aa2560c0c9019a 0x13ec1054ac392ba 0x2b160ce85f08417)))) (q (q (q (w 0x1d6a025c46d0095 0x1d6e06680c9001a 0x2af2563c3470839 0xadc1664ac9833a) (w 0x126422643138626 0x2b361ab82ec9597 0x13341a781750fa5 0x23ca567c6b90d3e)) (q (w 0x8ec4c048f387d2 0x31c2f34ad18d2e 0x25cc31545e7819a 0x25ce024819d057a) (w 0x2b4e25388051565 0x293e2fc87fd149d 0x1ae434f85bf0cae 0x11cc2244ad58496))) (q (q (w 0x27ac16186b115af 0x1a7c06680c70ffa 0x260256cc489094a 0xe74499869703ea) (w 0x227c204821105ee 0x19642e185fb04be 0x189425e8ad90cb6 0x92c35c869f15aa)) (q (w 0xcfc25289730d26 0x2b4c26388f49267 0x65449983ed12e7 0xcfc12584a5122e) (w 0x11242f384a09267 0x202e40582628bcf 0x1562569c19d11f6 0x156623582bb159a)))))) (q (q (q (q (q (w 0x128c25286b50c66 0x32400680070022 0x442ac46b5819a 0x334064800d000e) (w 0x2b1656289168ab3 0x4400389330c69 0x2b4c2f84933801a 0x11942358471056a)) (q (w 0x32400680070022 0x11c45624acd819a 0x2b1600680070022 0x128c562891f1581) (w 0x92c0a38933159a 0x31c0a085e69267 0x151c0d145e7819a 0xa6438d85f08a8f))) (q (q (w 0x1ac42f3844d08e6 0x211403984890916 0x100c2fa85f70eda 0x260435f8211079a) (w 0x4434b81f315a2 0x334063800d000e 0x1c6e499869b067e 0x179c23685c90c69)) (q (w 0x3400380110d7e 0x235c37f86349583 0x1c00888fb056a 0x1a4a562c0c9001a) (w 0x14ec5628acd952a 0x17dc3bd88451582 0x1a6c19f84030be6 0x287c3134ac19266)))) (q (q (q (w 0x18cc1da808b078e 0x71c0068011000e 0x1a92560cac10e36 0x2b042fe833f05c2) (w 0x2b1600680070022 0x440e3808b143d 0x22c1be4ad3800e 0x234435f83e30566)) (q (w 0xed420185f50eda 0xd4455184f515a6 0x18cc19f8ac50726 0x2b042fe871b038e) (w 0x1c6e00680070022 0x1c00887d90c65 0x2b0638d83e9001a 0x17f23f4c0810fd1))) (q (q (w 0x4400386a505c2 0x2b16560833f001a 0x2b3629d80491599 0x1d6614d84910eb1) (w 0x179c02484730d25 0x2b14499869b159a 0x21143aa82d68d27 0x126435a84bd0c46)) (q (w 0x334063844d0912 0x2b04352833f0d72 0xfb41f58ac50d26 0xa64414469b8e36) (w 0x1a6c3498ac10d4a 0x1afc2448a1a8d37 0x3400380110c6a 0x5540fe8ace8d6b))))) (q (q (q (q (w 0x1fe425381ef1082 0x13342db85910f86 0x17642e885cf09a2 0xac438a86a305de) (w 0x3f435a844d0532 0x11cc23685f10c6a 0x1a6c35f85e7078a 0x2b043528ac50d26)) (q (w 0x31c00680070022 0x2b42349c33f019a 0x20da34dc1c703e6 0x6e43b946a3833a) (w 0x14fc45486328d6b 0x3400386930d5a 0x16ac3f4471b8022 0x8bc43345ab81ae))) (q (q (w 0x1a7c28a477381ae 0x1dcc2d087690d72 0x14fc27483010d7e 0x16ac31386930d5a) (w 0x7cc31c81f70be2 0x4400385fd0e36 0x1ab429f8419001a 0x17c42d586270d26)) (q (w 0x1c6c0f9863903ee 0x3400880070bfa 0x1f641f885048833 0x257c1a88aa3029a) (w 0xd7431987db03e6 0x1c34986ad0a7e 0x148a28ac011001a 0xbb44b7849907c2)))) (q (q (q (w 0xd2c00683f5058a 0x1c6e554841e85db 0x21423b9c0b91235 0x20ac3e1c1fb030a) (w 0x1fe451b88410ece 0x178c2db85910ab6 0x252c1da83650bda 0xe2426b834d0e36)) (q (w 0x6e427480fd05da 0x18e43f986330be2 0x2b0c34d807b03ee 0x14fc35c869f019a) (w 0x106431a86930d5a 0x1a94008800d000e 0x7243e142ed8a2a 0x1fe451b88410ece))) (q (q (w 0x178c2db85910ab6 0x3f435c869f0bda 0xd344a588b90372 0x11cc2f886bf0712) (w 0x6e41ca82ed0bce 0x22a40f986390102 0x106434986ad0a7e 0x4431a85150d4a)) (q (w 0x1a02176c00d000e 0x1a4c35682ed07ee 0x1aa4008800d000e 0x1d6c15d84d285db) (w 0xbb423688d7112e 0x324006853f0832 0x2582176c6930d5a 0x10660a380cd0192))))))))) (q (q (q (q (q (q (q (q (w 0x18ba274c2fd083d 0x3400380110452 0x67412584f7028a 0x1c00882ed0c5e) (w 0x202c4184145801a 0x44317819d0542 0x22a28ac00d000e 0x145431387af0b3a)) (q (w 0x2b0c29c85590496 0xad422e81450d7e 0x11c42f882ed0c5e 0xe5402585fd0832) (w 0x3340a386930d5a 0x3400380110192 0x10661fa838c828b 0x11ac1ca8147096e))) (q (q (w 0x1ab40a280c9019a 0x90c4c040c98d26 0x1aa2066c14d0282 0x1e1c2f840c98192) (w 0x32431a80cd03ea 0x1c00882ed0c5e 0x3360e386bf001a 0x129427b89db097d)) (q (w 0x1a7c38b41418916 0xbb431780c90c6a 0x18e400680070022 0x1c00886bf019a) (w 0x53c2f840cd801a 0x33435885e708e6 0x18d4176862f0d7e 0x3400380110192)))) (q (q (q (w 0x1de40ec830a819b 0x5161cb85390b3a 0x1c008808b0ef1 0x33456181450a72) (w 0x19a20a3c6930d5a 0x5140a3808b8116 0x14e456180070022 0x1a4c3568397019a)) (q (w 0x6e41108584828b 0x1a94176862f0496 0x1c0068639028a 0xfdc09c41478022) (w 0x1fe40f78677099e 0x84412d85b90ed2 0x3f40ce808d03c6 0x51c0fa85f10496))) (q (q (w 0x2b0c0a28633072a 0x18bc0648635019a 0x1c065801105da 0x1a4c35680c7001a) (w 0x461eb841e800f 0x18d2063c42110ed 0xe3a064c0f708d6 0x1c065c2950526)) (q (w 0x4e6248850a819b 0x29240a2c2c70869 0x17f424589290852 0x3220a3c4f708e6) (w 0x1fac33887dd0946 0x1dec0038293052e 0x254412582630b72 0x1c14a8293033a))))) (q (q (q (q (w 0xa5414989508193 0x11c4231414d800e 0x14dc3ee84a30c6a 0x7660038293052e) (w 0xe2c1ca889312f1 0x5340ec86590bf6 0xba412580c90be2 0xa5416e82e30526)) (q (w 0xf3c3ac40c9800e 0x76625387d2829b 0x12da121c07b1571 0x96e2338463030e) (w 0xe4c1be87e11511 0x16ac0b186270b12 0x58e0dc85f10092 0x58a176c39306f9))) (q (q (w 0xa54148847103da 0xa4c12d846d0bfa 0x58e00382e3052e 0x7cc2f888dd1379) (w 0x11b40b1863908e2 0x268414b829304b6 0xba417182dd0192 0x7cc46e4163800e)) (q (w 0xb8c06489a10617 0x108600382dd05d2 0x1f6c2fe82e10c4d 0x16400a834314e2) (w 0x3244d081f10d02 0xb74171842112f2 0x25fa0f8c00705d2 0x54024833f033e)))) (q (q (q (w 0x3244d081f300b2 0xb74171842112f2 0x7c42f8800705d2 0x21cc2f840158d02) (w 0x19543af8613028e 0x13c41f488b70ca6 0x1c14a8293070e 0x13dc0b18635094a)) (q (w 0x214c24185fc828f 0x18c41e6814709c6 0xa4414b81f30a76 0x58c31a80c91342) (w 0xb74171842112f2 0x5600a800705d2 0x17c20a3c3c50905 0x149424f8a950dfe))) (q (q (w 0x13840e28143046a 0x18c429d88b709ea 0xa5414b83e90b92 0x58c31a80c91342) (w 0xb7417482e3002a 0xa4c1c7877b000e 0x23820a1c007052a 0x23744bc80cd07d2)) (q (w 0xb8c06489a103ee 0x50c00382dd05d2 0x16dc30a887c819b 0x3cc31341f18b66) (w 0x172c1c587750726 0x7c2143c1b9050e 0x3f414380cb07d2 0x50c2d080cd0be2)))))) (q (q (q (q (q (w 0x18d414a8293049e 0x1c00a863902c6 0x32e4fd8626802b 0xa5414983950715) (w 0xa4c1c540cd800e 0x32a0a1c007052a 0x25e400a81430726 0xba416e82e3019a)) (q (w 0xa541498951000e 0xe441bc4015800e 0x3360f98a988197 0xb74171801513dd) (w 0x291a00ac00705d2 0x1f9a0a1c33f03d2 0x13020b1c4c9098e 0xa1e24588d10efe))) (q (q (w 0x25da0b1c1630a15 0xa4e1148073105e 0x79404f844306f9 0xa5e11787e2852b) (w 0xb761cb87790cd1 0x1e743af872b06c5 0x10864768a2285d3 0x102a221c3cd0f91)) (q (w 0x2a0a22ec3390792 0xfec4404483805e 0xbc01582ec893f 0x4fc25b402b86a2) (w 0xe8419289ce805f 0xbb61a8828b0716 0xc96231832b070d 0x1306193832b0719)))) (q (q (q (w 0x23e2271c0491401 0x29c03445158576 0x86c55240a780ca 0x11c4215808a8ab3) (w 0x1740fc8539114a 0x22e29e830080bb 0xfc4440405d80ba 0x10ae216896c8603)) (q (w 0x16761aa808706f5 0x92c2e5c1b91195 0x284c2cc45e78452 0x194c3b688b28be3) (w 0x92c0d745fd8916 0x5044a38a60835f 0x9140be850c8c4f 0x63c14282830422))) (q (q (w 0x5f627b848b0c4e 0x189e1a3834511d5 0x1b9a317ca5112e1 0x502318c11b01fa) (w 0x133424241418452 0x23443238607086a 0x13dc2fe87b8890b 0x85c1138a5c8bfb)) (q (w 0x6744038abd0956 0x269431746358496 0x25c430c85b701fa 0x18e61f487d88c5f) (w 0x19a619f86e100de 0x19a233bc1f71461 0x1b6412584510d76 0x1b8437683930cee))))) (q (q (q (q (w 0x1f4c14d83628d03 0x1dec3bb89eb0992 0x6542fa85f30f3a 0x261c51c840b0336) (w 0xcfc252806f07da 0x1ba436d83c70d27 0x1a6e12586810dbe 0x14ec54a88b109f1)) (q (w 0x1a0436f869b0db2 0x26a445846818dda 0x1e7431285450532 0xf1c44f85f50bf2) (w 0x1a6e19f86810dce 0x1bb41bc812b1501 0x293a34fc3510726 0x173c40785c30ef6))) (q (q (w 0xe2c15a82cd0bb2 0x19a4255869f0532 0x1b7c1c983510496 0x1b6437486db0d36) (w 0x1bb434086e704fe 0x138a2e7c33f0dc2 0x12444346698b1a 0x1a6e2e786c10d03)) (q (w 0x1f641f48a211091 0x1a7e1a88049067e 0x173c36086b18726 0x173e34d86df0dc2) (w 0x1a6e2db86130d65 0x7e4359c0b90cf5 0x1bfe03d8a168d73 0x1764ae839500b9)))) (q (q (q (w 0x1cae131815504bd 0xd3403d82b50bc9 0xe541fb8575071a 0x1bb402e86df0cf6) (w 0x1b8421885cf0dc6 0xd4409580a08bcb 0xfdc33d40a18696 0x1ae45178a630eb3)) (q (w 0x14e4275847312ba 0x1b9437083950dda 0x1de62e786e30bca 0x2724331807b154d) (w 0x1b0407e86b90ef2 0x13ac23980a10dbe 0x1b94370839512ba 0x173c37185390bca))) (q (q (w 0x13ac23981f90dda 0x1b94370839512ba 0x173c37185390bca 0x16c44bb40a18dda) (w 0x15bc31e85c10912 0x1bfc03d80930ad2 0x12436f88b10dca 0x1d6420f45b18d82)) (q (w 0x1b7c45886ff0d66 0x1b04024889700ba 0x14e41ca84eb08e2 0x1b8c05086e70dc2) (w 0x1b622f2c6ed0b9e 0x17423885e50b62 0x1b841ca889709d6 0x1b8c29c80a10dce))))))) (q (q (q (q (q (q (w 0x189a050c6ed0b9e 0x16c620f842507e2 0x67427b82291159 0x284372848b0db2) (w 0x1254105860e8b9f 0x1fe43af876d094e 0x10a424585b90b76 0x5040cd81951036)) (q (w 0x1b0423886e70452 0x28437486db0b9e 0x231a0a0c6e50db2 0x1ec1e9892d1192) (w 0x229436f88b10452 0x284372848b0282 0x220c33141418db2 0xaf433f83f70662))) (q (q (w 0x1f442df86250cf6 0x11cc36086bb033a 0x2840a0889709d6 0x15d433d41418db2) (w 0x2841e986df06a2 0x164444b86308417 0x130c143862b0dca 0x189a143c0a109ee)) (q (w 0x198c05d84230602 0x12429f8287033e 0x108c05d8662850f 0x189a2e7c3310682) (w 0x1b7c2d8842307ae 0x1eac33188c70176 0x234449d8647033e 0x1aec44b86e50916)))) (q (q (q (w 0x1b0405084f7050e 0xa1e29f85cf03ee 0x29ca2d8c5d31231 0x1d6414345cf83ee) (w 0x1b841ca88dd0416 0x3d619480f48417 0x1fe430381450f1d 0x51621486410c8e)) (q (w 0x11242258303047d 0x1dec4e9423f81d6 0x116c20186e50be6 0xcfc05084f7078a) (w 0x23444e986e4850f 0x17d42f9876d0ef6 0x23ec2eb84588607 0x28427b83028ba7))) (q (q (w 0xf34050430393f2 0x179646880a08baf 0x1e0409f848904d9 0x128c19384b7067e) (w 0x11b42168a410bbe 0x1a5c1f4828b0006 0x7dc37085d70606 0x20c2303c0a109ee)) (q (w 0x2312313c2b51162 0x21143138387069a 0x1b942f286470f56 0xfa431c86df0c0e) (w 0x1b0437085d70606 0x179605084f703ee 0x14cc32d869b0ca9 0x18940cc84be8c0f))))) (q (q (q (q (w 0x142c19e8649017e 0x93c128828d1436 0x1b9c07e86bb0c0e 0xc0c1f583ed0bca) (w 0x1b6c0fb86c10bae 0xcf605084f70dd2 0xfac1f6828d04dd 0x181c128824f0db6)) (q (w 0x3f418180a109ee 0x62a137c0a1079a 0x1aec13740d981b2 0x210c468426f88a2) (w 0x16bc370876d06a2 0x2fc3e981bd03de 0xa6445880d30dbe 0x1b6c2458435086e))) (q (q (w 0x28424a84f70dd2 0x7f408b44378dca 0x188432488d10c1e 0x1d7c30485b70b22) (w 0x1ba436d84370c1a 0x284372848b09ee 0x66442e41178956 0x217c05f40d381a6)) (q (w 0xc420fec4f70a5e 0xa2c46886df076a 0x16bc370876d03d2 0x7f442581ef07d2) (w 0x1ba436d8117099e 0x12ac37384f70d2e 0x122c19f80d3095a 0x1dc2069c0a10dca)))) (q (q (q (w 0x13dc06983b907d6 0xcfc05086e50916 0xcf413786e7126a 0x191c08a884c81a7) (w 0xf3427b850b1276 0x28449a86e50916 0x9bc373833f01a6 0x21aa08ac2b5067a)) (q (w 0x11ac26d856b07d2 0x34c19f80f7022a 0x1b9427b84a30916 0xcf413786e7126a) (w 0x122c05040d38142 0x1e0208ac9350dca 0x34c08a85d7067e 0x28427b826f0dce))) (q (q (w 0xa1c36f40d3867a 0x23440a28780822b 0x45e24584f7078a 0x292437083e90f9d) (w 0x1aec08b86df067e 0x1b9424583230dce 0x1b0419e80a109ee 0x1b0419e8a6901a6)) (q (w 0x295c04e40d381a6 0x1b8204ec0a109ee 0x7be06981178726 0x4541e2852f0f01) (w 0x13dc19f81ef0dbe 0x28412886db051a 0xfac1814115849e 0x1b7a0f7c0a10772)))))) (q (q (q (q (q (w 0x17ec20183c5022e 0xcdc1f687a70cb2 0x4520fec0a10956 0x45606981fd03de) (w 0x192c04e88d10dc9 0x13dc2f187ef0ef6 0x133450241ef8142 0x22c424588c511a2)) (q (w 0x27f432c41fd8dca 0x13dc19f81fd013a 0x45c36f83c503de 0x27608a80a101a6) (w 0x2adc2328039018d 0x12ea063c46d085a 0x34e23184650072 0x27604e820b0dc5))) (q (q (w 0x23aa08ac19f1275 0xeac270411787ce 0xdf2036c06d0712 0xd44036837b05da) (w 0xc0408b406d885a 0x7be1c883510a2a 0xe320fec9630719 0xadc3aa420b863a)) (q (w 0xe4c1a8838684df 0x1fe43bd86d4850f 0x13243a442ed894a 0xe1c15a84528607) (w 0x20fa188c34d099a 0xccc20143378536 0x11bc4cc433d87da 0x62c1b1437d885a)))) (q (q (q (w 0xfa4424407f80fe 0xe2c1c483ab856a 0x10de555862087cf 0x2a720a0c09d0281) (w 0x17e2229c0a109ee 0xcfc02484090866 0x11c444b86c10dca 0x1f641f484530dce)) (q (w 0x1b6445281410dc6 0xfa42fe4141813a 0x15040f786e50db2 0x2842838141013a) (w 0x1d7c4da41ef8fb2 0xde432986e50532 0xfd420785c9022e 0x1b9c3ec83e907e2))) (q (q (w 0x2741a8854103de 0x45e0a080a10a0e 0x45a0a0ca151245 0x22740a041178726) (w 0x223a03bc0770283 0x17fc2ad80831076 0x242a041c5f50f3a 0x12da0f7c75f0eda)) (q (w 0x10dc25f44338312 0x11bc0724437894a 0xc1415840e5885a 0x122c52940298052) (w 0x114e3af879d0542 0x12fc0bb83350fa5 0x12560ce8841095e 0x1aaa25fc0790dc1))))) (q (q (q (q (w 0x5ac0f1450b899a 0xa42076c0ed0892 0x520b5c44b040a 0x22320b5c16b01de) (w 0xab456541e386ae 0x12da297c0ef0012 0x6744b2456b8292 0x111a2ebc0490236)) (q (w 0x5242824447939e 0x2ec4e445e5923e 0x8ec29e81608bfb 0x1044a241618172) (w 0x26441a783668c4f 0x171e2e385cd0b26 0x2a1a03fc07f06d5 0x11bc545463187be))) (q (q (w 0x1460af805088df 0x2620afc0890b45 0x14e416e409984a6 0xb7645d871684a7) (w 0xb9a2d1c3db12cd 0x11e424b42e7868a 0xc9615d8324892f 0xba2025c42d0095)) (q (w 0x14f438d42e98542 0x8614480208c73 0x5231ec0810dd9 0x3a41d3464b8012) (w 0x24a1d3c42d125e 0xb6409386639322 0x153a33dc3ed142a 0xa2a331c6630082)))) (q (q (q (w 0x8bc3c1469787d2 0x92c4a087488d37 0x1ae60fa83228d67 0x13a61fb84e91235) (w 0x12f231ac6351111 0x49c48346bb892e 0xd141fa841c8d83 0x461f980108dab)) (q (w 0x1a3a1f9c3f70fb1 0x172a36dc73907ee 0x108a2e5c24b0442 0x62a17ec41f05fa) (w 0x15d434743138626 0x1b9639c86e386a2 0x189c0c5874f02b5 0x23a4169848d066a))) (q (q (w 0x1d7c45a8aaf13fe 0x1e3c30886170f3a 0xe7c16146e78852 0x27b43a487dd155e) (w 0x17a43fc877b0c12 0x129430281230bc6 0xe2a1cfc24b0852 0x1ec1cf4605869a)) (q (w 0x1b9c15a82b70c0a 0x1d4c372872d12d6 0x1004454878b0e3a 0x13c4239874b094a) (w 0x1ce41ca83230ea2 0x18141cf46e98dae 0x18f437382b5056e 0x129438e875312d6)))))))) (q (q (q (q (q (q (q (w 0x1f64396439f8862 0x841b3439f873e 0xad417685a10bc6 0xe7c1c4838d069a) (w 0x1bb431e824b0372 0x34c1848068873f 0x107403384b7123a 0xe3445084db0576)) (q (w 0x13405b83010712 0x1d4423886bf0516 0x1b8c396868f073e 0x1c040fa86db072a) (w 0x13636b86e903ee 0x1140d0863d1419 0x13437186750e5a 0x7d40fb87010496))) (q (q (w 0x1f1a026c6d70dd2 0x13439c40678342 0x1a62d889a6809b 0x2a92069c34105a1) (w 0xb460ce803f08ee 0xae2184c4a50c5d 0x20c419d83350b8e 0x1d2c4b589a70612)) (q (w 0x1fbc125871d0ea6 0x1b9439688b5009a 0x10ac07781f88613 0x181a1cfc9350516) (w 0x1d4426dc0fd094a 0xa643aa84fd073e 0xad445e82d3066a 0x1d4c34783f7071a)))) (q (q (q (w 0x12412b810f0d7e 0x22d4026824b072a 0xc24372872d0e72 0xc242e085ea8613) (w 0x13a40fe4309809a 0x1a3c3c683f70ee6 0xe5438084010602 0x1004184878b0e72)) (q (w 0x2a5c050439f88a2 0x1dcc00888a08b63 0x1ce434783f70516 0x163408e89550176) (w 0x1cb403c86a70b4e 0x1d2c0dc85ab01ae 0x1c0435f88970b62 0x1d4420083090f16))) (q (q (w 0x460268049073e 0x4600883950e71 0x1363ce875f1205 0x20e208ec3330811) (w 0x16e48f805b0312 0x177c16d80031411 0x177a0c4c42d04b6 0xd3c3aa430990ee)) (q (w 0x1cb21cfc36b06ca 0xbdc0c545b1878e 0xbde150836b0246 0x20c4266830f01b1) (w 0x1d7c4078123134e 0x15a42b683d10f3a 0x12415080931012 0x53427d849481b3))))) (q (q (q (q (w 0x188445a82a10916 0x10f430486490ebe 0x36221ec60b0fde 0x125639a80d980f6) (w 0x1f4227dc9911389 0x122c14945c78342 0x85c52e83628527 0x10d4305843d0fde)) (q (w 0x5dc235818b084e 0x6d407b82b50946 0xfc42084771062 0x122c2c485d10c42) (w 0x11520bbc049033a 0x10aa0dac4a901f6 0x3dc06788d7141e 0x21142c5811b133a))) (q (q (w 0x8a409444278092 0xf4c08f412980f6 0x27453386d8823f 0x28437081170dbe) (w 0x227c0f485f4813b 0xad450e88c48143 0x45e1c4838d069a 0x1e820f4c22905f1)) (q (w 0x138217cc229079a 0x188a038c0710c76 0x290425182bd084e 0x241a21ec19d067e) (w 0xd8455a889d0492 0x1db44e885ff0b86 0xb2a124c89f0bea 0x123c13284c502b2)))) (q (q (q (w 0xc3c15c41598336 0x264416982d70b9a 0x13340ad42b98122 0x24c09180410c4e) (w 0x436019810c8597 0x151a06ec62701b9 0xb5e25e84c302ae 0x272187c93d04f5)) (q (w 0xf844f7436184f6 0x8ec04e446b87b2 0x12a624a872088ef 0x129407e8a210ba5) (w 0x204c1c9846d0ea2 0x1d0c39c816906a2 0x131636b81f30022 0x44e49f811303c9))) (q (q (w 0x1f4a270c3cd0b61 0xcf41cf4547832a 0x17ae44c889e8b63 0x18163ae8879017d) (w 0x218a313c92b116d 0x1e74117888f0992 0x18be1e2840b0bea 0x1a9a0d8c1b10269)) (q (w 0xb2451b463d80f2 0x1a6c48688de8593 0x7243cc86008d1f 0x6c17882ea8393) (w 0x155c2058093069e 0x2aa02fc05f0a8a 0x56a055c0ad065a 0x1e404e415b8afe)))))) (q (q (q (q (q (w 0xbc600584d285d7 0x10ac22482ab0941 0x244a196c46d085a 0x180609f8557896e) (w 0x78a35fc53b0135 0x3bc13646d9838a 0x214c25082b10892 0x4fc084887705b6)) (q (w 0x10b4489846508c6 0x1b6e23683a68943 0x128c19f8a3d0e29 0x1b7e236842d112a) (w 0x219415783071475 0xc1e236842d150a 0x211436fc6250dbd 0x18aa370c6550cae))) (q (q (w 0xe541a546e3917e 0xab400446e58a72 0x1b9e29c872e855b 0x58a374c0110e85) (w 0x284c09b41639192 0xfa41a683868ddb 0x50c22d8511056a 0xed443f4143878a)) (q (w 0xe1e04988090ad2 0x166a20cc2bb0831 0x58c463445b844e 0x1bcc0b1c48b07a6) (w 0x19344dd46ff8df2 0x1c6e1a389248e2f 0x1c7637c85ab0de5 0xcfc1f3c04907cd)))) (q (q (q (w 0x7a60f486d68e9f 0x2392050c3c50141 0x5a404e475985d6 0x1b342d5873a8ebb) (w 0x1de62d586788ee3 0x1b622e7c53f0b9d 0xb6c52a46d9800a 0x10b448f84b70bbe)) (q (w 0x1dfe29c84ea8bbf 0x15422e7c3950b9d 0xe9c497806b004e 0xe9e236842d0fe2) (w 0x154608281a50259 0xde2191c1f70645 0x44a3c1c3510726 0x112421582ab0f0a))) (q (q (w 0x1e360748787885a 0x11c4216823f0db5 0x1b6e2ad8716847f 0x187c38bc77b0e91) (w 0x1e3e04a84bd098e 0x1e6628181c314b1 0xc0e32d830306c5 0x11921b1c0050561)) (q (w 0x60600f81510302 0x16bc2db879d0605 0x10e40fc43039116 0xf7c1298651112e) (w 0x18d2129c3970a72 0x14c1258807095a 0x12ac4674439833a 0x205426384fd095a))))) (q (q (q (q (w 0x1dec02987b70a6e 0x18d62dd875f0b72 0x171e2e389dd0d41 0x7be24582a103dd) (w 0x19cc3e982c30f69 0x131c27e84ad0956 0x14c40a85350a6e 0xf8417f841a895b)) (q (w 0xe2415d84d70012 0x27ba263c28b071a 0x2400780130192 0x122c242400987c2) (w 0x1562064c4f70542 0xa1a242c053045a 0x177a143c2bb07fa 0x10aa29ac46d096a))) (q (q (w 0xbc13645598b5a 0x16b615086c8805f 0x1aca2efc33f11ed 0x19ce37a84f70452) (w 0x1cba350c2290dad 0xe0415787a1957e 0x544cf808906a2 0x1e82157c59d0d72)) (q (w 0x1ed623687af8d72 0x10ba0f4c1e90d9d 0xabc3da87b786a2 0x7a60f486c28f6b) (w 0x1ede15787b70f5d 0x296422485170a81 0x13ac1bd81d303b6 0x74e21684f103e6)))) (q (q (q (w 0x111626f83730889 0xe061c081db0855 0x150411b84450a51 0xe041b980ed02a2) (w 0x4240e984d709be 0x7cc3db842d11ae 0x343da84f109d6 0x273c1c0400d855e)) (q (w 0xafc1a987af126a 0x3600682af0582 0x343db846d03a5 0xdec0ed832c801b) (w 0x273c0258353027e 0x10b40b582bf0072 0x24d41c080070b3a 0x19ca01cc46d0efe))) (q (q (w 0xe455b804b8946 0x1e443bf81f30dd2 0x10b4236816b126a 0x3400384010b3a) (w 0x19f41f986f48073 0x1ee4125870e81db 0x1ba41f480ed0213 0x183a076c40104a6)) (q (w 0x97c2dd87310eda 0x1bd412584f70452 0x1ba401c80ed0fb2 0x100435c81f304a6) (w 0x1cc2076c09d001a 0x120c488416b9592 0x22aa0e9c99f0112 0x1b0c367824b0916))))))) (q (q (q (q (w 0x5ae0b586f483b7 0x1b0a129c4f703b6 0x8a437a42af8d42 0x94e1a88253057f) (w 0x94c21782bf02d5 0x100437484ef0a7e 0x76a129c6b9144e 0x5412981db855e)) (q (w 0x1ba429f84f703a6 0xe40768a2709de 0x1ae42ce800d0802 0x1f6415f400d813a) (w 0xf7c20784010dd2 0x103c3ec816a8073 0x100437484f703b6 0xe601c86b907be))) (q (q (w 0x244c52c81490749 0x10b400a86b70382 0x12c51540ed88da 0x1454076846d085a) (w 0xc1c429836f139e 0x1ae401c842d08da 0xf7c37483dd07ae 0x122c08a40398802)) (q (w 0xda4076c6f90cca 0x19f208ac331068a 0xd0407641098212 0x19f2076c3690cca) (w 0x108c07680b70aba 0x1ae427b81db022a 0x3b644b84010dd2 0x3b41f483f90211)))) (q (q (q (w 0x10041ef86e9076a 0x3c32540ed8072 0x225c34880ed001f 0x3341ee83d70072) (w 0x28b405686848073 0x77c1ff827704d2 0x137c1a9835106e2 0x34c33740ad8c36)) (q (w 0x9dc55d830f056a 0xd241d08299004e 0x8341d1829503c2 0x18dc044802b013e) (w 0x2b43d08007085e 0x13c430d84ef0d22 0x191c42286cd0092 0x28c435c84c51112))) (w 0x24d401c873b076a 0xae01c868703e6 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,26374324228),(3,163),(4,9335065932723857768513),(6,1040452474698899508),(7,119860593524882),(8,16913277052),(9,119860593524883),(10,9798992004),(12,1333088032240345093),(14,762601289780525077914945159208),(15,1040433780048076967),(16,762601290481541891709825597480),(17,846777897163235461),(18,846777897162416149),(20,14228693133),(21,69823620516520044914974816),(22,8560320698774942154901),(23,591806673962089733297628676264),(24,127006949040225),(28,8523409193480503337141),(29,6235747181872878248007),(31,1333121018260430853),(37,131406002389117),(38,1878056575655247892),(40,1207024624592855044),(41,67),(43,1783483730447704105),(44,77378373727310567179542673),(45,591805162583431761530969129119),(46,9335079445721561866420),(47,7140250064340820567483779606134804),(49,436899746758688776),(51,21475368977),(52,3984951630218240991273),(53,77682818994189795419660457),(54,4685803661178187157829537433280644),(55,495449291633590334),(56,9224389968032534266011),(57,1711436585126035516),(59,12986985262783440371733),(63,102762605791365006472347716),(65,1589824000480477237),(69,76472970819351584565633209),(71,230901804417072),(74,4058770140507771895876),(76,9334921798841399500947),(77,140753059193013),(78,1474612),(80,68726255525973),(83,67405289081771194986889352),(85,932349587209052314),(87,8389402689),(88,77379554463060768196919455),(94,22079512584),(95,32039854985043497655459884),(96,71335183677961896250147013),(97,77380587521266241387331744),(98,53332488126472),(99,633897239723808981262551138464),(100,68726255485013),(101,8302025743299115630788),(108,58280894963753),(110,19949194683205423495979012),(111,10773348923201055662084),(112,10773348927599370608644),(114,1139537714687090857),(120,810742502202318980),(121,1387155418031472676),(122,15436669071),(128,32040297616812779986288679),(133,153935184723973),(134,126455515504777),(136,563006585048907817),(137,574473397238435683150463410340),(139,549710667369522897871356592169),(140,732948758531360015135107252228),(142,193520556818511),(143,68725181521968),(145,1531279404348096532),(146,9335097462319832473764),(147,26642759689),(148,562996687027961897),(149,118761685926095),(151,70126147164344535259332741),(152,76473118411300978417803400),(155,1819630178432196661),(156,1711436586065559629),(158,1769972931565568044),(160,12986985262783440371716),(161,7969961782488666480725),(162,14056914439506230026321),(163,563006585048932437),(165,563006585048711233),(166,1711554783766814797),(167,68726389481513),(168,102266259734690),(169,11807303351597028188180),(172,111234310927533775731925001),(173,1000363149867216657154738290692),(175,8560320691626237665413),(176,76472859994754359898685599),(177,8389435477),(178,77380587498732848208527522),(179,851279296895164548),(180,125356473065513),(186,1612345298024652847),(187,4638869442972742180226547637383062730368884777),(188,148439304757263),(189,1657368647431487533),(190,77378373727299019823964261),(191,633901772789642016570379354272),(192,4706091024656509155776789665300616),(193,8389435489),(194,1612459097813557295),(196,76170886965429261471105192),(197,3911092595229719101444),(198,123709958054101),(200,14905446628855839596585),(211,837766848812695697),(212,869296994543485073),(214,7121258459653295325332),(215,563006582632710192),(216,70124818809616195195641992),(217,2150158270771006118245676664365102),(218,1612345298024521769),(226,102266662445202),(228,37783433282871452972195881),(231,140752992084137),(234,436899745752399889),(236,59485103001838242485635442527357485100),(237,76170739215802745383501864),(241,1139534965237276850),(243,115465624204964295697276979),(244,9298185939429045837864),(247,1878069770868924476),(248,170980971102246),(254,69521425964113385039208652),(257,1724939137335443526),(258,8560320698775009263749),(260,436895897663053884),(261,999917878962168015),(263,981901280825409620),(274,1819512527936528430),(284,126458065182804),(287,76170850062924567069237417),(289,102769025321356900939972684),(292,37782843009600535229120577),(298,869299742987010207),(300,210014103650369),(301,1044962122311254214),(302,1661864000788856880),(304,170428463538214),(307,1720442134777831503),(309,35738288988198),(310,71335183677961894102401192),(311,3911173663871772188741),(317,869298644079460514),(319,139103724642473),(320,1878056575655444533),(323,1040449725718454431),(325,8523395679932774629508),(326,37782953658532082238308398),(327,224307217989731),(328,887298196832829572),(329,563005484933062697),(331,562996688168853554),(342,1031444175261311109),(343,1135012670488420392),(344,116561924366468),(345,125358017388676),(348,12101523526249265774613),(350,1657385141381111849),(353,32946955232168386186657838),(354,126457663250566),(356,463926291117547561),(357,59157542524970948425174553170742149140),(359,16040706225),(360,6003855716497035154359645685211144),(363,7464199112991943486774798014808080),(364,15053020595190753755202),(366,68726389481525),(368,55531847458896),(369,932334193106534532),(371,76472860107361394892087380),(372,1878056576125411364),(373,1474581),(374,227056063922238),(376,1013429226996031635),(377,1010196854899879905402200621122),(378,7220787912409933663549492291813412),(379,841832173853807739499683414020),(380,563003285104500784),(382,9445746397715736666272),(383,9445872513899271258321),(384,123709756735703),(385,33248854623155220946264102),(387,9298199470572115239045),(388,70126220951341723301511302),(389,123709488111797),(392,108207052182773762571952211),(393,59489605704199404844644805676062244868),(399,9445746396616225054880),(401,127008090103977),(402,70126220951342823417462991),(411,1531277205324841037),(414,193520556802127),(421,9445872500154771898583),(429,981902380739747986),(431,77379074744119415330734096),(432,869298643609600052),(433,116561924366483),(446,1040457422433755271),(447,23623114829),(451,633901771608636008054615343112),(463,12544263402266236141588),(467,8523427204580209238185),(469,1004412124820799496),(470,869296994543542434),(471,35737685041172),(472,53332018757673),(499,7969961829217642086441),(515,1724931989905834064),(521,15053034108739421585474),(523,3763433053903607095300),(524,1040455223477985487),(528,11807177273348322762798),(531,1896142452084310057),(533,127008962543780),(535,1040450275608510599),(537,16040706239),(539,486445391383396400),(540,114852565026845290528251945),(541,1603350193599184932),(542,1040457414514057257),(543,1819512527936528433),(545,68726255525924),(547,71335183677961896652873934),(553,1878069770868924436),(555,11363649242107861958661),(557,123617277219031559224901678),(558,193522435891277),(559,2548009),(560,124258908332187),(565,1139534415615672526),(567,1040457422299537541),(571,139101174472756),(576,210014103412795),(578,37782842847449505214029828),(579,32040076422541273222185026),(586,117654522863657),(587,37480722248663321169739820),(590,1711436586065240109),(591,120411020517535),(592,623993719446428436608652574888),(595,196819494387791),(596,117661972078633),(598,7748791700062161252191042292654128),(599,180325276221481),(603,16040706222),(604,56631157571622),(605,101716705206406),(607,14362771477),(608,131406136795343),(610,9298118385985264091260),(611,42540427886744247029137557597739212962),(617,1013429226996031622),(621,67077122015273),(622,1022418282630906004),(624,138552692973661),(625,162734633459748),(626,25636487227),(628,77379554463065167250063519),(636,6510256196),(637,3763518639890793775125),(642,138555311210682),(645,30528439411059537521967124),(648,563005484933226578),(649,4612235516961259692082),(650,8523409190731657134287),(653,6912868419),(662,563010433071169621),(663,76473007717344430653874309),(666,626469901719551596122751795368),(673,26105888772),(674,186923486978116),(675,2150158270771006118245676664365100),(676,138552827191349),(677,138551351550127),(678,27179630596),(679,27448066052),(680,70126220802706440843501732),(681,1441187619047702569),(682,1711436585125765173),(683,8560329705973794324648),(684,8560329707624404197540),(685,3547445),(689,3481873),(690,3547409),(693,16040706235),(695,3514649),(696,3547417),(698,123709488251039),(699,3514653),(700,3547421),(702,3252517),(704,23623344225),(705,2793783),(706,3136239260595290284082),(709,3449129),(710,3481897),(712,3547433),(713,14499618272979467206722),(714,14942340130748496445506),(715,68726255525982),(716,1819512527466643500),(717,1842030525603495980),(721,77380587557302186171629781),(722,4612100396326377136148),(725,55531041890345),(726,954855486757838888),(728,106398016389492382859173908),(731,3547447),(737,3547457),(738,3252551),(739,68726255263761),(740,210015110357086),(741,532533),(743,1040455223410696361),(745,4058747620308732420134),(746,20871020552),(747,1333171052481945638),(749,7464233776522707283905759834374210),(750,14610298737421724516418),(751,53332018757652),(752,1945622115810689074),(754,1135045110847455431),(755,8389140533),(757,436899745752399932),(760,262472608284849956900372332588),(765,3514721),(766,77379554463065167384551569),(768,8560329705973794316456),(770,945818230016643573154753036332),(771,549499634591449126),(772,3481957),(777,3449191),(778,3481959),(782,1657385142790660173),(786,3481969),(787,1720571877149884486),(790,1860053722890649650),(791,563003285440167989),(792,1139534415615606868),(793,117657543164036),(794,11843264610565506998334),(795,1008886589873487968),(796,626473226044163086669726621881),(797,12081062043),(798,1387164214124494889),(799,6247244621162532862840330510475284),(801,68725651284028),(802,549499634591768623),(807,3137893),(808,139103322153144),(815,53332622516244),(817,224868919058498),(819,563017030140936257),(820,233653133451300),(824,227055459901478),(827,139102718009513),(829,693278462113128983364620615746),(831,202317522018321),(832,6510256169),(838,202317522141229),(839,68723033915400),(840,1026939476591943827),(841,262474421747438423178908016702),(842,123314344747336099095494722),(843,8523368657781697577055),(844,27179630613),(845,169333179719730),(846,163284859355184),(847,972895731306995753),(849,292756518183534600),(851,11363649242107862130708),(853,30528992813381748808515604),(855,8449437544858776813732),(856,118211794968617),(857,67077591801916),(858,20669964324),(859,72241878051680067519840390),(860,127008090005673),(861,7464233776522707238867563194990636),(862,76472859994754359093379231),(863,139103791751349),(864,3911007013090755969033),(867,1819512527936544812),(874,68010194893611054184792209),(876,76472897005353140395344005),(877,169882935926844),(878,486442088821719057),(879,15681209770339858128904),(880,1725005666244632584),(881,24763334664),(882,139103322202327),(883,141304224464992),(884,16912449632),(885,1612356293946564646),(886,792313665255959397658694000693),(888,68725987065921),(895,1026937276158943296),(898,2535563670948496279326200072478766),(900,846777897163571333),(902,15054128489496455135298),(904,1445702215133593620),(906,180326417072136),(907,227057339318337),(908,126037453499358650271760469),(909,68010121075104611535298600),(910,8412670166289969750057),(911,463906498968625160),(917,175926223028269),(923,1711436586065502273),(928,162730472669201),(932,210014909087809),(935,972895731105669161),(938,477431044229414981),(939,2892057),(940,6641282759238216917000),(941,127558852722851),(942,125350835552297),(943,3416421),(944,3023205),(945,1661854653530554376),(946,1387155418836803634),(947,169330495422517),(948,3383607),(949,153937332576297),(950,3416445),(951,3579091739247865643028),(952,8412724196293506408501),(953,77379554463065167451660447),(954,93695662027146852265435173),(955,210014909030462),(956,756691605595529269),(957,3383679),(958,3137917),(959,139103792013528),(960,4612235518062315143248),(961,120960709206212),(962,138554371571901),(963,5111741694122365032211083808907428),(964,141304223498304),(965,141295566454848),(966,5111741694122365032211083808907433),(967,4058770140506563838017),(968,8560329705975069728903),(969,3137889),(970,210562987049040),(971,549490835948290108),(972,9335092958719131476115),(973,202317387915335),(974,3416405),(975,194070312558660),(976,1026943874705563816),(977,2398355985748044693524),(978,11363433067675876753413),(979,210015110414430),(980,15089914069593136472110),(981,3449173),(982,25692699239112873404039188),(984,187473242849360),(985,210015110414398),(989,3137857),(990,14056914439506230026281),(991,35738154844198),(992,67077121941551),(994,210021687181415),(995,21475369008),(997,1387137825039876101),(998,210563859578960),(1001,262470492037476332793191841836),(1002,53332018856004),(1003,9445872513898734166197),(1004,14899929301),(1005,140751918506168),(1006,210013633888318),(1007,28186255408),(1008,3416373),(1010,1860047126156558374),(1014,3579082728199984545812),(1015,3514709),(1016,140753059094697),(1018,5132024103121443089840328007811204),(1019,15435694147),(1020,3383655),(1021,6778789973),(1022,210013231210558),(1023,51681409073190),(1024,9335052421375286984858),(1025,15384967400829514850324),(1026,3137895),(1027,563010433339342896),(1028,414377899525832712),(1030,495455339148984400),(1031,3481929),(1032,68725181661244),(1034,25636356155),(1035,8389402677),(1036,3121509),(1037,21475369020),(1038,53332622753860),(1039,3449113),(1040,138555311251631),(1041,1603336999258398788),(1042,170428664791078),(1043,35737483739174),(1044,53332018757640),(1045,1387137825308483604),(1046,26391030841364),(1049,2531625),(1050,2398355979150169522184),(1054,8523404687681584226503),(1056,162730942472230),(1058,3449161),(1059,436900846270709768),(1061,549490835746865190),(1063,3911115110478942584836),(1064,3911007013090755969028),(1066,77378373745326614956466321),(1067,42706581388693543860147165085721600169),(1068,1139514621721690274),(1069,1612349146650951721),(1072,549499634189058140),(1073,4612235510914415722556),(1076,187472101801992),(1078,193520556744784),(1079,1612349146651058246),(1080,9335097462319832735908),(1082,21542109192),(1083,117661570228358),(1084,210013029818447),(1085,170428463489062),(1088,122060489294039),(1090,304565289076457720656460890156),(1092,208915598712924),(1093,170428664815654),(1095,1531277205324841013),(1096,1139516821281816738),(1097,23623114846),(1099,140752992379096),(1101,1026926273861558336),(1102,26642759684),(1103,23623114844),(1105,25569271900),(1107,1319612968828518444),(1108,140752589611192),(1109,4612235516959917588540),(1111,15053020599039849799746),(1114,3514697),(1115,210014909030494),(1118,180325276237865),(1119,29058301960),(1120,68727664812085),(1121,1531279404817883156),(1123,186923755470933),(1126,563000536660975669),(1129,436899746759081992),(1130,1333157301674344456),(1131,127008962560166),(1132,153934379515921),(1133,14094924821460748320806),(1135,18790916104),(1137,194069171585092),(1138,3726481021160122384392),(1139,1842030526073356337),(1140,1477236208819634246),(1142,27181383746),(1143,29059260436),(1144,1603372183831986244),(1145,972895731105652807),(1146,549495785898360912),(1149,180326417088553),(1150,169330495365156),(1151,56631627358249),(1152,436899747094626324),(1154,180326417088580),(1155,1783483730447679532),(1156,15200680126069894455316),(1157,114861087508179586625601596),(1158,2531609),(1159,95668787273862),(1161,8781695141208057561256),(1162,1032498819066746063026261762116),(1163,495449289687285808),(1168,33551491928950896100589612),(1170,981897982156013608),(1171,4058770141607484588068),(1172,196819494412358),(1174,7707625167042179892444456842395668),(1176,12080816263),(1178,127008962707640),(1179,70126220951341720818466953),(1180,1008905279020638229),(1183,1022420481855627428),(1185,22012264465),(1188,1711436586065502268),(1190,1657381293090275375),(1191,77380587552798587014054061),(1192,118211594469471),(1193,1153060608666992763),(1195,954842291477291049),(1196,9445741873217737097312),(1197,14228299911),(1198,139103322169528),(1200,1044962122310992038),(1201,1035947775090065607),(1204,77380587570812985120686244),(1205,1135032458745126981),(1209,3800466180030438432830),(1210,202317522280496),(1213,3023129),(1214,138003609223383),(1217,68726389776481),(1218,125358687887457),(1219,53332421550142),(1220,23623114843),(1221,8191210140627843031175),(1222,1153060605445120093),(1223,130307430523052),(1225,77380587498728999716487330),(1226,93098061459272188368846852),(1227,67103352950438942177542276),(1229,9335097462319832539309),(1230,162730942472228),(1233,130307430326404),(1235,1477236208819634217),(1236,13577844095671388086352),(1237,193520556744781),(1238,24696938576),(1239,8523413693228685508742),(1240,12102532341912451006532),(1241,3137817),(1242,1603350193733673028),(1243,14094443003379419758654),(1244,1585335794821406800),(1245,208915598712892),(1247,1711436584052031547),(1248,210014908588079),(1249,495449291499110417),(1251,25636462654),(1253,574468863360720706075104714918),(1254,76471347307691621823561876),(1255,1031444175731146949),(1258,153937332477957),(1259,1603340847884836932),(1260,170427859460137),(1263,175934544551998),(1264,162730472685585),(1265,454892702778335252),(1266,29058670640),(1267,118761684983879),(1268,195720251220053),(1269,210014103388219),(1270,196819494387759),(1271,119861130412236),(1272,1720442132025958439),(1273,1071984270166999079),(1274,238048629997628),(1275,222122824515649),(1276,193520556818524),(1279,180326685523973),(1281,436900846270316552),(1283,122060287959111),(1284,76170886956420412948971652),(1285,10920927384338698674184),(1288,197366498344998),(1289,14942340134597927993410),(1290,14610298741271156064322),(1292,96717976684280812919078977),(1293,563009333962178640),(1295,120960709206164),(1298,140752857768105),(1299,139103322177720),(1300,8560329703775375245478),(1301,1071984270166999175),(1304,139102718009528),(1305,1657384043010195473),(1306,8486475169637500248198),(1307,1396172513494868009),(1308,495449291499372592),(1309,129757876101316),(1311,118761685950662),(1312,130857387728993),(1313,140752992379064),(1314,1139528917520490680),(1317,990910679573217349),(1318,619039843558363570424115511442),(1323,210015110357054),(1324,1126026915805282482),(1325,169328817643540),(1327,68725181521980),(1330,990910679573217413),(1332,125908578402473),(1333,1139548159443738805),(1334,169337474687026),(1335,292768064666238984),(1336,140752857792681),(1338,197369250168894),(1339,9335047913926496157736),(1340,270245117116448776),(1341,810742502202318983),(1342,7748182557097831983063236356874284),(1343,72241878051680067519840389),(1350,14906365385720012906537),(1351,125358352932996),(1352,2150185509078721655943255445323820),(1353,24696938593),(1354,140752857866409),(1355,140751985451189),(1357,116555413987421),(1359,102770058275970783923052564),(1360,8620331123930852498070753157677122),(1363,22542538670097),(1366,9445872502353862172860),(1367,1603340847884836949),(1368,77380587570808037050081478),(1369,210013231112254),(1370,194069977014277),(1372,841883855432555732500256227348),(1375,1026938374932725857),(1379,68010268698602297154076817),(1387,1062975421308805284)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2687961 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5a436788a31111 0x28c426289350056 0xae1da86b903e6 0xf8c3d0812b001d) (w 0xac01c854107b6 0x13bc49a86910d72 0x2b60f486cc813f 0x1ae404f83510f41)) (q (w 0x27449a800d0072 0x1bdc14986e8813f 0x2b605681690e76 0x1e8400783510255) (w 0x1a4405683db07c6 0x1ae40158039076a 0xdbc0e88a58815b 0x146428f8a3b0892))) (q (q (w 0x225c2a0846d085a 0x27c0158039015a 0x1b5a006c09d001a 0x5a436486cf0286) (w 0x1b3406c873a8057 0x1b2201cc7230e7e 0x1ae401c8169078e 0x56406e409f88da)) (q (w 0x170c3af82e90c4a 0x17d42fc8ab511a6 0x16b444f833f0bfe 0x2b636686c30d92) (w 0x3364d389e50bb1 0x154c25683e9022d 0x170c3bd86090c4a 0xa842f685e30bd2)))) (q (q (q (w 0xcd403f824b033a 0xa840ce80cd0676 0x5a4391873f0dee 0x1fe04e8053015a) (w 0x2b639d81690d9d 0x2b4006809f00fd 0x1e8404e86b908da 0x27e236809d0d72)) (q (w 0x24c15e831709f5 0x211440f862505aa 0x14c13185bd0b7e 0x1c92066c19d0092) (w 0x67409483b50526 0x366254873081a7 0x37620d83310199 0x1f1a007c013001d))) (q (q (w 0x92c06e83e90c6a 0x5da009c19d0542 0x12ac19d84390eda 0x122c403806908f6) (w 0x674150824b00a6 0x4c20c800880d3 0x1a437485390dca 0x42004c40108a2)) (q (w 0x24a009c3e101a6 0x211440f82d309f6 0x3343e383350b7a 0x674125804900a6) (w 0xa3c27e85e081a7 0x62c331875503d6 0x16f42e182a3103e 0x20d4069833b066a))))) (q (q (q (q (w 0x1d1c0ce80cd0f8e 0x12402984510012 0x2b1a004c24b01b2 0xfa410780b70026) (w 0xb4440a83010d06 0x16e42de877b0b16 0x12402987c7106a 0x67439287290496)) (q (w 0x158402a40138832 0x18400088150636 0x162c2b1803f05a2 0x16f42df80f90ef6) (w 0xd0403388350b72 0x1c940ce80130cd6 0x36412580090e52 0x623680530092))) (q (q (w 0x12433280bd1285 0x174415c8092807f 0x15602480530ad2 0x203c2128331134d) (w 0x114c1da856d0f16 0x100403d88c70126 0x1e7423686f90092 0x2f405b867c817b)) (q (w 0x1bcc44d803f00aa 0x11b400684510002 0x277c2954001813e 0x10d42e084890496) (w 0xed4266856f0a72 0xdac1b382cb0dd2 0x14c3ce875f08a6 0x16b4361809f0802)))) (q (q (q (w 0x4364846d0d9e 0xfe006809d0d72 0x174419a879b0599 0xd3c28840558c42) (w 0x26c419d82d9077a 0x17342e8848b00aa 0x14e41fb84c680ab 0x15437483010cf2)) (q (w 0x1ec01f85690cc6 0x1004003805308a2 0x16b436486d3013e 0x11b400086cf001a) (w 0x4365809d0d72 0x2822000c09d0d72 0xfe21684a114fe 0x1bd204fc3c50491))) (q (q (w 0x1b2c39787a1087a 0x1d2205ec09d0d72 0x128421384a30caa 0x1bd40ce873909ee) (w 0x1ae400686cb01b2 0x404e80bd0efe 0x3bc156842a817b 0x20842f28912819b)) (q (w 0x265c0e0835914b2 0x1c18080cd002a 0x10b43c886b90832 0x14140a48912819b) (w 0x70416f8a590bca 0x62421680151412 0x1504066818881a7 0x1c92066c4eb0d72)))))) (q (q (q (q (q (w 0x24009866b0b8e 0x1ba427b81db0dfe 0x150406686b90056 0x274000800d09d6) (w 0x12ac0374009817a 0x211a009ca150bba 0x227409380170d2e 0xedc19f801300a6)) (q (w 0x1b2412585ad0786 0xe40b486d30d86 0x2b4003805300fe 0x2f435c800d013a) (w 0x2404e84eb0a72 0x26ac42740138002 0x109c047407f93aa 0x23e1258013033a))) (q (q (w 0xe3415d88810a5d 0x128c03783e90516 0x23c366833f1482 0x10b405e80070496) (w 0x13ac00485390026 0x23e04e86b90002 0xa2a066c35707cd 0x1304297825b0756)) (q (w 0x2904024833f019a 0x10b404786f70d86 0x2f400485390026 0x27435c800109d6) (w 0x58c3914001800e 0xac374873b0013 0x14fc49a8a310d72 0x14fc3d081f309de)))) (q (q (q (w 0x40f9893509de 0x6006809d0d72 0x36236842d0ab1 0x74452c85e50311) (w 0xfc16f835b001a 0x10b40fa86b70016 0x75c295401388da 0xae438849907c2)) (q (w 0x149c25a850113dd 0x1474526403f9326 0x7440eb803f07b2 0xac158842b1476) (w 0x2c00180131336 0x11b43ad842d0d6e 0x92c135401383ea 0x10b423280f70d96))) (q (q (w 0xe6427380130dea 0x27423681f50002 0x8fc02584a08027 0x4c52185390dd2) (w 0x11b4000809d0732 0x67421387de8027 0xe541d386f70d9a 0x4e000809d0026)) (q (w 0xae00083950072 0x13241a689511095 0x114415c812309a2 0xad412582a100a6) (w 0x196c47781328073 0xfa41958537059e 0x14c22882b91452 0x128c04e824b03ea))))) (q (q (q (q (w 0xfe23882b508d2 0xe6150803901ee 0x6dc26788f103b9 0x3dc082882510b2) (w 0x17a42db8609007e 0xa8435680390bda 0x41ca809d03ea 0xa8403d82ca8073)) (q (w 0x1d7c3ce85d90ae2 0xfe08780530ba2 0x98c12f88ed087d 0x48c2f685c30ae2) (w 0x62c39f805300f6 0x23a44ff833b066a 0xac125803f0072 0x1cec39186f70e7e))) (q (q (w 0xae0098001072a 0x1b3401cc4710fe1 0x1ba437b80690a82 0xe54391873b0056) (w 0xae0098001013a 0x844012403f8e5e 0x1d7c0f784530876 0x198c02a40258542)) (q (w 0x1b2c0fa80250ad2 0x114439a84950542 0x1b2a012c09d00a6 0x1ba429c84950072) (w 0xfc398809d004a 0xac390802b0026 0x1bdc1ca86f48027 0xae2168856804b)))) (q (q (q (w 0xe61cb83930e5d 0x1192009c0010026 0x201fc46700b6 0x12e04e81f30f1a) (w 0x22404381070029 0x24fc00381ad12c2 0x156003855104f6 0x2202dc1630f15)) (q (w 0x1a6000872f0726 0x1a4374823b070d 0x16c0e786cd0092 0x4c12b82a100f6) (w 0x1cbc1c98723013a 0x1e140f2405b8002 0x3bc016800d0892 0x6241c182c101a6))) (q (q (w 0x11b41d3853b00d3 0x16c39d8959085a 0x4228872f0726 0x16e04e801303e6) (w 0x73c52180d90d95 0x16c29f830b072e 0x404e801303e6 0x403483988027)) (q (w 0x11b421680130802 0x2740f98a430a76 0x164446a803e80b7 0x12f4336862b016a) (w 0xfb41f5828d0dba 0x13943d382510d0a 0x33c370833f0a66 0xe4c262878709ee))))))) (q (q (q (q (q (q (w 0x290429d84a300b6 0x124216846d1486 0x4029810f02d2 0x2740f980130802) (w 0x1b243fd80ac807f 0x4365839300b6 0xfc04e80130802 0x14b42558242807f)) (q (w 0xfac16c405b878a 0x198c0a6805b07da 0x17d42b8879d0eda 0x14c02dc9b90bfe) (w 0x60c3964069867e 0x1fec00940898e4a 0x1d2c19f805a811f 0x224029808f0e8e))) (q (q (w 0x4c0f9827f047e 0x33c221405b813a 0x12c02a87390e62 0x11c413f805b0726) (w 0x7cc0098001007e 0x14c04f403f813a 0x1bd421e86ca8097 0xfc009809d157e)) (q (w 0x27421e816880ab 0x203c36f405b8026 0x1bcc03d80930ada 0x274024816900b6) (w 0x1541c98013007e 0xa644d4405b8002 0x1894461836b015a 0x227c2fa85f90f3a)))) (q (q (q (w 0xf1c200809d067e 0x16c364807b0026 0x15600080550726 0x49c4f48a150809) (w 0x1e7419c86090bea 0x230c40487ed0bd2 0x286202dc2a100a6 0xdfc204898907da)) (q (w 0x22602985b90be6 0xa74483812711a5 0x66c0ca82150796 0x14c3e3825f1432) (w 0x2243bd87fd1566 0x2272047c24b067e 0x171404fc9b1054a 0x21142fd837f0bba))) (q (q (w 0x1ff404785bd0b82 0xcfc044877b1566 0x14c22887310e6a 0x227a056c6f50496) (w 0xcfc2f980891536 0x1714422809e8113 0x1c9404785dd0b7a 0x227c1bf83c70e52)) (q (w 0x1ff4559833f00a6 0x23e12580890ef6 0x27e02988ed0449 0x1f1c12f8195138e) (w 0x23c2ff85c30ae2 0x114412580890ef6 0x4c01f80ad0726 0x226c27c40898002))))) (q (q (q (q (w 0x22405ec6f3011f 0x4c00080ad0726 0x1ac1cc4089807e 0x1504044842d0056) (w 0xfc00984010002 0x11c404e87f103ea 0x140e2400180aa 0xae36c87f48027)) (q (w 0x21ec34282450165 0x6e425f88e4807f 0x9fc36580490e62 0x1bd202ac001038e) (w 0x402a806b8b96 0x80417881c48113 0xea42938a5904b6 0x31c19589ef0a02))) (q (q (w 0x14e4236842d0822 0x40e380890732 0x10cc0598684815b 0x96c2698a2b006e) (w 0x10b44f7850100e2 0x71c044839908da 0xfa01bc0ad0002 0x2ce194832713e6)) (q (w 0x118c07b832f007d 0x16843b480b311ae 0x1c429382110ece 0x71c390846d085a) (w 0x2e434240cd8002 0x31c08281f901a7 0x140c0a884b508ca 0x1aa40568037019a)))) (q (q (q (w 0x10b429c894f1486 0x71c044839908da 0x194c4db40378002 0x84437a88030496) (w 0x148c13f81210532 0x341368a3b0a56 0x10b44a780370932 0x71c390808108da)) (q (w 0xe6429c8a430002 0x30451d40378112 0x14d2056c46d085a 0x2cc46b84630242) (w 0x33c47e85a10ed2 0x71c390846d085a 0x2ac34240b38002 0xd6c52c81c5040e))) (q (q (w 0x2cc21582b1000a 0x1034056851d00e2 0xf641f0841508d6 0xe6429c8a43006e) (w 0x2242168001038e 0x48453d890e806f 0x12d4521807191ae 0x27bc24d851f064e)) (q (w 0xf6c1f18a3b0856 0xe5c3978a4106ea 0x22400081c7006e 0xc9c25a80708157) (w 0xc22038c001038e 0x2ce216800308de 0x3061a9850114b1 0x304223849913dd)))))) (q (q (q (q (q (w 0x12dc0a480c7838a 0x3c409089af0016 0x290c4a780710166 0x11b42168001038e) (w 0x96c0c389ca8167 0x1e62066c4b7059e 0x41c17180d986aa 0xc9c25a88d702a2)) (q (w 0x1b2c07280eb019a 0x139c29d86f5087a 0x11b421686a90166 0x2241cb872f1482) (w 0x1b2a059c0ab006e 0x16cc083880f095e 0x11843cc803f0522 0x12d446b815101ee))) (q (q (w 0x1aa41958327065e 0xe5c397833f1482 0x11b409282050002 0x10ac1b68299085a) (w 0xfe01b80890166 0x71429d82350a4d 0xc2421e800b0dea 0x10b400081c70d96)) (q (w 0x24dc0c040cd88da 0x304066856b003e 0x49401f89ef0a02 0x290405580b3001a) (w 0x11b401b83970e5e 0xde3548089085a 0xe1424d801f11ad 0xb7c40080ad0fea)))) (q (q (q (w 0x11b421680370726 0x714002863b09be 0x902002c001038e 0xbc294853b01ca) (w 0x1400784990a46 0x10b400081c709b2 0x1bca002ca4108da 0x1f843bd80f30e92)) (q (w 0x7e0dc85690ace 0x55410987290201 0x1f1c12f882501e6 0x196c2e185b70ab6) (w 0xfe0dc824b0e92 0xfc044c4f90de5 0x5b41c18a5909ea 0x12dc12d810f04fe))) (q (q (w 0x28ec01780cf0532 0x78c0078499001a 0x40e38451000a 0x10b452084a30726) (w 0x229a002c03708da 0x156c4ca822b0432 0x227c2ff8ab50106 0x172c1da86fd0de6)) (q (w 0x9fc072815102da 0x140038431021e 0xbe01b83930002 0x14743fa801314b1) (w 0x4fc1c1826d0932 0x40e384b704b6 0x11b421680370726 0x165208005005e))))) (q (q (q (q (w 0x9fc009c5cb0ded 0xdc1ca8005005f 0xac00740058002 0x1264300826c8057) (w 0x40e380050056 0x11b421680370726 0x11b42168556800b 0x2904009402b8292)) (q (w 0x5241ca8001096e 0xdc002802b04fe 0x222c2c18366800b 0x4e39186f70102) (w 0x63c29384e70269 0x6e43df88270422 0x1c0c381510a06 0x9c16d80ad0936))) (q (q (w 0xd6400a80eb0856 0x14d446b80f706fa 0x10b41ca883d08c6 0x71c01b839308da) (w 0x4c04480050002 0x54075842b0532 0x3dc1a6837d06b2 0x118c29a827f11ae)) (q (w 0x11b42168395107a 0x40e380370726 0x204480402b800a 0x684335403f8de6) (w 0x19401f8303104e 0xed428f8a430976 0xa401380130056 0x54075842b0532)))) (q (q (q (w 0x2b40dc834d06b2 0x128c46b80f705b6 0xdf413f832f0642 0xe5441e84630a6a) (w 0x71c1c9846d085a 0xe3c01b80050002 0x1441e84630656 0xe4c1ca842d08da)) (q (w 0x1f8431e4005806e 0x172c37940138b12 0xdc0008393004f 0x1b2402487588053) (w 0x71c392802904fe 0xdc1c980010372 0x243422b4029800a 0x1eb2015c0410216))) (q (q (w 0x12cc037403f8a16 0x28542ee89070666 0x2a4c3b089e88113 0xac1e1889d0112) (w 0x84c4c3805300b6 0x20412587a3043e 0x170437640ab8372 0x49c0858a030ade)) (q (w 0x92c0298089113a 0xa6c3f64089867e 0x1d1c19f80890786 0x261c109821f0156) (w 0x2040dc824b0f46 0x36c01f408f811e 0x1b3c2d684f8807f 0x1da45468766815b)))))))) (q (q (q (q (q (q (q (w 0x15a42b38a130fc2 0xec414d80930cbe 0x2b402485ab0e8e 0x23c13f808100a6) (w 0xdc1c980050052 0xbc36640b38002 0xa4059873b0b56 0x1401b83950002)) (q (w 0xa603e802a800b 0x13ac277847103f1 0xae0028001038e 0xbe1ed83e3001d) (w 0x17ec3ec83e91125 0x14ac10881cb0b52 0xd4453287831346 0x1d40dc853b0862))) (q (q (w 0x14143802f143e 0xf9c33c40378002 0xc8c1a88037067e 0x278c3654037800a) (w 0x6e41918037097e 0xde0028001038e 0x238a059c5cb0001 0xfa43c1870d0532)) (q (w 0x1f642a7802f056a 0xcfc014812b147e 0x141a881b900a6 0x2072014c0010dfa) (w 0x2cc01440c1856a 0xa6000803700d6 0x6e419189e30d91 0x40e382eb000a)))) (q (q (q (w 0x401480270052 0xb9c3188424804f 0x1d02014c0bb0bfa 0x35c014866b0026) (w 0x14e4238802b0d92 0x1c8439186e50efe 0x9c00280010372 0x13c18280a68027)) (q (w 0x1e0c5328a8f0566 0xa1c217802f0fb2 0x1d04343818f0cde 0x1a9c2d3858d1416) (w 0xd4402480d700f2 0x28c4045872f0d9a 0x1400081b90646 0x172c3c540298862))) (q (q (w 0x4c014802b006f 0x4e2838001004e 0x18dc013c06d139d 0xbc1be846f0f06) (w 0x11b449a832503f2 0x1b9c39d8351085a 0x40e3802b0a72 0x1cea014c005000e)) (q (w 0x28c429d88970116 0x1b3a014c0050052 0x14ec44b87310d3e 0x13e01480050646) (w 0x1b602780b30df1 0x21dc0a4800b018d 0x2e216825b096e 0x54408380d90c65))))) (q (q (q (q (w 0x71c00584b512c2 0x11b421680070002 0x1e0a005c46f01ca 0xdf40178015004e) (w 0x11bc0058351064a 0x11b449a8a4103f2 0xa4027806d085a 0x140038001038e)) (q (w 0xcfc34b806e8017 0x96c1678031025e 0x7e42168721000e 0x92c49a8001038e) (w 0x128c44b853b0de6 0x11b43bf87231482 0x4c0058725000a 0x1dfc3918a410982))) (q (q (w 0x2c390872508da 0x1302005c0050026 0x1bf433d4013800a 0x7c3bd87490a62) (w 0x23f4264834f0b42 0xbbc00680cf0f5a 0x6e4029829906c6 0x54251808106ba)) (q (w 0x96c01882cf025e 0x11b40058a410026 0x14ec0fc837d085a 0x24d400081c7112e) (w 0x96433e400d800a 0xecc24f877b07d2 0x296447e863b0b42 0x147c28b80cf001e)))) (q (q (q (w 0x3451d842b0932 0xc4097801506b2 0xdf4009825b059e 0x2904251842d0016) (w 0x225c29d81f908da 0x1449a8001038e 0x1da4080888a801b 0x23f425b85a102da)) (q (w 0x2c22880cf00e2 0x14ec0fc80e5021e 0x24d400081c7112e 0x5b44b04013800a) (w 0x7e22880f70202 0x7c18183c30111 0x84c009842b0532 0x92c1d789870b0a))) (q (q (w 0x43c00687350dea 0x290429d84a303f2 0x10b42368935112e 0x20400281c70372) (w 0x2a006c00b0002 0x400687310156 0x4e00680550dea 0x3444ce883311f9)) (q (w 0x23cc302401f8332 0x223c47d834d069e 0x15b43ce877b101e 0x14c3b585690ace) (w 0x1d1c1d8829b003e 0x23c19180ad0b56 0x2c1ae80050002 0x3a006c013001a)))))) (q (q (q (q (q (w 0x13a2009c34b0832 0x1de4344401f8172 0x1543b88013003e 0x4191853b112e) (w 0x16006800b000a 0x340008507006d 0x2002c0050056 0x17a005c4f71182)) (q (w 0x14c2b787ef0bf6 0x6c2006c0050ea6 0x1b5c33a847103ee 0x1401e8049008a) (w 0xa64215896a8027 0x1c0406780131052 0x342d4876511fa 0x6e4005872d078e))) (q (q (w 0x360008079000a 0x14006868f0dd1 0x21ea009c0010372 0x4ec0ff8043082e) (w 0x157c2b9809700a2 0x14c44e80a3014a 0x16843b4822f00f2 0x6e434d85a90aee)) (q (w 0x13241a7801b0a26 0x11441e9829706d6 0x1a6c2d487ef00f2 0x1bca00dc0010372) (w 0x12436485cf0bce 0x4c00d87230e42 0x4002800d0dd2 0xaac4dd8688801b)))) (q (q (q (w 0xfc400783dd06f2 0xd4428a818d07ee 0x14fc2f386f48027 0x4c4dd8731112e) (w 0x6e434d855b0c9a 0x4e0068001045e 0x242c14c83b50f05 0x1824117848b00e6)) (q (w 0x1a6c2ad864d0b4e 0x40dc80050dd2 0xa2c1fd84468037 0x10b423683070912) (w 0x8bc00d873b0a1a 0x13dc356855b0c9a 0x1ba434d8687050e 0x1cbc00081b9000a))) (q (q (w 0x14374800d0026 0x1ce2000c00d0072 0x4e00080050016 0x1c0419183e70dad) (w 0xd441c9833f0166 0x400980050016 0x14fc54a4001801a 0x2e0fa809c800b)) (q (w 0x1cc2006c77d1375 0xe22009c68907ee 0x17ec2d8401b86b2 0x12f431086290f3a) (w 0x1b4436984a5067e 0xa60f9809c804f 0xe32015c9cf06f1 0xc044b14031872a))))) (q (q (q (q (w 0x1dcc1fb801f0062 0x14fc00086cb072a 0x101c2e4401f8cf2 0x19642fd89b88063) (w 0x2fc52b4037867e 0xc41f683eb006e 0xf1450d84930922 0xcfc36583930d92)) (q (w 0x436886d30d8a 0x28e201bc01f0d9a 0x14cc0fd85991382 0x165414d87d48073) (w 0x1b14115833f0072 0x22dc1f582670da6 0x1b44252801f0d9a 0x20c44f40398002))) (q (q (w 0xe600f86cd0072 0x8ec13e818f1471 0x91401c809d03e6 0x1b5c29d84a50a66) (w 0xe4c364833f006e 0x1b4400f86cd0d96 0x1d4013403d8002 0x11d4244844103ca)) (q (w 0x7cc11d809b0a4a 0x400f86cd0a76 0x2043d88364804f 0x13d42648027013a) (w 0xcfc01b86d7007a 0x1b3436583930d92 0xe4c36483c7003e 0x9e00f86cd0d96)))) (q (q (q (w 0x9c32c85fb10d9 0xcfc36583930d92 0x1a2013c01f0d9a 0xde00f86cd0da6) (w 0xf627b833f10c5 0x21841f487d90d95 0x1b4425286cd079a 0xdc36484f70002)) (q (w 0x36c3554037803e 0x423a404f8552 0x1b5c29d802709d6 0x273c3c14051806e) (w 0x1562d1812b005e 0xf9402fc4eb06a2 0x9c29d801f00a2 0x1a616d80370dae))) (q (q (w 0x1eac3098311111d 0x148c27a803880db 0x195425e8489078e 0xff4034806d0c46) (w 0x19e402f86c9067e 0x14400086d1094a 0x1b5c29d8a97013a 0x7c3668027006e)) (q (w 0x100c1f585da8073 0xcfc2fb8623067a 0x1b6253839e80d3 0x1eac3098365099a) (w 0x1b1417783c700d2 0x1b2404084310da6 0x436884a500be 0x27400f86cd00a2))))))) (q (q (q (q (q (q (w 0x1b5c013853b152e 0xe4492401f806e 0x9c33c849f003e 0x1324430401f8d96) (w 0xde384809c804f 0x297a01cc07b0d91 0x14628386c3055e 0x85c2b389210e2d)) (q (w 0xb643218663044e 0xf1437883eb07da 0x1b4436986c50d92 0x7c36184f70002) (w 0x1f641f4866680bf 0x1b0c27b82ef00be 0x17e36586d7003e 0x1a636b801f00a1))) (q (q (w 0x4ac49283fb0cf1 0x1a436483510fb2 0x144364405f80be 0x1b2c02f8393003e) (w 0xff449240518dae 0x1a60e0809c80bf 0x54a038c2230c85 0x38c04e407380f2)) (q (w 0x2260ee809c8107 0x272045c1e10139 0x8cc04e408f83be 0x26e0f2809c812f) (w 0x272043c0870139 0x6fc04e40a581ce 0x2ae11b809c814f 0x7e2056c0e90139)))) (q (q (q (w 0x8c04e40b3838e 0x2ee42c809c8047 0x27205fc93f0139 0x245404e40c789ba) (w 0x3661af809c819b 0x27202cc0590139 0x29ac04e40db8fae 0x38e0e3893881bb)) (q (w 0x272072c1310139 0x273404e40e7944a 0x3ae0af809c81d3 0x272076c1c702cd) (w 0x71c02e40ef8616 0x3c60b0809c80bb 0x27207cc1c71261 0x1c6404e41018226))) (q (q (w 0x27635f809c820b 0x121a083c0010e4d 0x11446f41098632 0x44e02480c48217) (w 0x24c2b6880f0e29 0x45e4ec8850822b 0x15a090c4cd08a9 0x3544208125913a)) (q (w 0x1b2c07e87070e6a 0x864000873303ee 0x7342d9858d0052 0xa2093c0290372) (w 0x4a60fb86cb0f96 0x1cd410c8127022d 0x1b2c014882b0e0e 0x1e40e5812903ee))))) (q (q (q (q (w 0x4a601481b9024f 0x169a090c12106c9 0x1f84093412f8cd2 0x49e01481b90b5e) (w 0x93c3ba812f0251 0x1c1c39a812710f6 0x7dc36580fd0052 0x1e92093c0010e66)) (q (w 0x93c08b412980fa 0x35606a80d110f6 0x2d403c8aa70cd9 0x439980fd0d0a) (w 0xa341e48780822f 0xfb42cd87d3115e 0x1f040f8824f07d6 0x13dc25280d50c0e))) (q (q (w 0x14ec29f87390e5e 0x34407e87070e6a 0xa12068c0010e66 0x1634420818f14da) (w 0x1c1c39a80d50b66 0x439980fd0372 0x1ad409380d1022e 0x45e35e868481a3)) (q (w 0x1da42c680d509c5 0x344097c5a10b4e 0x1ccc383873501fa 0x45c36540d18002) (w 0x45e354812701a2 0x12942e484e50be1 0x166450980308263 0x156c00e821b0a12)))) (q (q (q (w 0x55c24881310cb6 0x6e431284c3097a 0x13dc3e084a5067e 0x4c41e48138803b) (w 0x743248657093a 0x14ec39c84f70f82 0x1b2c0028a710e5e 0x1c1c39a873101a2)) (q (w 0x1609380010e66 0x7607f8195104d 0x1f4020829f0229 0x1dec27288510fa6) (w 0xcfc03783eb07da 0x1ea4209407d894a 0x187c12f889f097a 0xfb403e85b90be6))) (q (q (w 0x7448b806f0336 0x6e419f824b094a 0xe441a8802a80fb 0x4c610b845a822b) (w 0x4ce4eb88191259 0x252209cc3f70cf9 0x1e7454f413b845e 0x121c53e413f8fc2)) (q (w 0x1ddc4f588848287 0x66c19a833b0ef6 0x10dc04a8603032a 0x129421482a1155e) (w 0x360068a568293 0x16cc30386150dd5 0x92c44584a502a7 0x3f4125860682b3)))))) (q (q (q (q (q (w 0x586125869282bf 0x28da0b1c19f1385 0x6d20a9c0fd02a6 0x20ac0e5863f099e) (w 0x5a60c9894c82cf 0x198419880b70839 0x5de05b867882d7 0x28fa02fc3fb00bd)) (q (w 0x63c03241818726 0x187c33f89750cc2 0x1b0c25289290ff2 0x1b3c00086d1003e) (w 0xd418289cf05f6 0x1b3453b82c506f2 0xfdc1fd83fd00be 0x3d415a839306a2))) (q (q (w 0xd441c480010302 0x1ba01ac6790726 0xfdc33c405f867e 0x14436687d900cb) (w 0xabc12f4035806a 0xd601a86ca81eb 0x97a0c0c4a504b1 0x3fc2b886d3013e)) (q (w 0x196c2e1824b0972 0x27e00f86c30302 0x27e04f80010da1 0x1b4c2cd869502c1) (w 0x1b0c01a86c90d8a 0x9744ba4161803e 0x12940b0819b02ba 0x1f4a0aec01f0d86)))) (q (q (q (w 0x1d2426483370e56 0x187c2e1879d0ef6 0x57425e862b0c42 0x1b4c00f86c30496) (w 0x129401a86c90d8a 0x176a0aec33f0da2 0xfb40ae41619356 0xe54180418387d6)) (q (w 0x62612582ec830f 0x19fc33080b7158d 0x61c49281890c3e 0xfa418683150cf2) (w 0x1b0c1ca86d1094a 0x1b5438d4189803e 0xfbc05b839b083a 0x17bc36683e90cf2))) (q (q (w 0x12f43308157027a 0xe54369867f0986 0x4f600f86c30d9a 0x13d429c89df0a4d) (w 0x129452b85330dae 0x18ac2e1801f0d86 0x1b0c125861f0ef6 0x5dc20e41a1803e)) (q (w 0x19fc09e86610662 0xe5436181890342 0xfa40c186cd003e 0x436884a5013e) (w 0x106c29c80f4827b 0x249207ac01f0d86 0x3d41a38345030e 0xe54361867f0cc2))))) (q (q (q (q (w 0x195c2e18625003e 0x1b4425289eb0cb6 0x17ec0b040f5849e 0x120432b86590c4a) (w 0x7c02886c30a0e 0x1b3419f83eb07da 0xd436486c501ea 0x14636884a507d2)) (q (w 0x1b0c1268195122d 0x1b4407ac4a5003e 0x19fc0b584c282c3 0xe5436181a1032a) (w 0x12941f48679003e 0x4f40b086cd0da2 0x27c000843100a2 0x27040b786ea80a3))) (q (q (w 0x14602886ca813f 0xbf4211800103f9 0x1fe4188413d872a 0x13dc39b88110c82) (w 0x4f429c86d7055e 0x1b441ca84a5030e 0xd4364801f0d86 0x1b2a09ec6cb0002)) (q (w 0x1b8c33f406580ca 0x2dc330807b008a 0x129433c80350d92 0x7c36180010da2) (w 0x762022c065027a 0x3d40ae406582ea 0x60425283eb0902 0x400f86d10d86)))) (q (q (q (w 0x60207ac5f30ef6 0x17cc07a877b07da 0x1b4402883b5113e 0x1b3400f86c30002) (w 0xa641044045808a 0x1f141884051889e 0xe207ac4a50992 0x122c0994039806a)) (q (w 0x1dfc36b82af07a6 0xe42ef86cd072a 0x11436785ad08ea 0x1b4436580350d92) (w 0x1a1200fc01f0002 0xf7c18f80b907ea 0xe3406940358a7a 0xc7c01a841b063a))) (q (q (w 0xd61cb853d07be 0x2c201cca0708b1 0x28dc34182450172 0x255c42085870ed2) (w 0x82c3b9404581fa 0x1972099c39507ea 0x1140408133154e 0x11607e83950bfa)) (q (w 0x7a09ec0d511f9 0xd429e81f7008a 0x1a2a002c00512ba 0x14f400087330266) (w 0x257408b4005800a 0x1162d5801f03ee 0xb241ca82450161 0x1af2058c01f0e42))))))))) (q (q (q (q (q (q (q (q (w 0x1a0c05c80b103ee 0x1402286a5020e 0x1d1a002c0350a7a 0x2ab423a403593d2) (w 0x257433b84eb04e2 0x1161f0853d0002 0x61c00740b1872a 0x2ac2058c0050162)) (q (w 0x25a40768003058a 0x30c24c842505f6 0x13ac007847507c2 0x41ca86e50cee) (w 0x45c05880050a7a 0x161fa897c8007 0x3a058c00301dd 0x3c434240ed8932))) (q (q (w 0xc05886a90052 0x3c600586508007 0x1fe43bd84a70285 0x48c1df85670992) (w 0x1cd402988c70596 0x123c03d82a10852 0x43998aaf091a 0x104476815a822f)) (q (w 0x45c2f685710126 0x4399842900a6 0xc4a08bc07b0542 0x231c091804107a2) (w 0x1fe445a87ef0126 0x1834301860b0ae2 0x48e03d82a10852 0x3c43998721022e)))) (q (q (q (w 0x1cd408784010002 0x3c639880030dea 0x45e00186f50b96 0x4ce292898f0a4d) (w 0x1da43bd89f110f5 0x1dec46d414384a2 0x19b20adc4a50ff2 0x2b435781a703aa)) (q (w 0x3dc07e81ed003e 0x1bd41e380ab0d52 0x1c84000873308ee 0x56c2dc87c68157) (w 0x92c0008733033a 0xdfc020814082bb 0x5062b785fb0126 0x58616d82e507c9))) (q (q (w 0x184299856102f1 0xf2c2b2877b0b26 0x18ac30f83eb07da 0xd0c51988f51472) (w 0x10e2528043033e 0x10c33688550d09 0x14ac293848909ea 0x1ccc35487070e6a)) (q (w 0x10e093853b0002 0x1860d480b50505 0xd0c46c897b0985 0x954030866d033e) (w 0x1ccc35484a50d0a 0x1e4093853b0002 0x10c11e8477046a 0x19b2021c01f0e5e))))) (q (q (q (q (w 0x1294342805902c6 0x1ccc00f86a901a2 0x1cbc093853b0002 0x10e0018043076a) (w 0x1dba05ac0790225 0x3f40ae4027804e 0x1ccc00f80430dea 0x2b435740438002)) (q (w 0x1bac16180f70e62 0x14cc4f5809f097a 0x63c3fc877b0c4a 0x28e41f585f30bf2) (w 0xc3419f806f113e 0x1c1c328802f0e5e 0x2c0008733094a 0x1bd2068c3b50086))) (q (q (w 0x1cd41cc8a310d26 0x2c00087330e0e 0xed4390872f0086 0x45a089c24501a2) (w 0x44e021811301ce 0x1cd407381490e61 0x1c8400087330e0e 0x27d431540e78086)) (q (w 0x1944397833f097a 0x1bd4244821101ce 0x44c06d85230a4e 0x2c0008733094a) (w 0x1bd2073c2450086 0x14ac108847704be 0x170c31284bd0912 0xcfc299865b0cae)))) (q (q (q (w 0x129432880d10e5e 0x13d412280010e66 0x39e02180e70016 0x13bc07381170731) (w 0x39e021800b14e2 0x29c427780f10731 0x6ca078c0430016 0x17ac48b83ed0796)) (q (w 0x92c02f84fd09fe 0x2ec37a816d0d66 0x1c1c39a821108ee 0x439986a9094a) (w 0x2c07886510e5e 0x1f34299405f8086 0x14ac27a84890227 0xcfc25280d10a4e))) (q (q (w 0x2c07886510e5e 0x17c00087330086 0xeb4281813281a3 0x92c37a827d0356) (w 0x39c02f8a7101a2 0x17e021800b0d52 0x66c310861d0fa5 0xb0c17a89270ebe)) (q (w 0x12943fe89eb1566 0xec33640d18852 0x170c30980671252 0x1cd40a086588077) (w 0xac2033c0750e0e 0x112c0118a6906ee 0x39405f88710136 0x8e0058473015a)))))) (q (q (q (q (q (w 0x245c3c7819b1521 0x74072c2c3067e 0x1ff44f58ab30996 0x1c1c39a80670a66) (w 0x4399824b094a 0x1954081803a803b 0x1a406880150cb6 0x23c0b680cf014a)) (q (w 0x1cc400e80e90136 0x1cd412586850046 0x439986a90e0e 0x14ec37a80430016) (w 0x7602f85390e5e 0x92c12f87bb01a1 0x1cd406780ad0e62 0x1bd400087330e0e))) (q (q (w 0x8e0b682110e5e 0x2acc56b80e50e61 0x13f427f85b90ef6 0x31c12586b304be) (w 0x1ccc25287070e6a 0x39201dc00b0002 0x13fc2dc877b1566 0x92c359825f09fa)) (q (w 0xddc5344067894a 0x1efc23980ab089e 0x1acc03384cb0e62 0x1ccc25287070e6a) (w 0x8c01d800b0002 0x148435480bb02da 0x14e4397801d0422 0x10c02f853b0dea)))) (q (q (q (w 0x7412b806a803b 0x1f4c0dd8a6c8047 0x26241bf815707da 0x17fc4ba84bd0812) (w 0x15b42b887e10c4a 0x129438387350ad2 0x1aa4448816d003a 0x439980230dea)) (q (w 0x954030403b867e 0xec085866d0d0a 0x8d411e81270a76 0x8c37a801d0d52) (w 0x1cbc001806a8047 0x227a011c01d0046 0x18942ff84bd131a 0x42c19f856d0ae2))) (q (q (w 0x1aa434288550cda 0x740008733094a 0x1cbc093853b0046 0x1ac00e40238006) (w 0x4d400f401d8046 0xee23b808e8047 0x129a021c0ad003d 0x1364047405f8ff2)) (q (w 0x1ae534801e80cf 0x12942e4880510b5 0x29627b813a811f 0x218a055c1fb13d5) (w 0x19452b40ad879a 0x1fe43bd8555093a 0xee4310861f0eda 0x10a450d84bd0792))))) (q (q (q (q (w 0x129419f84f70916 0x12441e48a1a80cb 0x31e00087328177 0x262068c24b1155) (w 0x12c432240998386 0x13e042804e81cb 0xbda042c173013d 0x55c2a3409f88f2)) (q (w 0x3a60d5801e81cf 0x7a041c083003d 0x11cc00f40f1834a 0x4ce0fb801e822f) (w 0x7a081c103003d 0x4b400f400b8016 0x4b60878474803f 0x1d32059c10f0165))) (q (q (w 0x185c313410f8002 0xd4406541358cb2 0xfa415a86268197 0x45c557873a8277) (w 0x57651a8a3e82af 0xfa41c582b5011d 0x18b2047c3510fb2 0x3d63fc877b01ea)) (q (w 0x1dec3ee89e705d9 0xfa453a892882c7 0x5ae51f87d9056a 0x5720b6c1630b71) (w 0x1b1c130415d86a2 0x1eca0b7c1970322 0x5620b9c24d0962 0x20c011415981fa)))) (q (q (q (w 0xce081803302a2 0x7a081c0030de5 0x239c16c40338066 0x5560aa817a82eb) (w 0x208a0bbc0f7003d 0x248435d4179854e 0x494242884082f7 0x2fc016412580a6)) (q (w 0x2442bd8118805b 0x26fa00cc0190a86 0x11ec3a440918436 0x193c01a40bf88fe) (w 0xaa401f4035817e 0xfb41998972807f 0x60626c85288233 0xe4c50f80f902b9))) (q (q (w 0x57608b84ec81f3 0xed407cc00101f1 0x62612581628307 0x1ba2002c00501d9) (w 0x13243bb40ed87a6 0x1bdc1e386f28323 0x13840768722832f 0x4be07e812e81db)) (q (w 0x24c1f68aa10ad9 0x1e41e583bb0cbe 0x8e4024833f0e06 0xf1c21885070002) (w 0x4cc0ae41a18306 0x60c0cb853b0342 0x27b40ec41a18b96 0x196430b868d09ca))))))) (q (q (q (q (q (q (w 0xf2c1dd81410c52 0x1c94214833f00f2 0x41c39487030472 0x129408941a58002) (w 0x6841e381a48227 0x175406a41a18306 0x3f4024812f11fa 0x1c8c071870b0e7e)) (q (w 0x55a06ac0010e7a 0x14ec29584890246 0x1cec000873d0e7e 0x27c0ab4123822e) (w 0x184430487ef094e 0x1d9c14085a70b52 0x6e402781230422 0x13b408b873b0852))) (q (q (w 0x1c8c07180d50266 0x65c29d81a10e7a 0x42e583b50306 0x13c0c180ec809f) (w 0x27e4d984e4809f 0x356199879504cd 0x3b61f883f50229 0x22a208ac3d30d05)) (q (w 0x13c091c53f0266 0x106c4be82fe82af 0x1e2c3bf81170272 0x3e437983d30dd2) (w 0x55c1da83950802 0x18e209cc04f0b96 0x33c53c415792fa 0xbec10884d5089a)))) (q (q (q (w 0x126421280c30a46 0x1dfc09680450092 0x25740ab83f5001e 0x1b9400083950a7e) (w 0x2e408a404580f2 0x3e429f8395083e 0xed409c80450022 0xfdc08a40c3809e)) (q (w 0x11400880f90186 0x11602783b50272 0x84429580050a4d 0x159c3f087f902ce) (w 0x1c7402480930ad2 0x3e403c86ef0dfa 0x1e2c00086fb072a 0x1620086e90dca))) (q (q (w 0xed407c83d30de5 0x172c09c8045000a 0xb5a002c3b5009e 0x6142b884e50216) (w 0x16d431486590c2e 0x227c0a08a390bfe 0x11619f8079094a 0x1b02027c34f04dd)) (q (w 0x994049817103fe 0x1e412f80730146 0x156c2bc80738442 0x227c2ff85c30ae2) (w 0x1fe43d5806c8147 0xdac151854c80db 0x16a40a187ef0b32 0x492061c0810b42))))) (q (q (q (q (w 0x23f4094877508be 0x8b410d81b90186 0x30e27b80810b4a 0x95207cc00702a1) (w 0x1c1b04115800e 0x4e60038854824b 0x5fa0a1c00702c9 0x1c02c4151800e)) (q (w 0x186003806080b3 0x4da003c0070065 0x10409f85bb0a9a 0xce09f85690126) (w 0x1e743bd819106c9 0x25d2020c5690ace 0x4de25280fd0ec6 0x4ac24f802f0055))) (q (q (w 0x16e440d402b86a2 0x4da0abc2210312 0xcf2023c047033e 0x1f4a0b2c2670f26) (w 0x1e743b68091029a 0x1c9c39480448123 0x1d1c0228744829b 0x16c0a6404580a6)) (q (w 0x116022805300f2 0x72c33782110271 0x17b42b8855b0216 0x114391873b118e) (w 0x4cc00081b900f2 0x5741c983950a76 0x11202dc1330a76 0x57402d86870002)))) (q (q (q (w 0xe4c1ca81330a76 0xfb41f58aa0808b 0x9c150829b0bf2 0x129402dc7d50816) (w 0x9437986fb067e 0x403c80450dde 0x28a022c5070726 0x21e2051c7030e52)) (q (w 0x2fc1b28ab90dda 0x170c2b8879d0ef6 0xa6c2ff85f50be6 0xcfc3fb87ed0816) (w 0xca051c0790146 0x1c2c39f87230442 0x1402280790146 0xce1ca83930002))) (q (q (w 0x1d42022c8170e59 0x2442ed40a38c5e 0x189404289ad0d1a 0xa8414d87f90ef6) (w 0x17cc2fc83ed07d6 0x9c3f68a390bea 0x28c252833f113e 0xcfc3fb8001067e)) (q (w 0x1e4013c001000a 0x2460198393008a 0x190432384cd00d9 0x20411780a51022) (w 0x1c8c39e874300db 0x400280910e7e 0xce01983950726 0x5a40c980fb0ec5)))))) (q (q (q (q (q (w 0x16e19f805a8123 0x2ac0aa834f02f5 0x4fc3bd862506ca 0x15a42b3856d0f3a) (w 0x20440480930536 0x21a41b540a3894a 0x16ac04880a2814b 0x439e85070092)) (q (w 0xe5438583930e46 0x1fe443783648147 0xb1c2b485670f3a 0x28c055c8090126) (w 0xe4c39180490102 0xe5405a873d094a 0x13c45e40a38002 0x15b43ce880f06ca))) (q (q (w 0x13e02480a50ad2 0x156c2db80fd0279 0x1cfc036873c814b 0x2d439180a30e86) (w 0xcc00083950726 0x37c0794033800a 0x15340aa84d10afe 0x1e7409f862506ca)) (q (w 0x17fc2fa85f90ab6 0x227c14482a10546 0x1d42051c33f0fda 0x1f6205fc001102e) (w 0x1fe43bd8a3f0276 0x2fc022889f0be6 0x9a022c1331462 0x11404081331462)))) (q (q (q (w 0x1ca013c0050066 0x15e42b887130b86 0x1d3444f85ff0ab6 0x11600086fb0002) (w 0xad40178a4b1209 0x17dc4228a3f0256 0x44a017c351113e 0x11e423f86fd0496)) (q (w 0x1c0c03e86f280e7 0xcfc0398005005e 0x9c0028033008a 0xbc04080a2805f) (w 0x45c275402f800a 0x1c0403286f88147 0xcfc039851b00fa 0x11401785410146))) (q (q (w 0x9c2008033000a 0x28c2013c005016a 0xac343402f8266 0x5aa015c1170efe) (w 0x1cec39e86f70496 0xbc000802b00ba 0x178c010836a8057 0x6e407181890b42)) (q (w 0x1dfc3c4873d0e46 0x421881170146 0x42e586fa8043 0x254c3164045805e) (w 0x2abc0c582110912 0x18243b384a702f2 0x178c2f4855b0ff2 0x10a41b5803f0bda))))) (q (q (q (q (w 0x1bf437c889b0102 0x55c0dc87890de6 0xac0108045005e 0x860198027000a) (w 0x1c41a885750cf9 0x1ac05181330a82 0x22240a28a1a8057 0x1cec017c4a50916)) (q (w 0xbc37d403f8e7a 0xfc09180710df2 0x14374802b0002 0xae01080270066) (w 0x1cec37b813300d5 0x1ba439180c9119a 0x1d140648726807f 0x1bec4668726808b))) (q (q (w 0x1bcc37e806c80bb 0x48c000805d05ba 0xcc00286e9007e 0x8601580270042) (w 0xd4429d805509d5 0xac0ac86f68057 0x1f62015c0010e7a 0xac01fc3df01da)) (q (w 0x6e4097869a8057 0x439e873f0e16 0x3a015c02b0dd2 0x1f641fa80ed07ba) (w 0xcc015800f830e 0x1a8a015c021004e 0x35c017878b00f2 0x124000873d0e76)))) (q (q (q (w 0x15429f80b280ab 0xac09684f109d6 0x840138033000a 0x1864090402b8002) (w 0x15605280fd0bda 0x1cf439184a501c6 0x176000870b0e7e 0x24a032c0b10165)) (q (w 0x289a027c0ab009e 0x84015805d00ca 0x1760028033004e 0x14c3a680c30e4d) (w 0x241c094889c80cb 0x93c0dc8729025e 0x2422038c4a502a6 0x15423c847d01ea))) (q (q (w 0x1f040e480710102 0x15625284f70372 0x152027c049009d 0x1ba4000806500a6) (w 0x9c019800500ba 0x98a002c02b0042 0x80c2e4402182da 0xe2c1c482b507d2)) (q (w 0x4340114027894a 0x1b6c34d4023803e 0x914089402b845e 0x3c413981428067) (w 0x3a407c405584f2 0x196002854880bb 0x1cbc03280050039 0xac3984065800a)))))))) (q (q (q (q (q (w 0x1ce41cb84f3022e 0xae0dc8005003a 0xac39083d300d9 0x1ce400087330e6a) (w 0x14fc0028127003a 0x63c05c82828057 0x28dc08d82450d0a 0x1634015804901fa)) (q (w 0x296c2d085a70ed2 0x8bc000873300f2 0x14093801d0e72 0x19400286f50a7e) (w 0x1ccc16e86e88057 0x10040008005003a 0x1ce2002c0650056 0xfb406a402b803a))) (q (q (w 0x68c509859e80cb 0x1c6029814080db 0x8d411e811500c1 0xc37a40618272) (w 0x1f615a8a3e80f3 0x1ce2040c1030e59 0x3c402e407980f2 0x284c08e859480bb)) (q (w 0x1c8a051c37f1312 0xf2417940818102 0x14005806a814b 0x1ac34f86e880d7) (w 0xe4c03540ab8726 0x1240ce871e8163 0x1bdc05ac73d0167 0x2ac00086b1007e)))) (q (q (q (w 0xa4522403f8162 0xac00280ab007e 0x14005815c807f 0x276002809c8157) (w 0x29205fc4a502bd 0x21c04540c38262 0x1174382406980d2 0x17fc0b987fd04be)) (q (w 0x15bc2b8877b0b82 0x21e27b80650ace 0x284a034c00500d1 0x19c42fd816f08ba) (w 0x642c3858f0ed2 0x3f438f80870126 0x14125804900a6 0xe7407388aa8033))) (q (q (w 0x20d40de831907aa 0x1efc0af86430ffe 0x3f402982290496 0x11ec0af408789ee) (w 0x21a00cc4f70032 0x124057873d0e7e 0x3c01f80b10002 0xfc02480868117)) (q (w 0x1ac00087330e6a 0x63c01140878116 0x40419f854b05f2 0x141c021800b022e) (w 0x1cbc12b8001007e 0x140458087072e 0x21c1cb872f0032 0xfc218808b0e66))))) (q (q (q (w 0x2c27840198002 0x3c40034023800a 0x8c0808097024a 0x1a437a80eb002a) (w 0x10c058800b022e 0xe4c0474007800a 0x1d3c39e4023807e 0xe4c00083510046)) (q (w 0x3e00c8007001e 0x166c052869900c5 0x4dc15b81990b32 0x12439a833f0ba6) (w 0x12943038251049e 0x2782011c4f701fa 0x19b40c783410d3a 0x14fc05c80590506))) (q (w 0x91434280230e5e 0xfc27b84a50c0e 0x4399802901fa 0x1c00786f5000a) (w 0x3c0530032 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,231),(1,16980385985),(2,53),(3,1876181),(4,1008922873152970848),(5,12415565864),(6,563006585048645692),(8,16913277052),(9,125359426887780),(10,9798992004),(13,122060287959187),(14,2072790),(15,8560118009300832780328),(16,7969961770391622369328),(18,119309897302080),(19,7969961829219521323106),(20,12953526324),(21,1753212),(22,574473397053855650222317936692),(23,68726389776476),(24,4612149942521629999184),(25,860254606285660240),(26,125351506911297),(27,846777896961876020),(28,108207052182773762571952166),(29,9334921797192131969076),(30,68725987049532),(32,10367534090769626808340),(33,125905154768936),(34,8486529211178056204380),(35,56631358726161),(37,563008234047840321),(38,1878056575655247892),(39,33249371213067273587990548),(40,584377824689584567674401726524),(41,67),(42,9335043399329806295080),(43,1783483730447704105),(45,37480759128649467611856916),(46,106115355779112),(47,227056064151631),(48,9445872482560236576913),(50,67077122302031),(51,1130506872912248884),(53,15369699368),(54,144295842390943899795947287872938826858512),(55,495449291633590334),(56,235852358492180),(57,105560297758800),(59,12986985262783440371733),(60,123709420437568),(62,118761685950535),(63,7140101458947501095692049687527465),(64,954831297166606400),(65,95118829191208),(66,1720571877149515823),(68,846777896962129972),(72,463914745238724616),(74,4058770140507771895876),(76,1139516821147476115),(77,846777896022474804),(78,16980443329),(79,18858491963),(80,68726255525973),(81,1824151370245873730),(82,123315045764145496264917058),(83,12550823988),(85,17181745192),(86,563017030140821564),(89,6912745513),(90,1035951066040508457),(93,563006584780357709),(94,1026937276158713920),(95,67077122039849),(96,109407917293636),(97,2535563673064669874981211669504046),(98,53332488126472),(99,1753190),(100,68726255485013),(101,1013430876867567812),(102,1032498819066385770107799896116),(104,563017030878896188),(105,123709421002913),(108,77379074744119408820912144),(109,9445872513898734166068),(110,1139548159443738676),(112,10773348927599370608644),(114,67077122334767),(119,123709488111668),(122,124829560836991301821677618),(130,126037453499314669202612276),(131,14227914836),(132,33551602636447383093346370),(135,876646),(136,563006585048907817),(137,549498535079968830),(138,106115691282591),(139,15638241320),(140,56631359037502),(143,68725181521968),(150,128108541542441),(154,235302401327174),(155,463924091154669576),(163,563006585048932437),(164,267427088820346116531546497086),(165,563006585048711233),(167,68726389481513),(168,77380587498735597725876384),(173,227056063856678),(176,123160135106767),(177,1860105407789064254),(178,549495785898344527),(181,7969961830867312353342),(186,262470492037476332793661702193),(187,8560118009300697546791),(190,77378373727299019823964261),(192,1139540462862303411),(198,123709958054101),(215,563006582632710192),(243,115465624204964295697276979),(284,126458065182804),(353,32946955232168386186657838),(354,126457663250566),(364,15053020595190753755202),(368,55531847458896),(447,23623114829),(528,11807177273348322762798),(539,486445391383396400),(571,139101174472756),(576,210014103412795),(587,37480722248663321169739820),(621,67077122015273),(624,138552692973661),(625,162734633459748),(674,186923486978116),(702,3252517),(704,23623344225),(715,68726255525982),(716,1819512527466643500),(717,1842030525603495980),(740,210015110357086),(745,4058747620308732420134),(747,1333171052481945638),(765,3514721),(771,549499634591449126),(786,3481969),(801,68725651284028),(807,3137893),(817,224868919058498),(832,6510256169),(844,27179630613),(857,67077591801916),(864,3911007013090755969033),(884,16912449632),(885,1612356293946564646),(904,1445702215133593620),(923,1711436586065502273),(939,2892057),(942,125350835552297),(943,3416421),(955,210014909030462),(957,3383679),(958,3137917),(959,139103792013528),(961,120960709206212),(964,141304223498304),(965,141295566454848),(969,3137889),(971,549490835948290108),(974,3416405),(975,194070312558660),(990,14056914439506230026281),(995,21475369008),(1002,53332018856004),(1004,14899929301),(1005,140751918506168),(1010,1860047126156558374),(1019,15435694147),(1020,3383655),(1030,495455339148984400),(1032,68725181661244),(1034,25636356155),(1039,3449113),(1046,26391030841364),(1056,162730942472230),(1082,21542109192),(1092,208915598712924),(1103,23623114844),(1119,29058301960),(1146,549495785898360912),(1151,56631627358249),(1163,495449289687285808),(1185,22012264465),(1197,14228299911),(1198,139103322169528),(1205,1135032458745126981),(1210,202317522280496),(1217,68726389776481),(1218,125358687887457),(1219,53332421550142),(1221,8191210140627843031175),(1242,1603350193733673028),(1275,222122824515649),(1276,193520556818524),(1288,197366498344998),(1293,563009333962178640),(1308,495449291499372592),(1311,118761685950662),(1314,1139528917520490680),(1323,210015110357054),(1335,292768064666238984),(1363,22542538670097),(1367,1603340847884836949),(1369,210013231112254)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2687961 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x26a007c0f702b5 0x45c0028007005a 0x6600280430016 0x207c2fd8ab300fd) (w 0x16e42de85c10ef6 0x67412587c7130e 0x16e4007801e8047 0x8e448b825f031e)) (q (w 0x10c00380010496 0x6410881170016 0x1484028400f800a 0x84412b84010a82) (w 0x64276800f005b 0x14021800b022e 0xb4055400f8166 0x1c9c02181170032))) (q (q (w 0x8c0028001000e 0x1c007810f0e4e 0x1e7a007c00100a6 0x8e227889f0532) (w 0x6419f82110159 0x45c04e872d09ee 0x11c06c402d800e 0xb408380290a76)) (q (w 0x31201fc005000e 0x16642cd80a50d32 0x181c0cc82b7049e 0x8e427b81370ba6) (w 0xcfc04880fd0e52 0xb401f872d0092 0x400381070de6 0xf1c2908022805b)))) (q (q (q (w 0x16a011c4010a82 0x138401e84a500f6 0x8440168023013a 0x45c02180ab0032) (w 0x2b2011c005000e 0x27419f875109ee 0x6410880230df6 0x14c0078001022e)) (q (w 0x8c340802c8047 0x222007c00f00a6 0x140144023800a 0xb6002809a8053) (w 0x38201ec005014d 0x1423b403f800a 0x14600280cc808f 0xda02cc0050eb9))) (q (q (w 0x1406d4037800a 0x18e00280dc80b7 0x412034c00501dd 0x14005407f800a) (w 0x10e00280428017 0x19a01dc0050075 0x140414067800a 0x20e1ca806a800b)) (q (w 0x97c14c84c90e21 0x129403d844f0d66 0x13b439e82110a42 0x400c81170016) (w 0x3c00387230496 0x11c00c40878086 0x21e00780870dee 0x21c00780010169))))) (q (q (q (q (w 0x19ba044c00f0e86 0x1a1c030807b154e 0x1e2c014873d01fa 0x21c04486f70002) (w 0x3c00387230e86 0x3dc3f2864080c3 0x204400f850f099a 0x1504252827507a6)) (q (w 0x2c276873d0422 0x10c0008019022e 0x1c00787230a0e 0x13a00fc06109ee) (w 0x1cf4252807b07a6 0x1c8c030801f0002 0x7e007873f000e 0x7a027c00b12b9))) (q (q (w 0x21d43e340618106 0x2cc393807b0092 0x20e0308007033a 0x181c2658a110dd5) (w 0xe445f8618810f 0x3f41ca83f700f6 0x1bec252867d0092 0x20c04086e90006)) (q (w 0x7c030800f000e 0x47c08340038002 0x184003819d017e 0x1bca024c00309ee) (w 0x1a437d408180d2 0xe63fc80388107 0x15f400a8017007d 0x66402b80b71316)))) (q (q (q (w 0x161c27188410bae 0x19f41fb801b0072 0x93c1ca80690dfa 0x3f425284db048a) (w 0x13dc00f84310106 0x403080490006 0x21c0c781768007 0x9425281af0496)) (q (w 0x14fc39c800b018e 0x844055806b0a72 0x3c02181170032 0x20b2007c003003e) (w 0x2e4141818f00f6 0x1a14122853f0052 0x12940a780870dea 0x1c84063802b01fa))) (q (q (w 0xc00f8007001e 0x1c41bf80768007 0x1082003c5c10bf6 0x842dc8567032a) (w 0x28a007c24b02c6 0x6544fb84210eae 0x2052003c0070f8e 0x23200ac4090f26)) (q (w 0xf404c803b006e 0x8742cd4017808e 0x27c33140198462 0x123448b82d902ea) (w 0x52425289870232 0x1d4c3a587510496 0x6e00187010e5a 0xc3a3804b0e49)))))) (q (q (q (q (q (w 0x39403280c2803f 0x41c394802f001a 0x7c050824b09ee 0x1bec0a386f2803f) (w 0x400d801f0df2 0x2c3ed80530006 0x6c4c2802a8037 0x10da00dc0030a82)) (q (w 0x91c1de83cf02ea 0x52406482a1056e 0x122c0a587db0e46 0x1cfc39e86e90a82) (w 0x1cec39786f70e16 0xc00580010036 0x14c3a380068037 0xe4c0b5401f8006))) (q (q (w 0x1d3400340218496 0x1be2010c0010042 0x8200fc003003e 0xb0a010c01d00a6) (w 0x13f42f9825100be 0x1024037880d002a 0x10a4252833f11ea 0xfa400f80210df6)) (q (w 0x7400080530fb2 0xa6c2a240158036 0x189424084bd092e 0x17cc2fc879d0ef6) (w 0x102c0ca819b0bea 0x129419f83c71472 0x437c87250e8a 0x194a00fc0030a0e)))) (q (q (q (w 0x1ddc03a80cf009a 0x60427a80670046 0x1fdc00340218a52 0xcfc0398001067e) (w 0x1c1708726800f 0x5400f8001067e 0xc00a80bd0036 0x1c2c1c9800e800f)) (q (w 0x1bdc000873d0e7e 0x29bc27f86c0801f 0x108200ac24b0d66 0xed402880410b76) (w 0x3fc00a82110042 0x5240438489091e 0x1ec15084a50496 0x1cfc39e800f0e46))) (q (q (w 0x1c39d86f70e16 0x2c000801b003a 0x30451f40078006 0xfa41c987830532) (w 0x1f409a400f8fb2 0x3c1da89f90bf6 0x3e3ec83e90726 0x3c3a285970ea1)) (q (w 0xc00087d907d2 0x1cb44b587d4801f 0x1dec04240158006 0x17cc51c80190ff2) (w 0x11e416c8581015a 0x286c0b280bb07d6 0x13dc19f84a50062 0xcfc3fb8015008a))))) (q (q (q (q (w 0xc000800f09c2 0xd441c98026801f 0x1cf437484290012 0xc000800f0e76) (w 0x1224019827c8013 0x54429584f500aa 0x14ec023800b00c6 0x560018688801f)) (q (w 0x27e44ba808500d9 0x11e4246848f1286 0x17d430886210ca6 0xa8403f80950ba2) (w 0xed400a84290d06 0x95c00584a5001e 0x1a2c19f8053008e 0x584162400f8002))) (q (q (w 0x137c4ad805b071e 0x14011802d09b2 0x9f414281150152 0x11c000801700ba) (w 0x160058a450a76 0x2914002800f0d0d 0x16003800b0012 0x31c39889830e5d)) (q (w 0xc00280078056 0x260018059000b 0xc000812d0139 0x1cec47f80048017) (w 0xc00080090e7a 0x1f641e98722801f 0x122c1f487bd1112 0x1bdc00586e90222)))) (q (q (q (w 0x1cec39e84a5001e 0xc00280010012 0x422002c003000e 0x1acc3cb83d50782) (w 0x1004114824b0c86 0x1dfa003c4f7000a 0x8a40064009825a 0x295c3be8736801b)) (q (w 0x13dc3a287250496 0x24027400f8006 0x141ca80010022 0x193c4da40098006) (w 0x5e0018034802b 0xc00280130319 0x122c11480d08027 0x4e00484f70026))) (q (q (w 0x92c004800d020d 0x3400b8006801b 0x4009800f0012 0xac003c0530012) (w 0x1d7c16389b48013 0x52c52b81130ca6 0x13dc24580010e66 0x92c00387310012)) (q (w 0x13c00840078006 0x26002800700f2 0x4012812d09d5 0x100437487890016) (w 0xc00280070012 0xc03486f88013 0xa6400a85c88017 0x143ec80cb07d2))))))) (q (q (w 0x1dec0f380f4801b 0x20455786030ff2 0x10a401783b5001a 0x40128083094a) (w 0x2c24584f70802 0x140348005000e 0x34c0be40018012 0x31c39880090a7e)) (w 0x1400386f50052 0x30002 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H4_R1_H3_R1.H2 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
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
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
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
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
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
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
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
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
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
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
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
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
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
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  intro h11 h12 h14 h16 h27 h28 h36 h44 h52 h56 h58 h59 h63 h64 h122 h123 h124
  have u11 := posOk (f:=f) (i:=11) ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mpr h11)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u75 := (R u11 Z512 11)
  have u9 := (R u27 (R u12 (R u11 Z515 11) 12) 27)
  have u15 := (R u27 (R u12 (R u11 Z518 11) 12) 27)
  have u3 := (R u27 (R u12 (R u11 Z520 11) 12) 27)
  have u43 := (R u27 (R u12 (R u11 Z522 11) 12) 27)
  have u76 := (R u12 Z565 12)
  have u78 := (R u14 Z671 14)
  have u21 := Z1042
  have u85 := Z1043
  have u91 := (R u27 Z1341 27)
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2687961 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9),(R u85 Z1478 85),Z2435,Z3774⟩,⟨(R u12 Z475 12),Z1656,(R u101 (R u85 Z2736 85) 101),(R Z3968 u15 15)⟩,⟨(R Z959 u3 3),(R u101 Z1936 101),(R u121 Z3137 121),Z4077⟩,⟨(R u85 Z1159 85),(R Z2169 u122 122),Z3500,(R u85 Z1159 85)⟩⟩,⟨⟨(R u1 Z45 1),(R u14 Z1512 14),Z2485,Z3827⟩,⟨(R u14 Z690 14),(R u36 Z1726 36),(R Z2803 u120 120),Z3992⟩,⟨Z1017,(R u101 Z1987 101),Z3199,(R Z4114 u43 43)⟩,⟨(R u56 Z1202 56),(R u101 Z2304 101),Z3563,(R u56 Z1202 56)⟩⟩,⟨⟨(R u36 (R u12 Z156 12) 36),(R Z1547 u78 78),Z2580,Z3873⟩,⟨(R u21 (R u1 Z842 1) 21),Z1811,(R (R u56 Z2883 56) u64 64),Z4017⟩,⟨(R u85 Z1061 85),(R u56 (R u36 Z2030 36) 56),(R (R Z3314 u120 120) u127 127),Z4136⟩,⟨(R u121 Z1271 121),(R u14 Z2339 14),Z3618,(R u121 Z1271 121)⟩⟩,⟨⟨(R Z378 u16 16),(R (R Z1630 u16 16) u64 64),Z2636,Z3900⟩,⟨Z908,(R u101 Z1892 101),(R (R (R u121 Z2945 121) u122 122) u123 123),(R Z4040 u43 43)⟩,⟨(R u85 Z1103 85),Z2135,Z3384,(R u85 Z1103 85)⟩,⟨(R Z1338 u122 122),Z2369,Z3670,(R Z1338 u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u85 Z1487 85),(R (R (R Z2460 u16 16) u44 44) u64 64),Z3780⟩,⟨Z505,(R u37 (R u1 Z1666 1) 37),Z2753,(R Z3973 u15 15)⟩,⟨Z981,(R u101 Z1940 101),Z3178,(R Z4084 u43 43)⟩,⟨(R u85 Z1170 85),(R (R Z2219 u75 75) u123 123),Z3509,(R u85 Z1170 85)⟩⟩,⟨⟨(R u65 Z68 65),(R u14 Z1516 14),(R u57 Z2490 57),Z3831⟩,⟨Z760,Z1732,(R u56 Z2813 56),(R Z3998 u43 43)⟩,⟨Z1033,(R u101 Z1997 101),(R Z3209 u122 122),Z4118⟩,⟨Z1216,(R u101 Z2313 101),Z3569,Z1216⟩⟩,⟨⟨(R u36 (R u12 Z161 12) 36),(R u27 Z1558 27),(R Z2589 u122 122),Z3877⟩,⟨(R u85 (R u65 Z868 65) 85),(R u36 Z1822 36),(R u57 Z2924 57),Z4023⟩,⟨(R u85 Z1066 85),(R (R Z2058 u100 100) u120 120),Z3321,Z4143⟩,⟨(R (R Z1310 u28 28) u58 58),Z2343,Z3645,(R (R Z1310 u28 28) u58 58)⟩⟩,⟨⟨Z405,Z1636,(R Z2645 u123 123),Z3905⟩,⟨Z924,(R u101 Z1898 101),(R u124 Z3098 124),Z4044⟩,⟨(R u85 Z1109 85),(R Z2142 u58 58),Z3433,(R u85 Z1109 85)⟩,⟨(R u27 (R u11 Z1353 11) 27),Z2382,Z3712,(R u27 (R u11 Z1353 11) 27)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1500,Z2468,Z3786⟩,⟨(R u12 (R u11 Z567 11) 12),(R u101 (R u65 Z1692 65) 101),(R u56 Z2767 56),Z3981⟩,⟨Z990,(R u37 Z1960 37),(R Z3182 u64 64),Z4088⟩,⟨Z1187,Z2250,Z3515,Z1187⟩⟩,⟨⟨Z87,(R u14 Z1520 14),Z2541,Z3837⟩,⟨(R Z775 u75 75),(R Z1760 u100 100),(R u63 Z2824 63),Z4002⟩,⟨Z1039,Z2011,(R (R u63 (R Z3232 u59 59) 63) u64 64),(R Z4125 u43 43)⟩,⟨Z1225,(R u101 Z2322 101),Z3575,Z1225⟩⟩,⟨⟨(R Z270 u5 5),(R u63 (R u27 Z1571 27) 63),Z2594,Z3881⟩,⟨Z894,(R (R u36 Z1841 36) u52 52),(R u57 Z2928 57),Z4027⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u121 Z2093 121),Z3328,Z4152⟩,⟨Z1316,(R u14 Z2347 14),Z3653,Z1316⟩⟩,⟨⟨(R u65 Z450 65),Z1644,(R u124 Z2682 124),Z3910⟩,⟨Z930,(R u37 Z1906 37),(R u124 (R (R Z3102 u122 122) u123 123) 124),Z4066⟩,⟨(R u21 Z1131 21),Z2150,Z3439,(R u21 Z1131 21)⟩,⟨Z1431,Z2409,Z3756,Z1431⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u14 Z1506 14),Z2481,Z3792⟩,⟨Z656,Z1712,Z2796,Z3987⟩,⟨(R (R Z1013 u28 28) u52 52),(R u37 Z1972 37),Z3187,Z4092⟩,⟨(R u56 Z1195 56),(R (R Z2271 u76 76) u100 100),Z3524,(R u56 Z1195 56)⟩⟩,⟨⟨(R u65 Z130 65),Z1537,(R (R Z2565 u52 52) u58 58),Z3854⟩,⟨Z813,(R (R Z1791 u3 3) u43 43),(R u56 Z2863 56),Z4007⟩,⟨(R u21 Z1045 21),(R u36 Z2022 36),(R u124 Z3302 124),(R Z4131 u43 43)⟩,⟨(R u57 (R u27 Z1239 27) 57),Z2332,Z3614,(R u57 (R u27 Z1239 27) 57)⟩⟩,⟨⟨Z334,Z1608,(R (R Z2619 u52 52) u59 59),Z3885⟩,⟨Z899,(R u37 (R Z1888 u5 5) 37),(R u121 Z2941 121),Z4035⟩,⟨(R u21 Z1081 21),(R u121 Z2106 121),Z3337,(R u21 Z1081 21)⟩,⟨Z1326,Z2358,Z3660,Z1326⟩⟩,⟨⟨(R u14 (R u12 Z471 12) 14),Z1652,(R u37 (R u21 Z2710 21) 37),(R Z3963 u15 15)⟩,⟨(R u27 Z941 27),(R u37 Z1915 37),(R u57 Z3111 57),Z4071⟩,⟨(R u21 Z1143 21),(R Z2164 u122 122),Z3458,(R u21 Z1143 21)⟩,⟨(R (R Z1441 u76 76) u91 91),Z2417,Z3761,(R (R Z1441 u76 76) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u85 Z1481 85),(R (R Z2456 u44 44) u64 64),Z3775⟩,⟨(R u14 Z478 14),Z1657,(R u101 (R u85 Z2742 85) 101),(R Z3970 u15 15)⟩,⟨Z968,(R u101 Z1937 101),(R u121 Z3138 121),Z4081⟩,⟨(R u85 Z1166 85),Z2198,Z3501,(R u85 Z1166 85)⟩⟩,⟨⟨(R u65 Z63 65),Z1513,Z2486,Z3828⟩,⟨(R (R u14 Z694 14) u16 16),(R u36 Z1727 36),Z2806,Z3995⟩,⟨Z1020,(R u101 Z1988 101),(R Z3205 u122 122),Z4115⟩,⟨Z1203,(R u101 Z2307 101),Z3564,Z1203⟩⟩,⟨⟨(R u12 Z158 12),(R Z1550 u78 78),Z2583,Z3874⟩,⟨(R u21 (R u1 Z847 1) 21),(R Z1813 u100 100),(R (R u56 (R Z2884 u52 52) 56) u64 64),Z4019⟩,⟨(R u85 Z1062 85),(R u56 Z2031 56),Z3317,Z4139⟩,⟨(R u121 Z1280 121),Z2340,Z3619,(R u121 Z1280 121)⟩⟩,⟨⟨Z387,(R (R (R Z1631 u16 16) u28 28) u64 64),(R Z2641 u123 123),Z3901⟩,⟨Z920,(R u101 Z1894 101),(R u124 Z3095 124),Z4041⟩,⟨(R u85 Z1104 85),(R (R Z2138 u44 44) u58 58),Z3395,(R u85 Z1104 85)⟩,⟨(R Z1339 u122 122),Z2372,Z3707,(R Z1339 u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u85 Z1490 85),(R (R (R Z2461 u16 16) u44 44) u64 64),Z3782⟩,⟨(R (R Z506 u76 76) u78 78),(R u37 (R u1 Z1672 1) 37),(R u56 Z2764 56),(R Z3974 u15 15)⟩,⟨(R Z983 u91 91),(R u101 Z1941 101),(R (R Z3179 u58 58) u64 64),Z4085⟩,⟨(R u85 Z1171 85),(R (R Z2220 u75 75) u123 123),Z3510,(R u85 Z1171 85)⟩⟩,⟨⟨(R u65 Z69 65),(R u14 Z1517 14),Z2511,Z3832⟩,⟨(R Z771 u75 75),Z1755,(R u63 (R u56 Z2814 56) 63),Z3999⟩,⟨Z1036,(R u101 Z1998 101),(R Z3210 u122 122),Z4119⟩,⟨Z1219,(R u101 Z2316 101),Z3570,Z1219⟩⟩,⟨⟨Z173,(R u63 (R u27 Z1560 27) 63),(R Z2591 u122 122),Z3878⟩,⟨(R u85 (R u65 Z873 65) 85),(R u36 Z1831 36),(R u57 Z2925 57),(R Z4024 u43 43)⟩,⟨(R u85 Z1068 85),(R (R Z2060 u100 100) u120 120),Z3322,Z4146⟩,⟨(R (R Z1311 u28 28) u58 58),(R u14 Z2344 14),Z3649,(R (R Z1311 u28 28) u58 58)⟩⟩,⟨⟨(R u65 Z437 65),Z1637,(R Z2646 u123 123),Z3907⟩,⟨Z925,(R u101 Z1901 101),(R u124 (R (R Z3099 u122 122) u123 123) 124),Z4045⟩,⟨(R u85 Z1111 85),(R (R Z2143 u44 44) u58 58),Z3434,(R u85 Z1111 85)⟩,⟨(R u27 (R u11 Z1355 11) 27),(R u63 Z2385 63),Z3713,(R u27 (R u11 Z1355 11) 27)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1501,Z2469,Z3787⟩,⟨(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),(R u101 (R u65 Z1698 65) 101),(R u56 Z2768 56),Z3982⟩,⟨Z992,(R u37 Z1961 37),(R Z3183 u58 58),Z4089⟩,⟨(R u56 Z1189 56),(R u124 Z2252 124),Z3517,(R u56 Z1189 56)⟩⟩,⟨⟨(R u65 Z117 65),Z1527,Z2560,Z3839⟩,⟨(R Z776 u75 75),(R Z1761 u100 100),(R u63 Z2826 63),Z4003⟩,⟨Z1040,(R u36 Z2016 36),(R (R u63 (R Z3233 u59 59) 63) u64 64),(R Z4126 u43 43)⟩,⟨(R Z1230 u120 120),Z2325,Z3577,(R Z1230 u120 120)⟩⟩,⟨⟨Z286,Z1582,(R (R Z2615 u52 52) u59 59),Z3882⟩,⟨Z896,(R (R (R u36 Z1842 36) u44 44) u52 52),(R (R (R u57 Z2929 57) u58 58) u59 59),Z4028⟩,⟨(R u21 Z1077 21),(R u121 Z2096 121),Z3331,Z4158⟩,⟨Z1317,(R u14 Z2348 14),Z3654,Z1317⟩⟩,⟨⟨(R Z455 u75 75),Z1646,(R u124 Z2688 124),Z3913⟩,⟨Z931,(R u37 Z1907 37),(R u124 (R Z3104 u122 122) 124),Z4068⟩,⟨(R u21 Z1133 21),Z2152,Z3445,(R u21 Z1133 21)⟩,⟨(R u124 Z1433 124),Z2412,Z3758,(R u124 Z1433 124)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1507,Z2482,Z3816⟩,⟨(R (R Z666 u69 69) u78 78),(R u36 Z1723 36),Z2797,Z3988⟩,⟨(R (R Z1014 u28 28) u52 52),(R u37 Z1973 37),Z3188,Z4093⟩,⟨(R u56 Z1197 56),Z2276,Z3525,(R u56 Z1197 56)⟩⟩,⟨⟨(R Z139 u75 75),Z1539,(R (R Z2567 u52 52) u58 58),Z3861⟩,⟨Z823,Z1808,(R u56 Z2869 56),Z4008⟩,⟨(R u21 Z1050 21),(R u56 (R u36 Z2023 36) 56),(R u124 Z3303 124),Z4133⟩,⟨(R u57 Z1242 57),(R u14 Z2333 14),Z3615,(R u57 Z1242 57)⟩⟩,⟨⟨Z343,(R (R Z1627 u16 16) u28 28),(R Z2620 u59 59),Z3886⟩,⟨Z903,(R u101 Z1889 101),(R u121 Z2942 121),Z4036⟩,⟨(R u21 Z1083 21),Z2112,Z3339,(R u21 Z1083 21)⟩,⟨Z1328,Z2361,Z3663,Z1328⟩⟩,⟨⟨(R u14 (R u12 Z472 12) 14),Z1653,(R u37 (R u21 Z2716 21) 37),(R Z3964 u15 15)⟩,⟨Z943,(R u101 Z1932 101),(R u57 Z3112 57),Z4072⟩,⟨(R u21 Z1144 21),(R Z2166 u122 122),Z3488,(R u21 Z1144 21)⟩,⟨(R u21 Z1449 21),Z2421,Z3762,(R u21 Z1449 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u85 Z1482 85),(R (R (R Z2458 u16 16) u44 44) u64 64),Z3776⟩,⟨Z479,Z1658,(R u101 (R u85 Z2745 85) 101),(R (R Z3971 u15 15) u43 43)⟩,⟨Z969,(R u101 Z1938 101),(R Z3155 u127 127),Z4082⟩,⟨(R u85 Z1167 85),Z2201,Z3505,(R u85 Z1167 85)⟩⟩,⟨⟨(R u65 Z64 65),(R u14 Z1514 14),Z2487,Z3829⟩,⟨(R (R u14 Z697 14) u16 16),(R u36 Z1728 36),(R u63 (R u56 Z2811 56) 63),Z3996⟩,⟨Z1023,(R u101 Z1995 101),(R Z3206 u122 122),Z4116⟩,⟨Z1213,(R u101 Z2310 101),Z3566,Z1213⟩⟩,⟨⟨(R u36 (R u12 Z159 12) 36),Z1553,Z2586,Z3875⟩,⟨(R u21 (R u1 Z849 1) 21),(R Z1814 u100 100),(R (R u56 (R Z2885 u52 52) 56) u64 64),Z4020⟩,⟨(R u85 Z1064 85),Z2046,Z3318,Z4141⟩,⟨(R Z1282 u91 91),Z2341,Z3620,(R Z1282 u91 91)⟩⟩,⟨⟨Z402,(R (R (R Z1632 u16 16) u28 28) u64 64),(R Z2642 u123 123),Z3903⟩,⟨Z922,(R u101 Z1895 101),(R u124 Z3096 124),Z4042⟩,⟨(R u85 Z1106 85),(R (R Z2140 u44 44) u58 58),Z3399,(R u85 Z1106 85)⟩,⟨(R Z1340 u122 122),(R Z2377 u78 78),Z3708,(R Z1340 u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u85 Z1493 85),Z2462,Z3783⟩,⟨(R (R Z507 u76 76) u78 78),(R u37 (R u1 Z1677 1) 37),(R u56 Z2765 56),(R Z3976 u15 15)⟩,⟨(R Z988 u91 91),Z1958,(R (R Z3180 u58 58) u64 64),Z4086⟩,⟨Z1180,(R (R Z2221 u75 75) u123 123),Z3512,Z1180⟩⟩,⟨⟨(R u65 Z70 65),Z1518,(R u121 Z2516 121),Z3833⟩,⟨(R Z773 u75 75),Z1757,(R u63 (R u56 Z2815 56) 63),Z4000⟩,⟨Z1037,(R u101 Z1999 101),(R u63 Z3225 63),Z4122⟩,⟨Z1220,(R u101 Z2317 101),Z3572,Z1220⟩⟩,⟨⟨Z179,(R u63 Z1562 63),(R Z2592 u122 122),Z3879⟩,⟨(R u85 (R u65 Z875 65) 85),(R (R (R u36 Z1839 36) u44 44) u52 52),(R u57 Z2926 57),Z4025⟩,⟨(R u85 Z1069 85),Z2064,Z3325,Z4148⟩,⟨(R (R Z1312 u28 28) u58 58),(R u14 Z2345 14),Z3651,(R (R Z1312 u28 28) u58 58)⟩⟩,⟨⟨(R u65 Z440 65),Z1641,(R u124 Z2675 124),(R Z3908 u43 43)⟩,⟨Z927,(R u101 (R Z1904 u69 69) 101),(R u124 (R (R Z3100 u122 122) u123 123) 124),Z4048⟩,⟨Z1129,Z2145,Z3436,Z1129⟩,⟨(R u27 (R u11 Z1358 11) 27),(R u63 Z2390 63),Z3715,(R u27 (R u11 Z1358 11) 27)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u14 Z1503 14),Z2474,Z3789⟩,⟨Z618,(R u101 (R u65 Z1703 65) 101),Z2770,Z3983⟩,⟨Z995,(R u37 Z1969 37),(R (R Z3184 u58 58) u64 64),Z4090⟩,⟨(R u56 Z1191 56),(R u124 Z2255 124),Z3519,(R u56 Z1191 56)⟩⟩,⟨⟨(R u65 Z118 65),Z1530,(R (R Z2562 u52 52) u58 58),Z3840⟩,⟨Z811,Z1765,Z2851,Z4004⟩,⟨Z1041,(R u56 (R u36 Z2017 36) 56),(R (R u63 (R Z3234 u59 59) 63) u64 64),(R Z4127 u43 43)⟩,⟨(R Z1231 u120 120),Z2329,Z3578,(R Z1231 u120 120)⟩⟩,⟨⟨(R (R (R Z326 u3 3) u5 5) u15 15),Z1587,(R (R Z2616 u52 52) u59 59),Z3883⟩,⟨Z897,(R (R (R u36 Z1843 36) u44 44) u52 52),(R u121 Z2939 121),Z4029⟩,⟨(R u21 Z1078 21),(R u121 Z2100 121),Z3333,Z4159⟩,⟨Z1319,(R u14 Z2349 14),Z3656,Z1319⟩⟩,⟨⟨Z459,Z1647,(R (R Z2696 u100 100) u120 120),Z3916⟩,⟨Z932,(R u37 Z1911 37),Z3105,(R Z4069 u43 43)⟩,⟨(R u21 Z1140 21),Z2154,Z3454,(R u21 Z1140 21)⟩,⟨(R u124 Z1435 124),Z2413,Z3759,(R u124 Z1435 124)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u14 Z1510 14),Z2483,Z3817⟩,⟨(R (R Z668 u69 69) u78 78),(R u36 Z1724 36),Z2799,Z3989⟩,⟨(R (R Z1015 u28 28) u52 52),(R u101 Z1985 101),Z3192,Z4099⟩,⟨(R u56 Z1200 56),(R u37 Z2278 37),Z3545,(R u56 Z1200 56)⟩⟩,⟨⟨Z141,Z1541,Z2574,Z3866⟩,⟨(R (R Z829 u76 76) u78 78),Z1809,(R (R u56 (R Z2880 u52 52) 56) u64 64),Z4013⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u56 Z2025 56),Z3306,Z4134⟩,⟨(R u57 (R u27 Z1248 27) 57),Z2335,Z3616,(R u57 (R u27 Z1248 27) 57)⟩⟩,⟨⟨Z346,(R (R Z1628 u28 28) u64 64),Z2626,(R Z3897 u15 15)⟩,⟨Z904,(R u101 Z1890 101),(R u121 Z2943 121),Z4037⟩,⟨(R u21 Z1085 21),Z2117,Z3341,(R u21 Z1085 21)⟩,⟨(R Z1336 u122 122),Z2366,Z3665,(R Z1336 u122 122)⟩⟩,⟨⟨(R u12 Z473 12),Z1654,(R u37 (R u21 Z2719 21) 37),(R Z3966 u15 15)⟩,⟨(R u27 Z945 27),(R u101 Z1933 101),(R u63 (R u57 Z3117 57) 63),Z4073⟩,⟨(R u85 Z1156 85),(R Z2167 u122 122),Z3491,(R u85 Z1156 85)⟩,⟨(R u21 Z1452 21),Z2426,Z3763,(R u21 Z1452 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u85 Z1484 85),(R (R Z2459 u16 16) u64 64),Z3778⟩,⟨Z495,Z1659,(R u101 (R u85 Z2746 85) 101),(R Z3972 u15 15)⟩,⟨Z972,(R u101 Z1939 101),Z3158,(R Z4083 u43 43)⟩,⟨(R u85 Z1168 85),(R Z2217 u123 123),Z3508,(R u85 Z1168 85)⟩⟩,⟨⟨(R u65 Z65 65),Z1515,Z2488,Z3830⟩,⟨Z759,Z1729,(R u56 Z2812 56),(R Z3997 u43 43)⟩,⟨Z1026,(R u101 Z1996 101),(R Z3207 u122 122),Z4117⟩,⟨Z1214,(R u101 Z2311 101),Z3568,Z1214⟩⟩,⟨⟨(R u36 Z160 36),(R u63 Z1557 63),(R Z2588 u122 122),Z3876⟩,⟨(R u85 (R u65 Z862 65) 85),(R u36 Z1819 36),(R u57 Z2923 57),Z4021⟩,⟨(R u85 Z1065 85),Z2052,Z3319,Z4142⟩,⟨Z1288,(R u14 Z2342 14),Z3644,Z1288⟩⟩,⟨⟨Z404,Z1634,(R Z2644 u123 123),Z3904⟩,⟨Z923,(R u101 Z1896 101),(R u124 Z3097 124),Z4043⟩,⟨(R u85 Z1107 85),(R (R Z2141 u44 44) u58 58),Z3432,(R u85 Z1107 85)⟩,⟨(R u27 Z1352 27),(R Z2379 u78 78),Z3710,(R u27 Z1352 27)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1496,Z2464,Z3784⟩,⟨(R (R Z508 u76 76) u78 78),(R u37 (R u1 Z1678 1) 37),(R u56 Z2766 56),(R Z3979 u15 15)⟩,⟨Z989,(R u37 Z1959 37),(R (R Z3181 u58 58) u64 64),Z4087⟩,⟨Z1182,(R (R Z2222 u75 75) u123 123),Z3514,Z1182⟩⟩,⟨⟨(R u65 Z71 65),(R u14 Z1519 14),Z2537,Z3835⟩,⟨Z774,Z1758,(R u63 Z2823 63),Z4001⟩,⟨Z1038,(R u101 Z2000 101),(R u63 Z3231 63),(R Z4124 u43 43)⟩,⟨Z1222,(R u101 Z2320 101),Z3574,Z1222⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),(R u63 (R u27 Z1566 27) 63),(R Z2593 u122 122),Z3880⟩,⟨Z883,(R (R u36 Z1840 36) u44 44),(R u57 Z2927 57),Z4026⟩,⟨(R u85 Z1073 85),(R u57 Z2070 57),Z3327,Z4149⟩,⟨(R (R Z1314 u28 28) u58 58),Z2346,Z3652,(R (R Z1314 u28 28) u58 58)⟩⟩,⟨⟨(R u65 Z449 65),Z1643,Z2677,Z3909⟩,⟨Z929,Z1905,(R u124 (R (R Z3101 u122 122) u123 123) 124),Z4065⟩,⟨(R u21 Z1130 21),Z2148,Z3437,(R u21 Z1130 21)⟩,⟨(R (R (R u27 Z1363 27) u28 28) u59 59),(R (R Z2404 u15 15) u43 43),Z3752,(R (R (R u27 Z1363 27) u28 28) u59 59)⟩⟩⟩,⟨⟨⟨Z35,Z1504,Z2475,Z3791⟩,⟨(R (R (R Z644 u5 5) u9 9) u15 15),(R u101 (R u65 Z1704 65) 101),Z2778,Z3984⟩,⟨(R (R Z1011 u28 28) u52 52),(R u37 Z1970 37),Z3186,Z4091⟩,⟨Z1193,(R u124 Z2261 124),Z3521,Z1193⟩⟩,⟨⟨(R u65 Z127 65),Z1533,(R (R Z2563 u52 52) u58 58),Z3841⟩,⟨Z812,(R u36 Z1771 36),(R (R Z2856 u120 120) u127 127),Z4005⟩,⟨(R u21 Z1044 21),(R u56 Z2019 56),(R (R u63 (R Z3236 u59 59) 63) u64 64),(R Z4128 u43 43)⟩,⟨Z1235,Z2330,Z3579,Z1235⟩⟩,⟨⟨Z331,Z1606,(R (R Z2618 u52 52) u59 59),Z3884⟩,⟨Z898,(R (R (R u36 Z1844 36) u44 44) u52 52),(R u121 Z2940 121),Z4032⟩,⟨(R u21 Z1080 21),(R u121 Z2102 121),Z3335,(R u21 Z1080 21)⟩,⟨Z1325,Z2356,Z3658,Z1325⟩⟩,⟨⟨(R u14 (R u12 Z470 12) 14),Z1648,Z2700,(R Z3962 u15 15)⟩,⟨Z936,(R u37 Z1913 37),(R u63 (R u57 Z3106 57) 63),Z4070⟩,⟨(R u21 Z1142 21),Z2158,Z3456,(R u21 Z1142 21)⟩,⟨(R u124 Z1438 124),Z2415,Z3760,(R u124 Z1438 124)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1511,Z2484,Z3826⟩,⟨(R (R Z669 u69 69) u78 78),(R u36 Z1725 36),(R Z2802 u120 120),Z3991⟩,⟨Z1016,(R u101 Z1986 101),Z3198,Z4100⟩,⟨(R u56 Z1201 56),(R u37 Z2290 37),Z3550,(R u56 Z1201 56)⟩⟩,⟨⟨(R u12 Z155 12),Z1544,Z2579,Z3868⟩,⟨(R u21 (R u1 Z836 1) 21),Z1810,(R (R u56 (R Z2881 u52 52) 56) u64 64),Z4014⟩,⟨(R u85 Z1060 85),(R u56 (R u36 Z2028 36) 56),(R u124 Z3309 124),Z4135⟩,⟨(R u121 Z1268 121),(R u14 Z2336 14),Z3617,(R u121 Z1268 121)⟩⟩,⟨⟨(R Z349 u69 69),(R (R (R Z1629 u16 16) u28 28) u64 64),Z2630,Z3899⟩,⟨Z906,(R u101 Z1891 101),(R u121 Z2944 121),Z4039⟩,⟨(R u21 Z1086 21),Z2126,Z3375,(R u21 Z1086 21)⟩,⟨(R Z1337 u122 122),Z2367,Z3668,(R Z1337 u122 122)⟩⟩,⟨⟨(R u12 Z474 12),Z1655,(R u37 (R u21 Z2720 21) 37),(R Z3967 u15 15)⟩,⟨(R u27 Z954 27),(R u101 Z1934 101),(R u63 (R u57 Z3118 57) 63),Z4074⟩,⟨(R u85 Z1157 85),(R Z2168 u122 122),Z3495,(R u85 Z1157 85)⟩,⟨(R u21 Z1461 21),(R Z2429 u127 127),Z3764,(R u21 Z1461 21)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
