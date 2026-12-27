import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1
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
private def s2753263 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 125358687682646) (lf 57349) (lf 57349)) (lf 4228243495) (lf 122610110881991) (lf 3293467)) (node (lf 918828892453707908) (lf 105015642742935) (lf 6913040483) (lf 3342667)) (node (lf 12550643867) (lf 175926021685296) (lf 139104127590573) (lf 3441021)) (node (lf 127005875314855) (lf 7315497029) (lf 17114833147) (lf 16912449571))) (node (node (node (lf 4630585349) (lf 138553901154406) (lf 4630585349) (lf 4630585349)) (lf 3288719401) (lf 6376087635) (lf 3195179)) (node (lf 10134659219) (lf 12819341499) (lf 1892455) (lf 3473751)) (node (lf 1335331) (lf 6778560517) (lf 131407143362735) (lf 1179715)) (node (lf 97318121824421) (lf 7449862223) (lf 69826438225983) (lf 139649252048936))) (node (node (lf 2617319431) (lf 3691405331) (lf 2072733) (lf 3522869)) (node (lf 117108525670547) (lf 103916399665309) (lf 15638257893) (lf 3539301)) (node (lf 55528357404677) (lf 6912794631) (lf 1007699) (lf 1597596)) (node (lf 483375) (lf 1712333) (lf 2105599) (lf 117659958689846))) (node (node (lf 73735) (lf 846777897163571364) (lf 1827023) (lf 3522881)) (node (lf 10256777044238822162438) (lf 8523341871) (lf 1941739) (lf 3359091)) (node (lf 1368103) (lf 180325276221448) (lf 3080313) (lf 1597475)) (node (lf 7315365933) (lf 8043744303020015894674) (lf 3449251) (lf 1597547)))) (node (node (node (node (lf 1106053) (lf 136353804124246) (lf 1106053) (lf 1106053)) (lf 7449600047) (lf 122609976533143) (lf 3309861)) (node (lf 13892706439) (lf 855785096552431766) (lf 1876069) (lf 3244369)) (node (lf 12684861595) (lf 680003) (lf 69826438291535) (lf 3383707)) (node (lf 127005875298439) (lf 1679557) (lf 16846119099) (lf 98967321215016))) (node (node (node (lf 78582687194285503361908741) (lf 16912449643) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 11879702697) (lf 1794203) (lf 3326251)) (node (lf 14161207443) (lf 16845889723) (lf 1612349146651181126) (lf 3277151)) (node (lf 811043) (lf 125908377247941) (lf 16040960177) (lf 15302000740)) (node (lf 128104984289447) (lf 16040730831) (lf 1720444884026638398) (lf 116560312827956))) (node (node (lf 4765048839) (lf 12148170899) (lf 1826911) (lf 3473719)) (node (lf 117110136283269) (lf 139100905971885) (lf 15638257833) (lf 3457383)) (node (lf 88255274414894044026257412) (lf 127008023109831) (lf 679987) (lf 15436316774)) (node (lf 1532077) (lf 1728595) (lf 2105593) (lf 15772074038))) (node (node (lf 335881) (lf 846777897163456660) (lf 17114587355) (lf 3342661)) (node (lf 12282159239) (lf 12819325111) (lf 1941613) (lf 3375481)) (node (lf 56628540153895) (lf 12175328519692063703106) (lf 136904835801273) (lf 14228414548)) (node (lf 15906250925) (lf 1531270608053633044) (lf 3383707) (lf 16912449603)))) (node (node (node (node (lf 1204359) (lf 15301697636) (lf 1204359) (lf 1204359)) (lf 11879702671) (lf 999917878962077846) (lf 3309863)) (node (lf 936828446616682632) (lf 136901614297257) (lf 1603340847750594596) (lf 3391829)) (node (lf 846763051944411276) (lf 1728707) (lf 17114718439) (lf 3506559)) (node (lf 1384489) (lf 15906480269) (lf 1711436586065690684) (lf 116559507521576))) (node (node (node (lf 13221568645) (lf 138555109113976) (lf 13221568645) (lf 13221568645)) (lf 11879686289) (lf 1794205) (lf 3326257)) (node (lf 3556941843) (lf 1548349) (lf 128108608413863) (lf 3514795)) (node (lf 1859747) (lf 954875284410613892) (lf 15638077617) (lf 16912613500)) (node (lf 101716168319113) (lf 16040845519) (lf 1153061709118423230) (lf 12080472116))) (node (node (lf 11208351879) (lf 1482805) (lf 1576329145188302926) (lf 3440955)) (node (lf 1237015) (lf 1135011022429913244) (lf 136904835899561) (lf 3244397)) (node (lf 125906229469349) (lf 1035941177349128326) (lf 2056371) (lf 16912711804)) (node (lf 1532067) (lf 6107619411) (lf 3227907) (lf 14227767363))) (node (node (lf 147339658756109) (lf 1396149973036711974) (lf 17114587343) (lf 3424585)) (node (lf 188437) (lf 140200551833775) (lf 13429720636300764741676) (lf 3473785)) (node (lf 56628540137479) (lf 1695939) (lf 136904768684216) (lf 15302156388)) (node (lf 12684992653) (lf 1761367) (lf 3293463) (lf 117661971955796)))) (node (node (node (node (lf 1597587) (lf 139653278580836) (lf 1597587) (lf 1597587)) (lf 16040452263) (lf 16711885015) (lf 3457321)) (node (lf 1543675923) (lf 136351858475176) (lf 1062977070778040484) (lf 3539285)) (node (lf 122056126677134) (lf 6778626117) (lf 17114718383) (lf 1335440)) (node (lf 1333091880732508196) (lf 7449747535) (lf 17249050813) (lf 11275165736))) (node (node (lf 13221666949) (lf 3691421747) (lf 2072789) (lf 3391797)) (node (lf 5704425477) (lf 4094074925) (lf 1071984270166999206) (lf 3391845)) (node (lf 29139809902597) (lf 5839118407) (lf 1153052362329948336) (lf 11275567144)) (node (lf 8560118005452542083208) (lf 184723389923404) (lf 17249067261) (lf 139650057355316))) (node (node (lf 13356032135) (lf 1387137825643986964) (lf 14967038159) (lf 3408193)) (node (lf 5838659591) (lf 4228341815) (lf 893035) (lf 3244399)) (node (lf 125905692565637) (lf 180325276237892) (lf 137454121795762) (lf 12080021539)) (node (lf 4094042157) (lf 14295916691) (lf 3318163) (lf 15301640259))) (node (node (lf 95118293082253) (lf 11437260579116744491030) (lf 2105561) (lf 3162443)) (node (lf 153933104447496) (lf 4228358193) (lf 15906676909) (lf 3219847)) (node (lf 100617059377319) (lf 1053962173398220994) (lf 8389615707) (lf 1335403)) (node (lf 1433647) (lf 1540282755446358086) (lf 3490073) (lf 15772319828))))) (node (node (node (node (node (lf 155653) (lf 126458199326806) (lf 155653) (lf 155653)) (lf 3154436111) (lf 119311441649815) (lf 3326235)) (node (lf 9731956871) (lf 855785096552530086) (lf 106993846205060452603936802) (lf 3359055)) (node (lf 14698127515) (lf 1597507) (lf 130307497500845) (lf 3506557)) (node (lf 127004935774343) (lf 14027432133) (lf 16980598971) (lf 16912769148))) (node (node (node (lf 2483200005) (lf 139653412798566) (lf 2483200005) (lf 2483200005)) (lf 3288703017) (lf 8255168603) (lf 3244331)) (node (lf 10403094675) (lf 16845873339) (lf 61029808365607) (lf 3490135)) (node (lf 303139) (lf 55531042086981) (lf 140203773255855) (lf 1597584)) (node (lf 101716168335525) (lf 7449731087) (lf 1720444884832075870) (lf 100067638165556))) (node (node (lf 4764803079) (lf 92484965266054652776169490) (lf 16980287645) (lf 3359031)) (node (lf 117110136283283) (lf 139100906021045) (lf 136904835916005) (lf 3359079)) (node (lf 55528894275589) (lf 56630687948871) (lf 1007667) (lf 14228357204)) (node (lf 876603) (lf 14027432081) (lf 17249050873) (lf 125356540198966))) (node (node (lf 2751537159) (lf 846777897163571348) (lf 2089183) (lf 3547567)) (node (lf 12282159251) (lf 69823216705591) (lf 1958123) (lf 3391859)) (node (lf 30239724216359) (lf 745549) (lf 3080313) (lf 1335363)) (node (lf 11879686309) (lf 1744981) (lf 3514795) (lf 1925315)))) (node (node (node (node (lf 1204357) (lf 138552827412566) (lf 1204357) (lf 1204357)) (lf 91277957943850287122137102) (lf 999917878962176198) (lf 3326245)) (node (lf 13892968591) (lf 855784546461073558) (lf 59930162520133) (lf 3293521)) (node (lf 103914386137229) (lf 811075) (lf 69826438291503) (lf 3408255)) (node (lf 6715398561535624495238) (lf 15906480325) (lf 9372081034554964132026) (lf 100066832859176))) (node (node (node (lf 9463472261) (lf 16913358972) (lf 9463472261) (lf 9463472261)) (lf 11879702673) (lf 14698569883) (lf 3457327)) (node (lf 14161240211) (lf 12550824091) (lf 1612349146651181094) (lf 3293535)) (node (lf 1351843) (lf 117111747289221) (lf 17248936113) (lf 15436218470)) (node (lf 101716168335497) (lf 14966972615) (lf 141304358756543) (lf 117659824472116))) (node (node (lf 10134560903) (lf 12550856883) (lf 69825364451415) (lf 3506487)) (node (lf 810733704834072708) (lf 139100905971869) (lf 136904835915945) (lf 3506535)) (node (lf 99517413531813) (lf 118211393151111) (lf 1666398938913718322) (lf 1278059)) (node (lf 1925293) (lf 5839167571) (lf 3162371) (lf 136351656640566))) (node (node (lf 92918464454791) (lf 1499191) (lf 140202699579599) (lf 3211591)) (node (lf 14429642887) (lf 140200551866551) (lf 68726792429645) (lf 3408249)) (node (lf 56627600613383) (lf 1695949) (lf 140754200363224) (lf 14362001443)) (node (lf 12684992677) (lf 186922681532436) (lf 3195149) (lf 16913031292)))) (node (node (node (node (lf 1335431) (lf 15772450916) (lf 1335431) (lf 1335431)) (lf 16040468655) (lf 999917328870719638) (lf 3326247)) (node (lf 936845489248256140) (lf 136901614280873) (lf 1603336999258325028) (lf 3424597)) (node (lf 10403111055) (lf 1859779) (lf 16040911055) (lf 3539327)) (node (lf 26940786663461) (lf 1695823) (lf 208915598884924) (lf 117659019165736))) (node (node (node (lf 11074117765) (lf 139654620758136) (lf 11074117765) (lf 11074117765)) (lf 11879653521) (lf 14698586269) (lf 3227955)) (node (lf 5704425491) (lf 4094124085) (lf 127008828350631) (lf 3309923)) (node (lf 1351717) (lf 1026932878448541828) (lf 1153052362330144976) (lf 17046831230)) (node (lf 128105521225897) (lf 16040714383) (lf 1153061708313116862) (lf 15772057652))) (node (node (lf 13355835527) (lf 33538661720085) (lf 14967070935) (lf 3277119)) (node (lf 3691175955) (lf 1135011022429847708) (lf 16712016041) (lf 3309933)) (node (lf 125905424130181) (lf 1035945575395639430) (lf 1859795) (lf 17046929534)) (node (lf 1053944579064430754) (lf 5839151123) (lf 3252619) (lf 14228676692))) (node (node (lf 86321394720901) (lf 1396149973036711958) (lf 1827033) (lf 3457353)) (node (lf 1543675913) (lf 17114325175) (lf 13429788191944845393964) (lf 3506553)) (node (lf 88858040197222780681601030) (lf 1794255) (lf 1153058409375531192) (lf 15435874339)) (node (lf 15906349229) (lf 52232641470535) (lf 3375385) (lf 125358553464916)))) (node (node (node (node (lf 873787397950718084) (lf 15435915366) (lf 873787397950718084) (lf 873787397950718084)) (lf 16040583343) (lf 16711885013) (lf 3506473)) (node (lf 3422724115) (lf 136351858458792) (lf 1044961022799544484) (lf 3359063)) (node (lf 122058542629014) (lf 5167947781) (lf 16040714415) (lf 11275468840)) (node (lf 1333088032240467976) (lf 6375989319) (lf 16980484285) (lf 15771959336))) (node (node (lf 13221798021) (lf 3959857203) (lf 1745053) (lf 3424565)) (node (lf 5704687637) (lf 8389107765) (lf 1044962122311188646) (lf 3424613)) (node (lf 55528894308389) (lf 6912860231) (lf 1153052362061512880) (lf 12080873524)) (node (lf 8560118009301034107016) (lf 1712335) (lf 17249067261) (lf 12214362166))) (node (node (lf 7305658333200028598407) (lf 1387141674136010772) (lf 17114587351) (lf 3440961)) (node (lf 5838921751) (lf 8523341883) (lf 909419) (lf 3285391)) (node (lf 125906229436549) (lf 1477224662940811272) (lf 2039929) (lf 12080930868)) (node (lf 7315267629) (lf 14698602707) (lf 3326211) (lf 15302418532))) (node (node (lf 112710479126669) (lf 105015777091751) (lf 2105553) (lf 3195211)) (node (lf 155037179535378) (lf 516157) (lf 16980484301) (lf 3375485)) (node (lf 96218610196615) (lf 1679437) (lf 8389615675) (lf 1925283)) (node (lf 3288719399) (lf 1540282755446358038) (lf 3522841) (lf 136353669906516))))) (node (node (node (node (node (lf 548871) (lf 14362173526) (lf 548871) (lf 548871)) (lf 7449468967) (lf 122609976631495) (lf 3178789)) (node (lf 11745239183) (lf 855785096552530070) (lf 15504023779) (lf 3178833)) (node (lf 981886983818403986) (lf 565315) (lf 9298226494919463764140) (lf 3539325)) (node (lf 127005875364007) (lf 1712333) (lf 17114816731) (lf 17046683683))) (node (node (node (lf 4630683653) (lf 16643981419) (lf 4630683653) (lf 4630683653)) (lf 1369121227842879528) (lf 6376087579) (lf 3260715)) (node (lf 14161191059) (lf 12819325107) (lf 56631493189671) (lf 3539287)) (node (lf 319523) (lf 55531042021381) (lf 9372022478413690945710) (lf 14228258900)) (node (lf 128104447402149) (lf 100949364644900102929432590) (lf 1720444884832075838) (lf 12080144436))) (node (node (lf 2617434119) (lf 12282405043) (lf 16980222109) (lf 3408183)) (node (lf 99516339626117) (lf 139100906021021) (lf 128108608659625) (lf 3408231)) (node (lf 88253503491431971867082756) (lf 56630687883271) (lf 811091) (lf 14362574934)) (node (lf 10994736881380318609442) (lf 14027432081) (lf 17249050873) (lf 126456051843126))) (node (node (lf 2751537157) (lf 828761849185206420) (lf 140202699612375) (lf 3178821)) (node (lf 14429642899) (lf 69823216672815) (lf 1925347) (lf 3539315)) (node (lf 56628003282983) (lf 647235) (lf 3080313) (lf 1597603)) (node (lf 12685025453) (lf 186922681647172) (lf 3522821) (lf 16643981379)))) (node (node (node (node (lf 1335429) (lf 139652339056726) (lf 1335429) (lf 1335429)) (lf 11879702695) (lf 999917878962176150) (lf 3211559)) (node (lf 114908697043081) (lf 101717107974313) (lf 59930162274341) (lf 3342673)) (node (lf 10537312397) (lf 1614019) (lf 13503516619794991923246) (lf 3441023)) (node (lf 8486285992611741450374) (lf 13758931085) (lf 2072701) (lf 11274838056))) (node (node (node (lf 10000343173) (lf 17046683755) (lf 10000343173) (lf 10000343173)) (lf 97318390276241) (lf 1794261) (lf 3211569)) (node (lf 7748434236364146507923) (lf 16845856923) (lf 1612345298024710182) (lf 3318163)) (node (lf 1368227) (lf 125907840311429) (lf 17248919785) (lf 1925264)) (node (lf 101716705222821) (lf 16040714439) (lf 1153061709118554334) (lf 125356405981236))) (node (node (lf 11208302727) (lf 12282388627) (lf 69825364418639) (lf 3522871)) (node (lf 954848892909928580) (lf 139100905906333) (lf 16712016101) (lf 3539303)) (node (lf 125905692598437) (lf 127008023044231) (lf 2056419) (lf 1925276)) (node (lf 1532079) (lf 6107603027) (lf 3187075) (lf 138550679928886))) (node (node (lf 92918464454789) (lf 34638307680295) (lf 14967038159) (lf 3375433)) (node (lf 14429905047) (lf 17114325179) (lf 68726792429613) (lf 3424633)) (node (lf 30239724199943) (lf 1679555) (lf 140754200363192) (lf 14362632278)) (node (lf 11611185293) (lf 14564368581) (lf 3358995) (lf 17046683715)))) (node (node (node (node (lf 1597575) (lf 136354743648356) (lf 1597575) (lf 1597575)) (lf 12819226791) (lf 14564384981) (lf 3375401)) (node (lf 936845489248256136) (lf 101717040857256) (lf 1603340847750348836) (lf 3473749)) (node (lf 12819062927) (lf 1613893) (lf 16040911023) (lf 1278096)) (node (lf 22542605918217) (lf 5436465223) (lf 208915598770236) (lf 125355600674856))) (node (node (node (lf 13221601413) (lf 139654889193596) (lf 13221601413) (lf 13221601413)) (lf 797232803100295312) (lf 16980336797) (lf 3309875)) (node (lf 46732801122323) (lf 8389107771) (lf 131407143297191) (lf 3342691)) (node (lf 29140078370853) (lf 1026937276495052932) (lf 1153052362330144944) (lf 1277987)) (node (lf 8560118009301034123428) (lf 8781650092566125265038) (lf 1148555359906676926) (lf 136351522422836))) (node (node (lf 11208417415) (lf 1387141674136125476) (lf 17114587355) (lf 3350935)) (node (lf 5838659603) (lf 1135011022027194524) (lf 1117020816129425576) (lf 3342701)) (node (lf 99517413499013) (lf 5436399685) (lf 1859763) (lf 11274616867)) (node (lf 1417261) (lf 14430150867) (lf 3260675) (lf 14362001475))) (node (node (lf 95117487743109) (lf 1396146124410372118) (lf 14967054545) (lf 3490121)) (node (lf 188425) (lf 17114325167) (lf 16980484325) (lf 3539321)) (node (lf 88859811084653856798556166) (lf 1925327) (lf 2056315) (lf 15436374118)) (node (lf 15906218125) (lf 52232641470487) (lf 3408153) (lf 126458065109076)))) (node (node (node (node (lf 1409359877) (lf 15772467302) (lf 1409359877) (lf 1409359877)) (lf 8781505959783715618958) (lf 136354006221012) (lf 3522857)) (node (lf 1812127763) (lf 1531963) (lf 1062975421309026468) (lf 3408215)) (node (lf 122058542629006) (lf 6778691653) (lf 140203773452495) (lf 12080775220)) (node (lf 1333091880732508168) (lf 7449731143) (lf 1153060609606910140) (lf 136350717116456))) (node (node (lf 1105927) (lf 3557187603) (lf 2072781) (lf 3473717)) (node (lf 46732801122309) (lf 8389107757) (lf 1071984270166769830) (lf 3457381)) (node (lf 55528088969221) (lf 6912925767) (lf 1153051262549885104) (lf 12215091254)) (node (lf 385069) (lf 14027448465) (lf 17249067257) (lf 13087719478))) (node (node (lf 1122313) (lf 103916265447589) (lf 1827031) (lf 3473729)) (node (lf 47832446984211) (lf 4228309039) (lf 876643) (lf 3342703)) (node (lf 6641602578041397330052) (lf 180324605132808) (lf 3080313) (lf 12214255651)) (node (lf 4094009381) (lf 14430134419) (lf 3350935) (lf 15436636262))) (node (node (lf 112711552868493) (lf 105015777091735) (lf 140752388292816) (lf 3244363)) (node (lf 155037179789339) (lf 516145) (lf 16980484269) (lf 3391869)) (node (lf 127005338443943) (lf 5436448837) (lf 8523833435) (lf 16643981347)) (node (lf 4228259887) (lf 1540278906820018198) (lf 3162395) (lf 138552693194836))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 15772336214) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 4228243471) (lf 118211661586583) (lf 3227941)) (node (lf 13892722831) (lf 828762948696850582) (lf 8634112179769926238370) (lf 3211601)) (node (lf 10537361557) (lf 581699) (lf 1957999) (lf 3359103)) (node (lf 127005338427527) (lf 15906513101) (lf 17114816699) (lf 17046986878))) (node (node (node (lf 4630814725) (lf 16644923512) (lf 4630814725) (lf 4630814725)) (lf 97318524493969) (lf 1794259) (lf 3309867)) (node (lf 12013723795) (lf 12819325083) (lf 61029808136231) (lf 3211615)) (node (lf 417827) (lf 97926681115943859833552900) (lf 17248936173) (lf 14362476630)) (node (lf 101716705222823) (lf 14027448519) (lf 1720444884831944766) (lf 13087703092))) (node (node (lf 4764917767) (lf 12550840499) (lf 1135026967093543068) (lf 3424567)) (node (lf 117110136348821) (lf 103915996946589) (lf 16712016103) (lf 3424615)) (node (lf 88255274378863047984037892) (lf 98531217821735768159698950) (lf 811059) (lf 15302099044)) (node (lf 1433773) (lf 1712273) (lf 2105597) (lf 12214689846))) (node (node (lf 73733) (lf 846776247694688404) (lf 14967070935) (lf 3293509)) (node (lf 118209782145171) (lf 11732696719070832541742) (lf 2056427) (lf 3252619)) (node (lf 30239321546759) (lf 876635) (lf 141303956054201) (lf 14227767331)) (node (lf 11879686285) (lf 186922681647124) (lf 3547567) (lf 16644595832)))) (node (node (node (node (lf 1597573) (lf 126459138850916) (lf 1597573) (lf 1597573)) (lf 12819243183) (lf 972895731106496662) (lf 3227943)) (node (lf 792713258540826760) (lf 136901614297269) (lf 1603340847750594628) (lf 3375445)) (node (lf 12684861581) (lf 1630403) (lf 13503584176538449985582) (lf 3473791)) (node (lf 8486322024707295297670) (lf 1941709) (lf 208915598884972) (lf 13087604776))) (node (node (node (lf 11074084997) (lf 17047576702) (lf 11074084997) (lf 11074084997)) (lf 11879686313) (lf 2072795) (lf 3309873)) (node (lf 1220629) (lf 9224227824150620029082) (lf 1612349146650951718) (lf 3342687)) (node (lf 1466531) (lf 125908377182341) (lf 17248886961) (lf 16644178040)) (node (lf 128104984289445) (lf 13893165199) (lf 1153061709118554302) (lf 126455917625396))) (node (node (lf 13355786375) (lf 12550824083) (lf 1576312102422495310) (lf 3391803)) (node (lf 954862087049461892) (lf 851282596235411612) (lf 15638241449) (lf 3178861)) (node (lf 99517145063557) (lf 963883583311200390) (lf 2056403) (lf 16644276344)) (node (lf 1925295) (lf 5704933395) (lf 3195139) (lf 139650191573046))) (node (node (lf 92368171745412) (lf 30239992635415) (lf 17114587351) (lf 3408201)) (node (lf 118209782145159) (lf 12819292335) (lf 59930162339885) (lf 3449251)) (node (lf 56628540203047) (lf 1794253) (lf 140754200232120) (lf 15301640227)) (node (lf 15906218149) (lf 972894631594852500) (lf 3277079) (lf 17047249022)))) (node (node (node (node (lf 1335443) (lf 138553766936676) (lf 1335443) (lf 1335443)) (lf 11745419407) (lf 136903762043093) (lf 3408169)) (node (lf 936845489248239752) (lf 136351858475188) (lf 1062977070778040516) (lf 3490133)) (node (lf 12819030159) (lf 5704884293) (lf 17114718415) (lf 1179683)) (node (lf 10920688686960707141640) (lf 6376005711) (lf 16980598973) (lf 126455112319016))) (node (node (lf 11074183301) (lf 1466419) (lf 1745101) (lf 3375413)) (node (lf 3556941829) (lf 68723570860085) (lf 1071984270166999238) (lf 3375461)) (node (lf 55528357437477) (lf 1630279) (lf 1071986469257216176) (lf 1335452)) (node (lf 8560081976655523119240) (lf 1712209) (lf 141304359002361) (lf 138550545711156))) (node (node (lf 13355901063) (lf 1387141674136125460) (lf 1827035) (lf 3375425)) (node (lf 3691175943) (lf 1564735) (lf 1925227) (lf 3211631)) (node (lf 125906229502117) (lf 4765294601) (lf 1728691) (lf 11275624488)) (node (lf 3288703013) (lf 14698586323) (lf 3293443) (lf 14362894422))) (node (node (lf 112709673787525) (lf 1396149973036613654) (lf 1777873) (lf 3539273)) (node (lf 172041) (lf 1144019321196298414) (lf 15906676941) (lf 3187075)) (node (lf 88859811120685952352403462) (lf 1794243) (lf 8523849851) (lf 1925155)) (node (lf 8707709976289488437388) (lf 52232641372183) (lf 3473689) (lf 14227955796)))) (node (node (node (node (lf 2483101701) (lf 136354877866086) (lf 2483101701) (lf 2483101701)) (lf 1450033) (lf 1794139) (lf 3162411)) (node (lf 82814444134824463330082835) (lf 94905178124558541550665754) (lf 1062977070777794724) (lf 3424599)) (node (lf 122058542596238) (lf 5704818693) (lf 140203773452463) (lf 12214992950)) (node (lf 1333091880732491784) (lf 5302181903) (lf 2089087) (lf 138549740404776))) (node (node (lf 1543577607) (lf 3959873587) (lf 1679517) (lf 3506485)) (node (lf 99516339626131) (lf 68723570810925) (lf 1071983720075411622) (lf 3506533)) (node (lf 55528894341157) (lf 5839052807) (lf 1007715) (lf 1278019)) (node (lf 483373) (lf 14027448465) (lf 17249067257) (lf 116560447045686))) (node (node (lf 2751537159) (lf 101716973625493) (lf 17114587343) (lf 3506497)) (node (lf 47832446984199) (lf 8523341879) (lf 1007723) (lf 3482023)) (node (lf 8412490009117514285188) (lf 180325276237832) (lf 3080313) (lf 12215148598)) (node (lf 7315234853) (lf 14698569875) (lf 3416479) (lf 1925187))) (node (node (lf 112711552966797) (lf 101717107859607) (lf 1859683) (lf 3293515)) (node (lf 10537361555) (lf 499761) (lf 15906480301) (lf 3416479)) (node (lf 100616656707719) (lf 7315529805) (lf 8523833403) (lf 16644333688)) (node (lf 7449485359) (lf 1540282755446259734) (lf 3195163) (lf 139652204838996))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x9a241bc33d07f1 0x20e60628155058e 0x9a241dc2450509 0x169a41ec0c5029e) (w 0xf2c1fd483f8aee 0x163c2a083e49083 0x21162a085a69087 0x118408f80570769)) (q (w 0x1ae2109c20f0426 0x2ec12b48478dfe 0x102a425c2391093 0x1c2434d484d88d6) (w 0xffc428c66d109f 0x190a429c33d06ba 0x1bfc37e46438e12 0xb940b1827090ab))) (q (q (w 0x18143118147038a 0x172c2e885cd0ba6 0x153c2d64857800e 0x216e42785f290b3) (w 0x192c2d3854304e5 0x1a8c2f085e30e1a 0x115c1bc485d8d3e 0x15241fd485f88c2)) (q (w 0x218e11c827290c3 0x1c1a432c3cb07cd 0x21a637d88678e12 0x21ae07f80bf0221) (w 0x21b63db84f50f59 0x1ba2437c4810951 0x1c1e2b087070e12 0x21c634d87090d1d)))) (q (q (q (w 0x152a439c6f90cf5 0x74a2f4c5e90dc2 0x1bbc31d46e185ea 0x1b2436f86a090eb) (w 0x21e6321863690ef 0xa1243dc5450925 0x1bfc348487d85e6 0x2206377869290ff)) (q (w 0x168a441c45d0819 0x221e1fc88858a82 0x169a444c5810b39 0x60c02d488b85be) (w 0x17fe37c85fe911b 0x1c2437d488f8d4e 0x224e0a581d29123 0x80e103820304e1))) (q (q (w 0x17c2103c23904b1 0x1ab433f45d98bb2 0x17c60e283690c4e 0x98a44ac17f050d) (w 0xe8c44348978492 0x1774314439f873e 0x1bfc37543a3838a 0x221e2b086298c72)) (q (w 0x151c2494899840e 0x22760f181d29137 0x6a44fc6ff0c71 0x18fa3f3c77f0fce) (w 0x964450c6970d62 0x1b7c34a48a387d2 0x124c1f488a58d7a 0x22a60c084bc914f))))) (q (q (q (q (w 0x31c455c2cb04c5 0xbae17581d2915b 0x15b2457c6b10d2d 0xa4c2b648b18b6e) (w 0x196c37786ec9167 0x21fc375465b8abe 0x22de22e8410916b 0x1adc45cc7090d85)) (q (w 0x22f62ab82869177 0x71245fc54907d1 0xeb429246278c4e 0x230e45a855c9183) (w 0x4b409782870ebd 0x22ae12288aa918b 0x21d612b88750e01 0x9c2463c6ef0e01))) (q (q (w 0x1bfc30b48c985be 0x16242ac48cb8c72 0xda443986d6919b 0x1bbc34f48cf8a1a) (w 0xfe4468c70d0d3f 0x19c6377867091a7 0x191a46ac5810b59 0x9c4323c70d0dde)) (q (w 0x1b9c2e848d78b4e 0x236e003862311b3 0x237616182c903a5 0xda400388d90cf9) (w 0x224e449826491b3 0x99246fc23904a9 0x1bfc33748e1848a 0x151c13848e38d22)))) (q (q (q (w 0x239e11c827091cb 0xb1616282cd03a5 0xbda166c13b0925 0x23a608f8119054e) (w 0x2b22edc5dd0bb5 0x151424745dd8492 0x177c34886b907ca 0xba40f581d28d73)) (q (w 0x91441d826504c6 0x23b6125855891d7 0x1a8a477c84f0df5 0x23ce32588f18d62) (w 0x66244bc0bf112d 0x92c0e948f58276 0x23e606288aa91ef 0x239a47dc5770b1d))) (q (q (w 0xaec42548fd85be 0x240615d825691ff 0xde2481c3cb07f1 0x14ec29a83a709fe) (w 0x36c13b4905861e 0x14ec0f48532920f 0x16cc200856a83d3 0x242e20b856a9213)) (q (w 0x243629981e90a09 0x62a1d5c3ab069d 0x16ca487c20d034e 0x161c0e949118756) (w 0x245647982749227 0x186c33ac6b10ce9 0x17ee2f385fa922f 0xfaa48cc06906bd)))))) (q (q (q (q (q (w 0xc741f2491b863a 0x247e4408700923b 0x13a418a858f07d6 0xf9a490c4990936) (w 0x1a5c491c5930a82 0x18fc2f085e30e02 0x246c3e145e38c76 0x174c2e880068c77)) (q (w 0x178434983e68ba3 0x164c12b87010a92 0x14122e9c2bb0bc6 0xe1e29a853b070e) (w 0x164a2f0c1010235 0xf6c46646938562 0x2336034835c8d2f 0x174a492c31d0f59))) (q (q (w 0xe8c36e45d38176 0x24a62748536924f 0x163a495c31d0f85 0x23dc142492d8702) (w 0x1e8a47bc12d030a 0x2bc1f5492f8176 0x24ce12282609263 0x187249ac2a90ab1)) (q (w 0x179c326461d8bce 0x24de0be81d28c9b 0x190249cc0bb040d 0x236c0e245e78bce) (w 0x236e07a835c8c83 0x24ca49dc4e90b1d 0xa3c470493d82ae 0x150c2f18256927f)))) (q (q (q (w 0x178e2e982bb0176 0x188c0e249418f12 0x163c48f83e68c47 0xf9c2a0858e9287) (w 0x251e29f848e928b 0x74a33ec67d06d1 0x224a4a4c2c70582 0x224e27385510546)) (q (w 0x1bf41f285410b25 0x17d24a5c5df0d22 0x19ba4a6c6390dfe 0x22fc12c494f908e) (w 0x254e33a835892a3 0x98a4aac8470c2d 0xbc0374957806e 0x256e0f5826292b3))) (q (q (w 0x9824aec0bb04b1 0x19ca4afc2370562 0x2ec39d46738dbe 0x258e47183e892c3) (w 0xaba4b2c28f1265 0xa3c41d49678202 0x25ae2a185a692d3 0x21fc2fa496d9192)) (q (w 0x17342e5800692df 0x1736034819a8b97 0xf9a4b8c3371199 0x18da348c5df0d22) (w 0x1b7c30c4973909e 0x25d642d83fc8c33 0x8e448ac91507f9 0x179c4ae497781b6))))) (q (q (q (q (w 0x244e273891292f3 0x2572349c69304c5 0xde24aec123024e 0x4b4487497b8206) (w 0x25f6187834e921f 0x82428682db124d 0x962493c5a30b4e 0x8e413a494d929a)) (q (w 0x2606197849a92ff 0x66a4c1c2bb0b21 0x1e404949858276 0x95c2a18592930f) (w 0x177e2ef86390dfa 0x24a2fec6f70bf9 0x1a44c246398462 0x233448b89848dfb))) (q (q (w 0x3fc056491780d2 0xbb42da40c18182 0x262e2a182569313 0x4624c6c7090c29) (w 0x2bc1f340a38146 0x26461ea840c931f 0xaae15682ab0ab1 0xab618784090755)) (q (w 0xeae1b488730d4d 0xff2204c5871311 0x9e613c887391e6 0xb52479c1eb05a5) (w 0x222a168c2d10392 0x242448842d58aee 0x4b40c582151213 0x25da488c059061e)))) (q (q (q (w 0x174c38e49898796 0xe9c1d780950e4a 0x15ac187841b069e 0x25dc1e587fc8ba7) (w 0x1edc3e6880b0836 0x15d42c0856b0ba6 0x174e02c833702c2 0x16b24bbc87904ad)) (q (w 0x6ac2e9899388c6 0x12c448789111166 0x15aa2e9c059096a 0x174e25885d30832) (w 0xc3c2e9827b1211 0x15b425a84b100b2 0x26243ff45d38962 0x15ac20c841b101a))) (q (q (w 0xe9c29d4909866e 0x15ac1068419069e 0x24243dc88b30316 0x1643e7830f025a) (w 0x12c425a85d302c2 0x2446147856c9213 0x24248bc31d122d 0xcc44c4c031006a)) (q (w 0x96c4658196932b 0xaec4ca849b0266 0x87c11a84f5106a 0x2ec29d81e90a66) (w 0x20643d080690ffe 0xdac1d383af122e 0x106420d834f0ffe 0x1e8448887b90ad6))))))) (q (q (q (q (q (q (w 0x174c4848181030a 0x164187833702c2 0x65e25a84b30962 0x47c08d83af12f5) (w 0x1d4a08dc30f10be 0x12ce3ff834f8876 0x174e24d838b0931 0xfba0cbc5c9032d)) (q (w 0x1c2435b48cb87aa 0x245e2a384909213 0x12a24bdc0690339 0x15ba4cac3fd0a8a) (w 0x10642b749978836 0x266e2aa849c9333 0x1c324cec0850129 0x17242b6499f8dde))) (q (q (w 0x121425d49a1898e 0xd824d2c4c31347 0x231c35d48e391c6 0x26a624a8591134f) (w 0x25924d5c4590815 0x102a4abc24512ae 0xfa24d6c3db08a6 0x1a6a4d7c31d10f6)) (q (w 0x21c41f349b1931a 0x26d623185b09367 0x1b0a4dbc3150939 0x21dc1fe48919122) (w 0x91c0af82609373 0x224425449bb8392 0x15c02c82869123 0x253e4a7835c937b)))) (q (q (q (w 0x26fe284850b0be1 0xd724e0c5450959 0x121425c49c390a2 0xa1410a818c938b) (w 0x4124e3c557117a 0x21c41fe44298852 0x27261e5833d10ca 0x151c35886cb0959)) (q (w 0x9e61fe82790d46 0x123a351c6ef0d75 0x13a42ce46bb914a 0x267e4cf86c6914b) (w 0x217e3d387b310bd 0xfa2364c6df0d91 0x11f24e5c3cb124a 0x117423e49cd8776))) (q (q (w 0xeec22c847c939f 0x1b0e4c686c293a3 0xa1a4c6c337097d 0xa1a207c40f0962) (w 0x1af2258c16101a2 0x130c2b846bd8dbe 0x98c15088f293a7 0x21410e48f384ca)) (q (w 0x15444528494843b 0x125613482630266 0x1bb2452c1850505 0x231e2c986ed918e) (w 0x275e2bb89d58aba 0x1ba24e0c9c107f9 0x15741ff89d9909e 0xcdc25649db867a))))) (q (q (q (q (w 0x15744ec83fa93bb 0x1c1c41f49df8796 0x264620a899093c3 0x278e016802f04d1) (w 0x22d62ae88b507cd 0x200a4f2c4f50b39 0x1a6a4f3c7f50796 0xc741fe84931212)) (q (w 0x227234dc481067a 0x1554130489d841e 0x176e2ed80069213 0x12ea4f4c45b0821) (w 0xa1a4f5c4850982 0xcf413c49ed809a 0x27c6042811e93df 0xb4a175c2f105d5))) (q (q (w 0x56c13242d3839a 0x27d610c828293e7 0x27de2c082f10b5e 0x91441d8215050d) (w 0x27ee24084aa93f3 0x10324adc95b04c9 0x258c1ae49fd88b6 0x2806151855893ff)) (q (w 0x25a330c6630cc1 0x12042564a03878e 0x23aa503c33d140b 0x15dc2c948eb93f2) (w 0x282e04383b49413 0x283612289f711b9 0x283e0268051011d 0x284600880090199)))) (q (q (q (w 0x1b1a509c0550505 0x121425b46c78dde 0x28562bb85a48ddf 0x16cc2d885191225) (w 0x12fc3ee8378942f 0x16b4273854d0b0a 0x10243708a169433 0x153424e46e18a22)) (q (w 0x74c17685b09437 0xc7440b4a1d9226 0xcc0f6815e943f 0x139c2c540338256) (w 0x149627185248b17 0x121a1a8c30f06a1 0xc441f044878626 0xcc6186833087c3))) (q (q (w 0xcd2199c30d0665 0x4b40c54335861a 0x63e096818e8317 0xd4a0c6c12d0319) (w 0x13842824353861e 0x57e095815e8a0b 0x23020aec12b02b9 0x4ac44e48c189c6)) (q (w 0x13ce26c84f2913b 0x5ca278c4d909e1 0x4940bb4173824a 0x5d6092817482ef) (w 0xc9a121c1270485 0xc1c1a34327860a 0x5160918144868f 0x1432287c4db0a1d)))))) (q (q (q (q (q (w 0x1374241450d89b6 0x51e09181468907 0x255a0a4c1230291 0x17144cb4957851e) (w 0x24160e589049443 0xe7a0e8c1d11375 0x136c4df439f889a 0x84610882129377)) (q (w 0x1a109c12310ad 0x173c00345d78bae 0x1e2ea80068b9f 0x27a014c5e50051) (w 0x187c0e2409f8bda 0x179631081c48bab 0x82a0e2c6250389 0x18cc121420b8c56))) (q (q (w 0x90e31a82428bdb 0xa7a30fc64f053d 0x19e41b4429f8ca2 0x189633d83688c43) (w 0xda2315c67f06d1 0x1a0c1d243698d02 0x18ce35a8482874b 0x152a241c6b30905)) (q (w 0x1b942a546358dc6 0x27e384809e8a97 0x187a1d2c7090749 0x1bfc31a461f8dfe) (w 0x82e36f820a8c6b 0xa22fcc6b10bf1 0x1bdc2ea40298cc6 0x188637b86208bab)))) (q (q (q (w 0x173a2f5c6f90bd5 0x1be42f245cf8df2 0x189637c86248bcb 0x183a303c6e70c0d) (w 0x1b9c2f6460f8dce 0x1e36d80068bdb 0x18020e2c6db0389 0x1ab433346018d5a)) (q (w 0x1946356868a8c9f 0x175a331c6ad0d55 0x1ab431545d78d5a 0x182e32a860a8c57) (w 0x184a301c6550c05 0x195431846138caa 0x19563f1801a8c63 0x6a1b8c3710035))) (q (q (w 0xc3400d43118622 0x199e3b0801a861b 0x6a33cc7e10035 0xc3c00d43038606) (w 0xc4e189801a861f 0x6a1b6c36d0035 0x1e3c00d437786ee 0x19fe3ed801a8cf7)) (q (w 0x6a340c7d30035 0x1fbc00d46838fd6 0x1aae3eb801a8d17 0x6a356c7bd0035) (w 0x1e9c00d46b18fba 0x1ad6391801a8d67 0xde200dc7410035 0x1d941bc40198032))))) (q (q (q (q (w 0x3e00783788db7 0x1b6a00ac01506f1 0x1dec32a43798ef6 0x121e09884868cab) (w 0x19e2333c1210ccd 0x1d8c18146798ef2 0xc4e09883128607 0x120a319c1290c65)) (q (w 0x1d5c33d44838252 0x19fe3b8867e8cf7 0x1a0a340c7690d01 0x1e1c34546838f06) (w 0x1aae3b686aa8d17 0x1ac2356c75f0d59 0x1d6c35946b18eea 0x1ad638c86b48d67))) (q (q (w 0xa2200dc7370035 0x13a424e46db91ee 0x1902371c5950dbf 0x4e4372c23d0476) (w 0x1f9a373c25b04ae 0x209c00780150032 0x1be648b82548def 0x9ca37fc1810975)) (q (w 0x1c6638987098c9a 0x1c8e27b83c10a65 0x18a62af862904ad 0xcf43d747418472) (w 0xf4c19f85d08ec3 0x20623b2c3fb07fe 0x53c132478f863a 0x1ef615d873a8f4f)))) (q (q (q (w 0x1f4e45e817f0621 0x12e23ebc85d1081 0xdc13047db8302 0x7460e88247006f) (w 0x1f761e783cd11b1 0x151413481330925 0x211c1f583e5015e 0x22fc12b47e190fe)) (q (w 0x19023f1c89f10fe 0x16c23f5c16502d6 0x74413147ef8b02 0x34c2e841d1848e) (w 0x236605f868090af 0x27ea04ec09d01f5 0x17bc07048f782d2 0x91c4b34007800e))) (q (q (w 0xf7407280ac8bdf 0x245e05f80ff0492 0x34c4dfc24104e5 0x289630c86f09447) (w 0x15241394a278aca 0x28ae0f1815e9453 0x25a516c1690959 0x150c1384a2f80e6)) (q (w 0x1a418e83609463 0x28d60b382749467 0x20bc00780150d15 0x20c03c808e946f) (w 0x1de03b80969473 0x20a242bc0d710ad 0x28ee26c84df0b22 0x164a51ec4df0b1d)))))))) (q (q (q (q (q (q (q (w 0x175c3044a3f8af6 0x58c0ce4a418292 0x39407587e69487 0x7f40ff85a4948b) (w 0xc2418283e4948f 0x99c12282989493 0x13ca526c2691497 0x13ce26c86210d9e)) (q (w 0x7f40fd8a31148d 0x293e31086849463 0x235210ec2ef0439 0xbcc3f74a518b72) (w 0x295626e849094a7 0x237252bc5b90fdd 0x296609684e30432 0x1a0a52dc5470959))) (q (q (w 0x9da52ec0ef01ce 0x28f252fc1fd03f6 0x48c0cd4a3d89b2 0xc8c35c4a61824a) (w 0xad451f4a6389d6 0x299e0348a6094cb 0x13ac1be89470b1d 0x29a602384ac928f)) (q (w 0x12a2535c6bd0de1 0x29a2536c39b0742 0x151c1394a69808a 0x29c616b827094df) (w 0x123a539c5110a75 0x136c2d14a758902 0x15fc2d34a7789be 0x12045344a7985b6)))) (q (q (q (w 0x295626c8a5494f7 0x66a53ec03b0619 0x5433f4a7f8046 0x67a540c00f0032) (w 0x1bca541c13d00ca 0x15941b08a858cea 0x289e513819e950f 0xa2a53ec12b14f9)) (q (w 0xdfc35c4a8981da 0x1b642864a8b86fa 0x136426e848e951b 0x2a462bf85a4951f) (w 0x1bc2549c51711a9 0x2a5e2b18a958d92 0xb2616484fd1111 0x13f604383bf0125))) (q (q (w 0xefc28983490769 0x210a54cc46d010e 0x13c254dc37d06fe 0x143254ec62b0da6) (w 0xaf43204a9f8dba 0x88411186269543 0x14540c284b89547 0x2a9e2dc82c8954b)) (q (w 0x6400780150d55 0x194c1734aa9900e 0x194e1588a0885cf 0xf92555c8551411) (w 0x1b0c0ce4aad879a 0x2ac6190835c955f 0x124c559c9550335 0x66a55ac48102d2))))) (q (q (q (q (w 0x269c2474ab782d2 0x2ae6275837d0b1e 0x120447b839d0959 0xf241f24abb82d2) (w 0x2afe19b8410957b 0xfbc560c3890665 0x160e2c1859c9587 0x1fbc46a821b1439)) (q (w 0x255c0af42c98592 0x26a2562c28f1266 0x26a609b82bd09da 0xcca43dc87b07c9) (w 0xfbc1c48333801e 0x16b42a684b6958f 0x2b2e32686cc9593 0x2524566c2f5142d))) (q (q (w 0x25542494acf858e 0x2556091812914c2 0x28de4178019146d 0x2a3a4b6c86712d9) (w 0x2abc2564ad1908e 0x21f2557c48102d2 0x2b561228ad381da 0x98256bc1170121)) (q (w 0x99256cc12f0256 0xcdc2094adb8aa2 0x154c25d4add81a2 0xac44a54adf8826) (w 0x6a571c7e115c3 0x442572c0c70192 0x9ca573c2670066 0x2b92574c6570c86)))) (q (q (q (w 0x8640c54ae58186 0x121a575c4bb096e 0x23144e3448789ca 0x98a203c26b080e) (w 0x219c2d24037806e 0x2bbe2bb85a295db 0x24a578c5171219 0x2b12579c22b010a)) (q (w 0x229257ac28f141a 0x252413148a585de 0x7bc4b24af7818e 0x16045068af50b3a) (w 0x15aa506c28f0b6e 0x9241334af58b7a 0xc64275848e8493 0x2bee52487d095f3))) (q (q (w 0xd841ac8061068d 0x1afc45783e495fb 0xb740b7827095ff 0x215c0b882749603) (w 0x2c0e31386230bae 0x2c161cc83950951 0x992583c6d70a1d 0xac0494b098266)) (q (w 0x5e4141402b812a 0x2c3627485949617 0x1582587c1df0289 0x2e41f54b118dd6) (w 0x65c25c4b13864a 0x2c562cf84b7032f 0x10b4050800f061d 0x2c5e02b83ef086e)))))) (q (q (q (q (q (w 0x162a156c0570559 0x16fc2b7458b8552 0x2c6e1e588b49633 0x2c7618e8ae31621) (w 0x25a58fc31d06b9 0x55c24c4b2180f2 0x131c2b64b2389f2 0x2c9e374855c964b)) (q (w 0x15b2594c4850931 0x2cb62de8b2b899a 0x2cbe2618485092d 0x19ea4fac21b13e9) (w 0x19ea598c0e301d2 0x6244d24b33817e 0x9145098968966b 0x2cde2e18b2a9427))) (q (q (w 0x14e259cc8b9140d 0x63259dc4e9076e 0x130c2b64b3d80aa 0x2d060ef84f2967f) (w 0x1d9406a80d90bb5 0xe925a1c67d06d2 0x21dc254439f873e 0x2d1643b84ac874b)) (q (w 0x16cc2d889f51225 0xc744534b4785d6 0x2bb437d4b498902 0x213c45c899495db) (w 0x267e4cf85a4932b 0x27ca49ec2c71279 0x3a41434b4b818a 0x106407788b6969b)))) (q (q (q (w 0x12425a7c245137a 0x3145994b518902 0x2d4e38385a49667 0x10841f34b558aee) (w 0x494093827096af 0x2d6e06d83fc96b3 0x2d6c5aec9d90ac1 0x15725afc309060e)) (q (w 0x190c3744a6b94d6 0x9cc5b1c56116c3 0x2d9e242855896cb 0xf925b4c23904ad) (w 0xc1c1ae4b6b90fe 0x14642d94b6d860a 0x266e4cd826696df 0x47a5aecb5d07f9))) (q (q (w 0x14442d6408b8116 0x2dce542856096e3 0x2dd6184830707f9 0x2a162b08a8506b9) (w 0x16ca5bbc1a10971 0x2dee28b8b7988be 0x2df600c800f0605 0x2db25bfc1ef02b9)) (q (w 0x22a5b6c06916e6 0x118c2d9408b88c2 0x2e0620a83ee96e7 0x26d25c1ca970951) (w 0x2e162e2858105ea 0x220a5c3c3bd08f9 0x1af424948838832 0x19d44664b898c7a))))) (q (q (q (q (w 0x21fc57d4b8b8d96 0x106c3ea8b5b0d3a 0x2e3618483070832 0x11f25c7c4c70ad5) (w 0xb7c2d24b918b92 0x2e56261856a9727 0x2e5e20580570819 0x2e66075834b0821)) (q (w 0x2e5a5cdc0bb07d1 0x104a5cec3d5082e 0x17242b54b9f81d6 0x13d424c4ba18832) (w 0x2e96198849a9747 0x2d6a5d3c3bd0e41 0x9ca5d4c35d10a2 0x2eb611c8bab85be))) (q (q (w 0x2e6e18283091735 0x2d925d7c0db04e9 0x84404a4b658a86 0x15844ec8b748423) (w 0x21fc21d8afa93b3 0x2bee39f85610dd6 0x160a5bac01516f9 0x1f7c5ba458389ea)) (q (w 0x2df6107853896eb 0xc025d8c4850935 0x115c5ba4bb385be 0x10fc39f4bb588c2) (w 0x2ee606d8bac976f 0x11f25ddc46308f9 0x1cfa5dacbb7176a 0x17245da4bb78862)))) (q (q (q (w 0x2dd25dacafb0fca 0x2dd65da8bb7174e 0x1c825d3c4cb0ae1 0x1c865da8b750786) (w 0x1f943908b8d0f75 0xaec2ca472195f6 0x2bee15d82548f77 0x2dd61e2807b012d)) (q (w 0xb225c6c96f01f1 0x64426a42c98b72 0x2ede28b853a976b 0x10325dec3510815) (w 0x2dfc24b4bbf87b6 0xbcc1454b7f8936 0x143a5e1c5571783 0x170c2b64bc5840a))) (q (q (w 0x2f262de856c978f 0xa1a5e5c05906a1 0x131c5e34bcd8302 0x117e22f8a92978f) (w 0x2382549c0f104ad 0x99a470c28d02a2 0xeec5784bcf8596 0x9d2578c5c106d6)) (q (w 0x643404bd190c2 0x2f4e3fc8015001e 0x25242f7c2ed0bdd 0x8c411581d31226) (w 0xd34041888c97ab 0xb6404c8640911b 0x19061388b0104ea 0x2f5e0a8824704c1))))))) (q (q (q (q (q (q (w 0xd725aec3cb16b9 0x2f66503833d032a 0x5725edc41b0ad5 0x125c0f58bdd8076) (w 0x12b4102817283d7 0x121437f4bdf8952 0x28e05080a28dff 0x9ca153c2a70209)) (q (w 0x190c06d8be190c2 0x1b9412b4be3909e 0x1bfe26286fe8dcb 0x181c06f8a35028d) (w 0x28d631386230bae 0xafc12a81df0b29 0x152a5f2c855113e 0x19343c087850aee))) (q (q (w 0x36c13a85c50b7e 0xf2c0948127024a 0x2f9e18e84928a97 0x49c57d4be98ede) (w 0xf2c34d4afb8246 0x298630c8a608d37 0x1cd25f5c0e90ccd 0xc744aa4bed817e)) (q (w 0x130c3aa876f00d2 0x26e425649558996 0xf2c4aa8773067a 0x26644cb876b0ece) (w 0x4a409285c91222 0x1cd24aac0d1051e 0x26e63bb81211292 0x2fbe4aa828f13f2)))) (q (q (q (w 0x227433381ed141d 0x1c5c17480bf03a6 0xa1c3bb81210e6a 0x2fbc131895704c2) (w 0x25a414789f9048a 0x2b8c34e41ed92aa 0x49419e84ac8e2f 0x133c3aa49558252)) (q (w 0x283e37a861d14ce 0x1574375884717d2 0x2b8e3be81290246 0x98a3d3c0c90f4d) (w 0x39c06189f91126 0x2252449c28d048a 0x1e9c449866701de 0x121c4aa876b0ab2))) (q (q (w 0x1d5414684c90ee6 0x18d445c8a670792 0x1bac3748a0f0c3a 0x2b8c3b3855d0dea) (w 0x4a409081270aee 0x121e0f6877d048a 0x256c0d282eb0505 0x9143bb812104ca)) (q (w 0x5fc5a641a5851a 0xa340d280c30cce 0x1e9e2438785048a 0x157c37a861d14cd) (w 0x1e9c44ac7551127 0x1e9e3b381ed0efa 0x1e9c06481a51129 0x1e140f6877d0ece))))) (q (q (q (q (w 0xa3444a41a5890e 0x2f9a3d3c1ed0efa 0x1daa571c1290246 0x13143b9895515a6) (w 0x211c45c8ae30ede 0x9142b286eb0dd2 0x1df43d384870f0a 0x1df444a81a503da)) (q (w 0x3b414341a583da 0x1e9e571876e890f 0x224e0f688930ef9 0x7b60f685650ef9) (w 0x2b8c3b388ad0e69 0xa340d28781048a 0x283c3b786eb108e 0x696449875503da))) (q (q (w 0x7b62af8a950955 0xba40e981e5006d 0x199c0a7802d0376 0x27e441d817f17da) (w 0x9143bb8121050e 0x6e2090c28d034a 0xa045f5814f005a 0x696050828d034a)) (q (w 0x15433380c50e69 0x48405081a50506 0xa22090c28d048a 0x38c5f541a585de) (w 0x26e40bc82ef0512 0x9141318265029e 0x2712090c121051a 0x25543b94281830a)))) (q (q (q (w 0x1dde44283fa8ccf 0x48609088930ea9 0x22162b18b6104e9 0x192239ac4410e69) (w 0xa62449c06914c2 0x49446448958322 0x1ac44648ad824e 0x26e61c08358911b)) (q (w 0x27a24e2c4c71741 0x12b40688785066e 0x190c45c82751192 0x283e0948127024a) (w 0x1dcc50786150b99 0x48c0928419138a 0xa4c3aa81210eba 0xb7c32385a4941f))) (q (q (w 0xe2e1c583308c8f 0x2662530c4191631 0x283e50789998b92 0x2a560938125175d) (w 0x283c3b581210eba 0x199e263866695a7 0x15c420d854b0ecd 0x192436486670ada)) (q (w 0x1dac090875d15a6 0x1864533454b941e 0x36c44982748ccf 0x4942a582930eaa) (w 0x1dac090875d024e 0x2d8c54a454b941e 0x4843ae854b0efa 0x144425587729127)))))) (q (q (q (q (q (w 0x4942e085b30a0e 0x224c3b5846f0252 0x22b43c28b5905ae 0x22e4090875d0c9a) (w 0x1df42b086f50dd2 0x28940cd41218a96 0xeb44be454b8ac2 0x2bea456c4b91127)) (q (w 0x283e0908759113e 0x2b4e0908afb0eb1 0x2c66507861714cd 0x15843be82910eaa) (w 0x1d725acca0f0dd6 0x49c0928b59175e 0x2c425acca0f0c8a 0x106c2b84b11941e))) (q (q (w 0x2c443be876716b2 0x299e533875496b3 0x2d644aa87730996 0x1df450786c50c2e) (w 0x144458a4a0f9622 0x22ee45d8ae296b3 0x15c2571cb110ef9 0x21e454a4b118522)) (q (w 0x4843ac81231272 0x2f2254aca0f10f3 0x186453384d30522 0x2b4a533cad30c7a) (w 0x299c3c24ad38c6e 0x49c56985e90aee 0x1d7450783cb0252 0x221c4ae4127952a)))) (q (q (q (w 0x283c093877d0f0b 0x1d62093c1210eb2 0x1df63be81210f0a 0x1dcc3b788bb12a9) (w 0xa442b684cb09a2 0x2574333863c8f0b 0x21e43ae87850eaa 0x199e09087590efa)) (q (w 0x199c09385c50f01 0x10e43c046678efa 0x199c3b381270ebb 0x199e2be8634824f) (w 0x2d623bec5bd1649 0x134c5d04785898e 0x49c20c876a90f3 0x15ac26687a69177))) (q (q (w 0x257431e86bd1176 0x1e9e2e481210eb2 0x22ee2e18b190f01 0x66c24983570959) (w 0x18f445c86190d7a 0x4a409181250c6e 0x48c57d875c8247 0x1334263876f0ee6)) (q (w 0x4843ac88bb1216 0x49c3b587a70ece 0x48443c87548243 0x239a090c1270ed6) (w 0xf1c4e7412396c6 0x49e01d8330824b 0x2b8a094cabf0959 0x48639a87810242))))) (q (q (q (q (w 0x18ca241c30b0905 0xa3c50946338616 0x1cd6075888c8c7b 0x2d3a3aac37515e1) (w 0x4ec44c4759851e 0xb3624082cc8ebb 0x1d9e2b187e30dd5 0xf923b5c14304b1)) (q (w 0x1dbe1e5831d11c6 0x96a3b9c2910ad9 0x167415883e71142 0x1af45ec84928f03) (w 0x1a3c34a88b90ce6 0x1e9e24083cb123a 0x2f42446c28f0add 0x2d6a45dc643109e))) (q (q (w 0x1a419e80f910b6 0xe2409348e381b6 0xff2485c499024f 0xcf44aac3d301aa) (w 0x124410f8b3a92bb 0x19cc35e819f06be 0x134c3b94a0f8c32 0x299e5c482589427)) (q (w 0x12aa54ac0db1391 0x7fc0fe88e591ca 0x2afe19e84a883fb 0x36c07c4ad38902) (w 0x2a064098a8095c7 0x1142578c42f087a 0xff257dc6250d4e 0xf6c2094b19867a)))) (q (q (q (w 0x3741208274964b 0x21fc49683e49677 0x945504b4f90aa 0x21fc1f383e50b26) (w 0x522550c12110aa 0x18140a44b5983ae 0x2ec0598a4096c3 0x66c07c81d70172)) (q (w 0x29060908069033a 0x104a46ac5b711a9 0xaf42c94b6388b6 0x8e457483009713) (w 0x1642084ae985be 0x13c2084baf80aa 0x112c2d14bd18096 0x2d942d24bd98afa))) (q (q (w 0x112c22685f097d3 0x254c3794beb8242 0x8ec42449538ac2 0xf0c1de800e9093) (w 0x294e2dd8a5297db 0x2fbe2b086b90dd5 0x26ea493c121124d 0x48437349bb8242)) (q (w 0x1fae09087ea8dcf 0x173a2e5c1210b95 0x4843ee45cf8242 0x176e09085da8fbb) (w 0x175a2e8c1210ba1 0x48431345d78242 0xe8e09083a28c4f 0x1752311c1210c45))))))))) (q (q (q (q (q (q (q (q (w 0x4842f245d58242 0x71609081c48bcb 0x1a3b2c1210ec9 0x4842f840078242) (w 0x2a8e0908aa28be3 0x2c0a42bc12110ad 0x4845a14b038242 0x190609086409687)) (q (w 0x28d2372c1210dc9 0x134458841218242 0x2c462e18a12946b 0x12b25f8c5d70c4d) (w 0x131425c4bf38682 0x5ca5fac4850302 0x1f320b9c6230c1e 0xda2307c7cf11aa))) (q (q (w 0x151c2554bf78bb6 0x1ba432688b904ea 0x39c2064bf98dea 0x4ec12c4bfb87ba) (w 0x24de096893697fb 0x127a4a7c94f091d 0x7341674bff82b2 0x71417342cf838e)) (q (w 0x3006146893285cf 0x300e0c1834d0975 0x2fda602c2eb0b69 0x1f741f44c07862e) (w 0x1f7c26b887f14c6 0x26360b0898c9813 0x302e11c80db04e5 0x303627084e70b39)))) (q (q (q (w 0x204a607c161097d 0x130425c4c11893e 0x305609d819e9827 0x139427181af16ed) (w 0x12e402c84b6835f 0x305e27284e316ef 0x138c0c489bd097d 0xd345cf4c1989ca)) (q (w 0x158c512819c973f 0x306e606882a944b 0x26da60ec16911cd 0x19d40cf83610266) (w 0x158c37a86f30c3a 0x3e24dbc4e509c2 0x17ec07c4c1f8176 0x308e0b4819c9843))) (q (q (w 0x2cf61418b3d0509 0x15623d3c31d0f4d 0x309627284e707aa 0x2892613c3370979) (w 0x5840c0879b00d2 0x289627284e30972 0x30a641584430e99 0x125a615c0390661)) (q (w 0xfea5eec49917ba 0xf1c2994c2d81ba 0x30be27084e30b92 0x139427383c90ab1) (w 0x209c10f8a249863 0x62c0e58235185e 0x139425c81cf182e 0x14c4744a2589c6))))) (q (q (q (q (w 0xc746084c3380ae 0x306a608c4e1062a 0x1e6a60dc2b10576 0x303c0ce4c3580d2) (w 0x87c27284e3186a 0x209c2af86f50c3a 0x25c4512879b098e 0x157c3798675063a)) (q (w 0x130440984c7104e 0x1d324b8c79b144a 0x25c64b887f90876 0x28962658565104d) (w 0x1f6e27284e30fb5 0x1bd4374864d12d9 0x1952607c56112db 0x9a43a680c5017e))) (q (q (w 0x16d416b83010562 0x60c10f84e309ce 0x19564b881a1034e 0x232261ac23704c1) (w 0x19544178bb312be 0x87c0b081a70342 0x1bd4326866112e2 0x19565148b5a8343)) (q (w 0x213c37a864d01b6 0x68425c495f8dd2 0x1d320d0c4e509c6 0x30de15d882b0882) (w 0x198410f8c398602 0xb7c2da882e9877 0x30f627184e705ae 0x68437a8c3b0f65)))) (q (q (q (w 0x236a0d0cc3d0ac2 0x1d3422187f9063a 0x8e415d82731056 0xd344af88068887) (w 0x1dec41e80bf061e 0x1ecc134874d066e 0x6bc25f83370886 0x6cc0d484e509c6)) (q (w 0x204c37986750c9a 0x198418082b1098a 0x25c40d08a250dea 0x1eca0d0cc3d043e) (w 0x10644be41af986e 0x305c25b81a70ae2 0x68441384cb0972 0x25c4272837509c6))) (q (q (w 0x110e45e840c8343 0x1dee0d080ed0f91 0xc743758c370fc5 0x1ecc3fc855d0176) (w 0x2f342218245082a 0x204c0d981810ef6 0x132c41384e317ea 0x25c40d087c90fb6)) (q (w 0x1ecc3308c388ef7 0xa2412286f505ae 0x15c60c88db8aba 0x6cc413877b12fa) (w 0x6043ed84bf0996 0xdd427181a10f92 0x6864b8821f09ca 0x20bc18085ab1835)))))) (q (q (q (q (q (w 0x91416b87b30b4e 0x25c410f8bcd0512 0x1f222d5c1a10892 0xffc2a085ab01b6) (w 0x1984427886707f2 0x209c2ae86f50dd2 0x11244b884cb0366 0x1640d082ad066e)) (q (w 0x16425c834d100e 0x25c22d5c4e509c6 0x11bc0d0477b8992 0x20bc16f8c0e944b) (w 0x5840d08449144a 0x289627184e50972 0x69c5128571104d 0x1394271877b0972))) (q (q (w 0x28960d0840112e2 0x6cc41388db081d 0x1f240c087db0996 0x25f42008405144a) (w 0x87c1ba82ad0b56 0x12f20d0c1a112e2 0x12da156c4e30ef6 0x139427182ad0352)) (q (w 0x1cb20d0c1a112e2 0xaec61441a98466 0x94e12983ea855b 0x2c62200c3f704ed) (w 0x3b4144440581a2 0x8ec11e87ea881f 0x6a461782348b57 0x2c123bdc1cf0396)))) (q (q (q (w 0x1a2440983b90902 0xc541be85d1093e 0xd740b58133004e 0x257448c819d033e) (w 0x87c3ef84e100d2 0x1a260d0881d067a 0x22e442786f50c3a 0x157c37986750dd2)) (q (w 0xb6c5c485e48fb7 0x2a6c1dc8b550d0e 0xd741b0833b094e 0x67c0b281331822) (w 0x10543fc8069033a 0x87c26b87db100e 0x21fc37a861d0aee 0x1bcc33a86eb10aa))) (q (q (w 0x1f6e0d0881d0abe 0x236e19b80ed0821 0x1fe41ea8b971779 0x4cc46d835d1822) (w 0x1a4611819f0f92 0x187410f837508ba 0x157c37986750dea 0xdd641381a1103a)) (q (w 0x18741ba8689100d 0x1ba445c884f0dea 0x1f6c2af86f30cea 0xf1c29985c71056) (w 0x1dec41384e309c2 0x1e6c0e781cb046a 0x296c46443758352 0x22e437a864d02d2))))) (q (q (q (q (w 0xc7416646898dd2 0x1f6e068828a8ef7 0x170429948db85ae 0x25c627084e3078e) (w 0x27061a280df1381 0x8d41ba8971105d 0x72e0e781cb0352 0x163a0e7c6070c45)) (q (w 0x14bc0e543758af2 0x289617989b492e3 0x264a52dc2d716e5 0x25c627184e712e2) (w 0xc8418c85091685 0xfe42498ad307a2 0x185435088471172 0x4ec0cf8a0f0c2e))) (q (q (w 0x138c14787b300d2 0x20bc10f87df09ae 0x1204297879b12e2 0x72c19e84cd1026) (w 0x2aba507c1a1103a 0x68440e821f00d2 0x283c224847c9687 0x1e6c2b48b430f92)) (q (w 0x133440985310a5e 0x68440e81cb067a 0x265c3d387f88a63 0x204c297879b0a62) (w 0x68440e81cb099a 0x309411b82548a63 0x211c3bd87f9055a 0x4ec0cf8617113e)))) (q (q (q (w 0x204c0d0881d043e 0x1a42988807099a 0x22da156c1cb0f36 0x1854321827701a2) (w 0xb7c557819d066e 0x15bc14787c902d2 0x106403482ad0f66 0x13344098531100e)) (q (w 0x207410f879b0a5e 0x25c441781cb0342 0x1f22156c1cb09a6 0x103e16b82df081e) (w 0x104a298c3cb1239 0x30d22b7c0ed117a 0x66415887b30266 0x18745d988c9183a))) (q (q (w 0x159437a86610c9a 0x25c441782df043e 0x1e6c0b482ad104e 0x1dee0d0881d0352) (w 0x9ac3bd81b30531 0x2d5a3bdc2ad0396 0x1ecc4dd8267015e 0xaec15a8b55169e)) (q (w 0x16743fc882b0aee 0x139c2ab83c907aa 0x68440e87df09c2 0x25c441782ad104e) (w 0x77409982b110fe 0x22f6034819e916f 0x1ecc1228559116e 0x279441589e10576))))))) (q (q (q (q (q (q (w 0x68427284e709aa 0x1874375877b0f92 0xac40e5852f0f36 0xab4413821f0602) (w 0x1bd43308971105e 0x22de122829a89cf 0xb5c20780ed0516 0x25c441782ad09ce)) (q (w 0x6ba273c77b0f92 0x103c1808487048a 0x1bd433084e70366 0x25c441781cb043e) (w 0x209c2af877b0f92 0x213c58c41af855a 0x1fe20d9c5650dd2 0x112c4dd843b169e))) (q (q (w 0x278415e82b516aa 0x1d34606882b0aee 0xa2c16b83010562 0x87c3ef8c31080a) (w 0x198429781a1103a 0x1ba442786eb0dea 0x72c0d788070aca 0x25c441782ad104e)) (q (w 0xcf44af8560880b 0xab44038827103a 0x1f2416f81a1035e 0x10164b8882f080a) (w 0x1a244b6864d0801 0x10060b482df0dea 0x2644ed440f8aca 0x18c25785d10b42)))) (q (q (q (w 0xc5419e835d032a 0xb844098623093a 0x4e409d813505b6 0x95412b83010266) (w 0x1f2412287b31836 0x19842f388b90cea 0x1bd437486f30802 0x135c3cd852f0aca)) (q (w 0x87c3ef84e509c2 0x209c0d0881d0396 0x201c4b8882f055a 0x6a42028237035e) (w 0x5844bd879a8133 0x1bd430e821f0132 0x209a04cc1a90aca 0x164204cc099055a))) (q (q (w 0x175c30841a18aee 0xf1c39641a997be 0x138c0e5c539035f 0xab62e4809909c2) (w 0xb5442e88610e31 0x2472200c2df01b6 0x952202c58f123e 0x14c1a844878276)) (q (w 0xfa2297c11f09cf 0x2c45814719863a 0x2c3c247472d816e 0x6bc29b477b8926) (w 0x1ece04c84e109c6 0x1f2605d831d0fc5 0x3022403c2bb13ad 0x19c03080f70676))))) (q (q (q (q (w 0x217618e836106b2 0x21743fcc43b0ff1 0x1bac37986750e9a 0x217615688270ac2) (w 0x2ab248fc6090289 0x112c1fc4971863a 0x1fe2507c33d07a2 0xee4343862512e2)) (q (w 0x2be442e8b050e9a 0x133c40e88130902 0x1f7c26b87b30992 0x22e4375884710fe) (w 0xab441385610dd2 0x21762ea86ce8f67 0x2d5409984a70335 0x26dc18a82fd093a))) (q (q (w 0x1394270891906c2 0x1bcc33a86f50c3a 0x1a415688270ac2 0x1a1c5568624936f) (w 0xd5419d8aaf8772 0x275a1aac7df09ae 0x1274099819f05fe 0x2a6c1aa835d062a)) (q (w 0x1bd430e84e509c2 0x19d4375885510fe 0xab441385610de6 0x13543a689b70ff2) (w 0x14dc03482ad0942 0x264417879b035e 0x67a1aac4e109c6 0x28224dbc1370446)))) (q (q (q (w 0x12fc0b0897b05fe 0x21542728919066e 0x187437986750dd6 0xab441385610dea) (w 0xee2272c4e3103a 0x2a6e1ca8a4f949e 0x135c18e8971119a 0x13944a387f90fbe)) (q (w 0x207426088130e9a 0x1e6c0d7853706aa 0x211c42a86750f66 0x158437586f310fe) (w 0x138427185c1105e 0x6be15688270132 0xf6412680e30181 0x4f419284928183))) (q (q (w 0x138c0d781ca855b 0x20aa0d7c09909c2 0x138c0e581af0b8e 0x2a4204cc09909c2) (w 0x8141d141af85b6 0xd5603483608397 0x135e31181670ba1 0x277c270c0f11635)) (q (w 0x35406c85da89c7 0x1d36146883a89cb 0x17423cdc05712f9 0x179430647b3867e) (w 0x1fe615d8a088fbf 0x26423efc7df02e9 0xb6c313481381da 0xf2c5a7481d85c2)))))) (q (q (q (q (q (w 0x20ae0b08276904f 0x12aa32dc65b0601 0x64c473482f8a7e 0x5c44e041938602) (w 0x2a460b58bf29383 0x1742587c31f07d5 0x36407c4b43817a 0x1240ce4bbd80be)) (q (w 0x294e2318a52979b 0x13942ed834507f9 0x14410b818c97e7 0x85e5e082f3023e) (w 0x27625e0c32307c9 0x11044104c0981e2 0x118c10b4c0d8e92 0x303e1ce8aee842f))) (q (q (w 0x2f32608c3cb0e31 0x13942ed83fd00be 0x305e2e085b2979b 0x3066288846305e6) (w 0x275260dca650c45 0x1a341dc4c258af2 0x21fc2984c298bb6 0x30c62b18c2f8dd6)) (q (w 0x6fc0e08c1b0f3d 0x176c4b88368837f 0x306e27685908383 0x67261ac87f0e31) (w 0x59c02f827705fa 0x67c0fd817682cf 0x17c07c4c378336 0xff4024819a9873)))) (q (q (q (w 0x164202fc0d900be 0x6f40bb4c3b8af6 0x30dc5ac8149033a 0x1834304833d02ef) (w 0x2e407985cf0bae 0x187461882511636 0x36406a80db0dea 0xf2c1fc830713be)) (q (w 0x30f62b186e9109e 0x2f342ed8b5900bd 0x18240bb4bcd8c16 0xcfc2e785d70c1a) (w 0xda20bbc069067a 0x5dc1fe4c3f862e 0x213c05c80b313b2 0x158c37a861d0dd2))) (q (q (w 0x136c61f41778796 0x219c22582df17d2 0x213c1fe839b13b2 0x30fe1e585630dd2) (w 0x8fc5518b09033d 0x18cc2eb85e9046e 0x108c034833d067e 0xa6461f845106ce)) (q (w 0x2bc2ad817704d6 0x1abc61e83fd0736 0x2cc27089d9179a 0x1ba44278b1b0172) (w 0x94461886f50c3a 0x158c375887f07ca 0x2d640ce43678796 0xd5c07c4b098336))))) (q (q (q (q (w 0xd5e1e583e907fa 0x1e841218a53037d 0xda4211844b0bd2 0x175c2ed85d10906) (w 0xf2c3c5833d067e 0x6fe1cd87990f1a 0x25243cf81f91541 0x8dc11f82630596)) (q (w 0x120c1b484230bd2 0xcf419f85d70bb6 0x156c0df826b0532 0x1e643c682510796) (w 0x2641cd88550eae 0x120e2538276837f 0xc5c0df4b5997d2 0xf2c42783fd1082))) (q (q (w 0x2e405786eb1862 0x138458d87390166 0xf941b385630dd2 0xf2c2b186eb10fe) (w 0x136426f8982837f 0x90e2eb824286cf 0x2ec0788c3102ed 0x258422087b682ef)) (q (w 0x209c1b444e18176 0x30f6225844d0aee 0x29020bbc1771635 0x299419f8aa102c6) (w 0x2d6c1cd84510846 0x138461e817701b6 0x1ec437588550bf6 0x138c6188bcd0d5e)))) (q (q (q (w 0x1ba442780bb0f4a 0x6fc2b186f50c3a 0x5de1e58b1b0166 0x21fc1e580b907cd) (w 0x5de0bb85630dd6 0x138615c813f04b5 0x1e24520c0bb07cd 0x158c1e586eb10fe)) (q (w 0x306a0dfc177037e 0x8fc3134aa1857a 0x306e15a8c3a979b 0x2fde18f833917ed) (w 0x29fa61fc1890975 0x8c0cf4a7f803a 0x110439e401d803a 0x310e52783609883))) (q (q (w 0x311626f84dd0bd1 0xda261bc60d186d 0x76c0cf4c478afa 0x8e409a82129893) (w 0x20c02d42138276 0x130428886ee80b7 0x313622087469897 0x1d2a01fc03f06bd)) (q (w 0xcfc5fb4c4f8882 0x4b41414bf7862e 0x14446094c51825e 0x18c1ae4c13890a) (w 0x5a42574c53867e 0x315e260849698ab 0xd6206ec0dd137d 0x121462b49bf872e)))))))) (q (q (q (q (q (q (q (w 0x1eb43d7886d18af 0x74e04c81d298b3 0x23aa36dc0990db5 0x2641c348eb8132) (w 0xb1604c82c4870f 0x46a4a4c0991291 0x264486411b8132 0x1b8604c86e0921b)) (q (w 0xbaa44ec0991139 0x26446e42eb8132 0x287604c8a1c91bb 0x52007c099001d) (w 0x26400c40158132 0xb2604c82c88033 0x2b3a563c099158d 0x2641994acf8132))) (q (q (w 0x2bde04c8af68667 0x283258bc099162d 0x2645a34a0d8132 0x2f5604c8bd4968f) (w 0x30125f6c09917d9 0x26449b4c058132 0x24de11f85e88133 0x1dd262dc1df0291)) (q (w 0x4b43b887871826 0x24de2bd893698bb 0xa2262fc00f0d65 0xb743134c6181d2) (w 0x5de0c8817698c7 0x2a3a632c87f1239 0x643564a8f863a 0x643414c67801e)))) (q (q (q (w 0x6400a86b098d3 0xcdc1fe4c6b801e 0x22d605d88b498db 0x2c624dfc39b137d) (w 0x5462f4c6f90e2 0x13e424c4c5f8032 0x31ce267814d18e3 0x31d6097812b04c9)) (q (w 0x53463bc4f9093d 0xac43714c79899e 0x3c00c867a8dc7 0x2dbe17a8b6e98f7) (w 0x2f7a63ec2f503a5 0x1eec3e64c7f94d2 0xbec5b24c818f46 0xe0442a88270b2a))) (q (q (w 0x2d961e5887f07ca 0x6fa641c54304a9 0x1c8457d4c85851a 0x12941d18632990f) (w 0x2cec31a82dd0916 0x2d9204dc09b01ba 0x3cc1af448b81b6 0x2cee1cd839707fa)) (q (w 0x19d4374884f190e 0x2c6c1e5855d0de6 0x1f0c0a8899a96cb 0x309427482b1185e) (w 0x2c6c0578b6506ea 0x21fc1f2831510aa 0x6fc1e5855d0dd6 0x213c1cd8b5a9337))))) (q (q (q (q (w 0x2d961e5855d0dd2 0x174436881c109e1 0x26c17d82770092 0x30945c480db07fa) (w 0x2d9457d842306ea 0x1934390899b0137 0x94374884f0dea 0x2c6c1e5887f07ca)) (q (w 0x1574375885514ca 0x1bac43f83e5062e 0x2ec20e0c3cb0aba 0xcf441086d1898a) (w 0xc54618881702a2 0x2d6c375887f07ca 0x7043e681770f3e 0xf2c2ae86e9109e))) (q (q (w 0x3c00a8c688383 0x12a426287c49337 0x1f0c1cd83a1093e 0x954099848d15f6) (w 0x164c61285430a7e 0x1e8c64082bb09d2 0x179c39081770f16 0x1ba445c88550dea)) (q (w 0x1bac43f83e5062a 0x12361e581c10aba 0xf9c1f280250135 0x215453283cb10fe) (w 0x1bd43268721091a 0x157437586e9109e 0xe042458c808137 0x21fc1f288550136)))) (q (q (q (w 0xf2c0e0855d0dd6 0xacc15c86268137 0x123605d87b68917 0x1bac43f83e70136) (w 0x26e1e581c10aba 0x1ba44278b3b15f5 0x21fc52486f30cea 0x2c6c1e5855d0dd6)) (q (w 0x52c2e08b468383 0x20642ca82b104d2 0x704191838118ea 0x2bc22481bf11c2) (w 0x21fc1f288551636 0x9141e5855d0dd6 0x1a4a0e0c09b190a 0x91464281c10846))) (q (q (w 0x215458d80af0136 0x24920e0c55d0dd6 0xf2c43f83e50912 0x2c6c2ae86eb0176) (w 0x2c643d743238382 0xf2c19b83f70dfe 0x3c41fe43818f5a 0x6fc05d83230702)) (q (w 0x1574374884f0136 0x7060e08b1b0796 0x2c6a191cc830b25 0x30c440b88e1015e) (w 0x5dc0e0879f0136 0x1bac43f8a408137 0x70404d855d0f6e 0x1b443a4409b8796)))))) (q (q (q (q (q (w 0x11043a38151067a 0x26c62083cb16b6 0xf9418a86e9109e 0xf2c2b186eb10fe) (w 0x2d1a0dfc1bf1862 0x256c3a9812b0b76 0xf9c05788ab04ca 0x32142b186eb10fe)) (q (w 0x11241e581bf048a 0xcfc1fe41bf8136 0x120424940df81be 0xe0622089608383) (w 0xf9a211c0bb0f59 0x158c375887f0702 0x26e04d83cb037e 0x1b420dfc5070b65))) (q (q (w 0x2a5c4fd438182a2 0x1a4e042808e8b2b 0x1b46114822f03a5 0x74a455c1511801) (w 0x2f7a470c2ef05d2 0x3002306c60d0902 0x543594a418296 0x6400a801a9493)) (q (w 0x26c2714a97801e 0x138e62087cc8137 0x4fe15c813f04a9 0x319a58dc01518f5) (w 0x4cc24d4b3b802a 0x2ec6100817496cb 0x14d25efc31f06b9 0x21b63d6886d099e)))) (q (q (q (w 0x2a7a603c31f180d 0x129c10281750c26 0xb7c2d4896d073a 0xfe4023886702ee) (w 0x1574374884f0796 0x176a4b6c09b13be 0xf92612c0b30172 0x21fc1e580b317ee)) (q (w 0xc1c225855d0dd6 0xf2c1fe83570136 0x1bac43f86f50bf6 0x30be2ae86e9109e) (w 0xfa4182c305180d 0x35406c80f11863 0x1bac43f83cb185e 0x26c226844b0aba))) (q (q (w 0x21fc1e583e4985f 0x199a633c55d0dd6 0x2fdc27282430c66 0x319c06a831f063a) (w 0x219c53c86eb067a 0xf2c1fc8047060e 0x277c2ae86e9109e 0x30bc4b6809b185e)) (q (w 0x18ce0ef82548137 0x178647085e103a5 0x22d2333ca470601 0x51a04dc09b0796) (w 0x96412b88b583ba 0x604255881a92db 0x277e26e84db02c2 0x1bfc408831d091d))))) (q (q (q (q (w 0x136c26c8abf1036 0x5dc04d879909ba 0xc741c08810985f 0x137426d8abf1036) (w 0xc540bb809b0f32 0x13642c7438187d2 0x137c2b186eb10aa 0x29544084c678136)) (q (w 0x1d2a52ac13302a2 0xe0405782670596 0x22e443f8c671052 0x137c31a82370dd2) (w 0x211c52a84dd0796 0x1e643d885630dd6 0xff21c0c09b02ee 0x211c61783370fb6))) (q (q (w 0x1f1c4ef8237109e 0x137c37586350472 0x22e41c084dd0796 0x26c0bb87990dd2) (w 0x294c41685a505ae 0x20a4374886709b6 0x18d411c87c71306 0x1bac42a84dd0796)) (q (w 0x136426f83810aba 0x24fc3bf409b8136 0x2c2a0bbc12b0eb6 0x98c4ad894911c2) (w 0x38c3f34381848a 0x21dc50347db81d2 0x22b425d49df9632 0xd7252ac4cb115b)))) (q (q (q (w 0x38c00d4b0b8cde 0x21bc43b8b18985f 0x2f2243bc7af0ec2 0x13442b84c6789a2) (w 0x26c0bb83808ae3 0x23844a48a408703 0x5fc3ed828905de 0xe0405f80c50fce)) (q (w 0x1d3a1c0c09b0efe 0x284a1c0c3810136 0xe061c08a418b92 0x31a613188dd11e5) (w 0xe0404d8a410f69 0x31ee265856c8703 0xe04148828d0f69 0x89c39743818136))) (q (q (w 0x207c38b8b189903 0xc7404d83cb0992 0xfa406f8c248e2f 0x192c43f8c3d11e2) (w 0x2faa641c3cb0c8a 0x2bc4534c85847e 0x321e13082630266 0x1bda644c5150971)) (q (w 0x10fc1dd8c8b8862 0x31b425e4c8d88fa 0x207c35b8515109e 0x6d4099869b0926) (w 0xc7404d83cb0e2e 0x26c3bf89491902 0x1c5e5c683e88a2b 0x151c0b08515190d))))))) (q (q (q (q (q (q (w 0x320c1398277046e 0xf2c18e80db0802 0x26c3e5872105be 0x145604d874f0702) (w 0x1bda5c6c5c11919 0x2e32636c3bd0786 0xf8c640c463083a 0x26c643c83307e2)) (q (w 0x74c48985ee991f 0x145628a8c8e8bdf 0x2d6a640c3f11901 0x14543a74b45968a) (w 0x118437b45158136 0x324628d8538991f 0x20c4649c4410e9d 0x247264bc09b192b))) (q (q (w 0x325a637c3cb18de 0x118c60b45158a2a 0x207c4f782df1066 0x58404c8219042a) (w 0xb041638229036a 0x1f9a64cc77f1292 0x2fc0dd81b5009a 0x2f5c134883d0da2)) (q (w 0x5443bf84cf1932 0x2f5e4788356907b 0x1914325887f0bf2 0xf2c41e874e9933) (w 0x20f604d88150f96 0x20f264dc37f06b1 0xe0404d87cb01b6 0x1ac51c45158a2a)))) (q (q (q (w 0xe261c48330907b 0x28e626985c90ae5 0x3276265851f1629 0x12622f7c9490bdd) (w 0x125264fc49b0716 0x134c459449595fe 0x191228ac5150b92 0x5840dc4aff98ca)) (q (w 0x328e16b89b49943 0x1c22652cc2506d1 0x1a92384c6990a8e 0xb2c3a44c219842) (w 0x303224ac0af092a 0x36c6374ca78b1a 0x126401c838a9953 0x5c413c40398936))) (q (q (w 0xb8441f4279868a 0x20f6116883c8717 0x9da655c33716b5 0x36c16f84011906) (w 0x1d844e18b18995b 0x4cc6504caf8f5e 0x32861e5869b13be 0x32c6218843f0031)) (q (w 0x3284659c9a10f5d 0xe043d180db09a6 0x328628a809b0f6a 0x32bc63d8479174d) (w 0x1e8c06d8ca100ba 0x1ed43d689250702 0x2e9e1e585150136 0x19c34e85db1879))))) (q (q (q (q (w 0x1ebc6578b1904f2 0x320c06e80db0796 0x268461ec2df0802 0x1ee41c087a30e42) (w 0x145404d87b518ce 0x301c3268a229907 0xf2c58c82790d4a 0x320c659827981b6)) (q (w 0xb7c200844d0896 0xe043d187b70e42 0x26c3da8c670f72 0xf925d3c515174e) (w 0x134c0dc46bb8d76 0x32bc099816100ba 0x1eb4492869b13be 0x1ebc04d87b50796))) (q (q (w 0x6e4268856c8373 0x1e8c2e28c7b01b6 0x14543da8ba70702 0x13ac5f541b98136) (w 0x163c5328b89040a 0x219c38182770b4a 0x1a6434788af0c9a 0xf2c48e857705be)) (q (w 0x145606d82df0fae 0x1d3c28a84411061 0x20541c087cb0e42 0x145604d81b90526) (w 0xa4c04d8c870e9d 0x37a28ac1b90a2a 0x21c61e5891d10e2 0x1c261f287090925)))) (q (q (q (w 0x1aee3228a6f0d75 0x1ac08782490fcd 0x21c04a80930056 0x926057872f0466) (w 0x24844e48485103d 0x10fc2bb86f70492 0x3234419847b0862 0x54406d84cf171a)) (q (w 0xf8c1f8841d0e9e 0x1f2c149809b0892 0x20ca124c09b0526 0xf8c12484011902) (w 0x26c14987cb0e9e 0x11ee29185b48493 0xa4c28a8249192d 0x270a124c1b90702))) (q (q (w 0x51228ac0df067e 0x9dc3848175037a 0x193435e86090c22 0x21c434c86950bae) (w 0xf2c18e8c6f123a 0x1c8405980b902eb 0xe043d1819101b6 0x19c0ba41bd8492)) (q (w 0x19342fd8a2301f2 0xf2c0de83e70d32 0x1e8c0c880db0e42 0x5d612487ad0702) (w 0x1edc0dec4410e75 0xf2c28888768e13 0x16fc23185b30a0e 0x5d416b82df0f72)))))) (q (q (q (q (q (w 0xe043d180db0f5a 0x5d6124809b0f6a 0x5844d2884f1955 0xf946568c3d0d1e) (w 0x21c604d87b50796 0x250c52a803d1849 0x2cbc24d84e90346 0x9e41b487af090a)) (q (w 0x15dc4388315062e 0x5d426887210796 0x1f5c225844d0f6a 0x9241c087a301b6) (w 0x1c241f8809b0372 0x26943b041a38492 0x9dc5ad8161066e 0x1a64347864d109e))) (q (q (w 0xf1c38e427981b6 0x141c1d28b188faf 0x12142d687af0ec2 0x29221d2c54d08fe) (w 0x54c29d85171962 0x10c421f849b035a 0x16fc1f283150fae 0x1ee426883cb04f2)) (q (w 0xf2c4b08463074a 0x1ed43dc85bf01b6 0x68c13c83e70136 0x26c0dc87b50796) (w 0x5d412483810f46 0x6b663c8a168347 0x1c0c06f8b8917e1 0x37e34788af109e)))) (q (q (q (w 0x37c1f283150359 0x1c841e580b30172 0x118c16e82d90eb6 0x16043db81750aea) (w 0x1ee416b85bf136a 0xe043d181a305be 0x37e124809b0f6a 0x1ebc0a68c9d1439)) (q (w 0x1edc06f89c91242 0x118c2a685750b02 0xb7c3dc85bf136a 0x5d426881a305ae) (w 0xe043d180db0eb6 0x37e124809b0f6a 0x22ca0bacacd1439 0x10fc64541a389a2))) (q (q (w 0x10bc21e8c5e835b 0xb5446889028373 0x199a124c44d0672 0x178c06f427985c2) (w 0x36403080f88703 0x199e28384bc874b 0x1a4660586910c89 0x21c604d83811061)) (q (w 0xd5a43bc7051411 0x18fc42785f9115e 0x1f8a1abc84b0c6e 0x36c1ab463f804e) (w 0x172443843578176 0x240e4cf89fa91a3 0x1a0a490c9bd061d 0x13c24cfc0e301d2))))) (q (q (q (q (w 0xf04198485d90ba 0xf2c17d86909387 0x1f341abc3570176 0x234406f83811426) (w 0x13443b9438190e2 0x1f143be87ce8d23 0x4ac09681b490e3 0x199e19b866691a3)) (q (w 0x17d24fdc1cf028d 0xb646314a49986a 0x1406280888894ab 0x15541258c8903a5) (w 0xe02537c8e10516 0x2b3604d874f0882 0x31025c6c3810b8a 0xe0456684d30ee6))) (q (q (w 0x26cc1fc4381971a 0x26ce5b5869c8ee7 0x2dae217843d1675 0x1f3c30787c50a3a) (w 0xe02307c4630b1a 0xcc21abc0df06ae 0x4e410943818012 0x4ec18e88a28427)) (q (w 0xec41d988e89147 0x133440743b18a42 0x224c5754b8d898e 0x6340508286974f) (w 0x228c2a388a697e3 0x301e61088409147 0x30d619b81611349 0x228a4fdc1dd13f5)))) (q (q (q (w 0x2c6261ec13b063a 0x140450e4c639842 0x14063f782f511ba 0x12e23f7c0550975) (w 0x22d44254c678a3e 0x26463348b59272 0x144c51b409983a6 0xbb40e94a378a22)) (q (w 0x2676115899c98cf 0x14f228dc51b0a65 0x242c5974c7983c6 0x1262640c4cd090a) (w 0x199a63ccbdd18f2 0xb6c4dd466782c2 0x31f2641c5a70b46 0x2ec61e42ed85da))) (q (q (w 0x30f60de8c4d0796 0x27942a6890b092d 0x242e26684f50b86 0xc400783b30121) (w 0x4cc24f8331006a 0x14f43c081e5046a 0x11dc4b082cf0a66 0xf2c21e842f0882)) (q (w 0x170c266856b09ea 0x8d61f1890b0b2e 0x344167c8e1023d 0x14f463183b303ca) (w 0x11cc03489610a66 0xf2c22081b908ee 0xa543ad85c30ad6 0x320448582350f5e)))))))))) (q (q (q (q (w 0x30f427a84cd0ada 0x1ce211ac5c307c6 0x324c11a83b38882 0x165e2608b28846b) (w 0x122a36dc8e10db5 0x18ac40e47818bae 0x30f622087529653 0x31f6217843d152d)) (q (w 0x18e031816b0339 0x3f2640c16112f5 0x4d412a40fd884a 0x2ac21583e084ab) (w 0x92c47682af0157 0x10ae2dd845e855f 0xb2222fc3090fb9 0x163462c42c988de))) (q (q (w 0x1f7663a88ea8b77 0xec25fbc30717ed 0x5bc0fe43b18a3a 0x316663a8c6883fb) (w 0x225a493ca77124d 0x6245a64a778596 0x914506868b169b 0xb2c56c8a7711f2)) (q (w 0x26f459a4c69851e 0x31a426188b10d16 0x91414788f914ee 0x2b64506875291f3) (w 0x229446e4a77851e 0x5da56cc2450f0e 0x283400b800d019a 0x9441f18a7715b2)))) (q (q (q (w 0x1d4a53bc8f9051e 0xa3c53b84c31162 0x2b8a458c23511f2 0x1a642fd88f980d2) (w 0x1f3c1e5878f07d2 0x12dc52c890a94ef 0x213c5ad8337134a 0x121426188f90be6)) (q (w 0xf2c1f187cf14ee 0x147438c8af094b3 0x17d4224887f11aa 0x1a406d88f9180e) (w 0x183e250860f0796 0x296430784850f09 0x183e11a88b10766 0x33447080a10509))) (q (q (w 0x24cc4ab826302ae 0x27e2458c245051e 0xbcc59e48d581a2 0x91414785b713ee) (w 0x1a3c0ca8b3893ef 0x1e3c38c8b4913fe 0x65619e83cb1032 0x27e446e84411161)) (q (w 0x1e1c0348c6301a2 0x208c3d08195051e 0x8d41e583e313ee 0x238c3e741958c1e) (w 0x22c61e588230f42 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,25994340335139282386731012),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,85771705958532),(14,1333091880732368901),(20,130868728892618215167950853),(21,936845489248256133),(25,125355601207437),(27,846777897163571333),(28,8560320698774942154901),(31,1477224662940442631),(45,7305658333200229924999),(47,103374078441400680801665031),(49,1333122117772058631),(59,7674768869353539567749),(69,113812205592726),(76,631419546256495266526410383522),(77,8120885333),(78,155037179535383),(79,124824616366432827151122451),(81,122055791108238),(85,117661972979867),(96,117110270566547),(110,1396163717401862163),(111,761166616981053492),(126,155037515333659),(141,918843738142515350),(144,28317776298909169624835092882556359134184931999748),(145,544969643463712806),(146,140751985631377),(147,14228693157),(148,886432171481282684979665190950),(159,1387164214124494893),(162,10773132750418941878276),(163,10773348923201055662084),(164,10773348927599370608644),(174,810742502202318980),(175,1026915284316102788),(179,11438314421428945076231),(185,262460819745340580137078677510),(186,1153061707238965410),(187,824248351939559476),(197,819750800968704134),(198,1035923583082487942),(199,1035927981531652230),(201,792375319181330021054232731685),(202,5132066179177991657533135076892692),(203,75264413966151874183225470),(208,1711437685778645052),(209,1153058409173917865),(210,828762948495523990),(212,59485042142221567771490256506192969732),(214,136353267556472),(215,210015244632123),(217,544992185599803414),(220,139102046814260),(222,16980017204),(223,1153061707239112815),(224,1603338098971279396),(226,1806001728584532012),(229,15089936610131060293671),(231,1319612968828518444),(232,8412562077158187901096),(233,102266259734690),(244,1153052362061512877),(245,584377824689863841435209760933),(246,544996034964373542),(254,13209264929289064030255),(257,1396146124410445839),(259,1387138925356941332),(261,128452426897000134244352014),(264,62871780360216891752513671),(265,421971238626495623837783361260723659489286),(267,9408875406123427233942),(270,8781474434586324025489),(282,9334863241596990316629),(289,163425616602537183589726994436),(292,4686035992510108131383),(297,12544168813478311010341),(298,11363464594523139973161),(316,14094753694022032130095),(320,8781695141208258961583),(335,126941712344346214680379418),(339,981889732597473426),(341,124258908332187),(342,13134536697925339521029),(343,619038331847659695132846284983),(354,1139514621251829917),(356,1148557007630278818),(358,13134545706772720951337),(359,8191178622027722571918),(360,138551150149788),(361,1135011021691650204),(362,1720444885033271351),(371,38085074311363111413989420),(373,1148522920622260386),(374,140200551743650),(385,80273342496835),(386,32039855016569794759639046),(390,887298196832829572),(391,896305396087570564),(392,950348591616016516),(393,124804368744580),(401,14020912673427993042980),(403,11953940565911115702276),(408,116561924366468),(409,1026940575633998021),(410,125358554259588),(419,12027736550504854511622),(423,17047396478),(424,126457663250566),(425,126458200121478),(426,180325276221481),(427,92915846799445),(435,208915598762037),(436,15053020595190753755202),(438,923326993851793540),(440,932334193106534532),(442,208915598770267),(443,986377388634980484),(444,119860593524899),(448,116561924366471),(451,77380550686333686760472748),(452,14228693124),(453,1720444885033271343),(463,68629144009654251201440942259461283910),(465,1842030525603495980),(466,153937466523655),(469,12950091770787864870978),(472,1076487318427582614),(473,16979918888),(496,981902380739747986),(512,572025878461734967),(514,4612235516962333696082),(515,569517405619501529370367164550),(516,140203706269883),(519,4686017986907825692713),(529,1026919677798555669),(532,102265051635858),(533,17114833103),(545,67103352950426848959185046),(559,32039670540121858879045636),(573,9408965499558397722799),(577,93695846661227923003334678),(579,11363649245956354228265),(581,1819512527668027438),(582,1135006070466060309),(586,348491185227817510032974326620746703994901),(600,828762948695810071),(601,17046683732),(619,17613609726801645310645872814238875652),(624,1387164214124453908),(625,12214829110),(626,1842020080779714564),(627,126457663250575),(632,1639370194458083372),(633,37480722203628425615786028),(638,113811265822860),(640,77380661434350473758285986),(642,1135037413527748780),(646,1648378493358686254),(647,1648386740299874350),(650,3210102801381992759303),(653,9445795942808659026095),(658,1144045712428351662),(663,8486502186286723874966),(664,186923755429973),(677,544958097450631176),(695,8191322751510926254246),(696,1121522215793655977),(705,1153060608197230779),(709,1144052860663316671),(714,544996034964398118),(715,129757876101284),(725,2150190453584401461496005454520324),(733,9334935305786890158132),(741,1751936540138848260),(742,162730472685604),(743,1769950938648330244),(744,1787965337157812228),(745,1044961022799618212),(746,1751958533056086060),(747,1823994134176776196),(748,3318039),(749,1842008532686258180),(750,7748447747163028619411),(751,1878069768117198868),(752,67102135280663800927461526),(753,8389304373),(754,1769972931565568044),(755,3547445),(756,1860053722890649650),(757,3219725),(758,14646976032994075500562),(759,9408654724793481052317),(760,262470492037476332793191841836),(764,3514649),(765,3547417),(766,3186971),(767,3219739),(768,3318043),(769,3350811),(771,3252517),(773,3350821),(774,970653193461077826065112825862),(775,5132066193685101492908685173366804),(777,3350823),(780,3481897),(782,3547433),(783,126035017979635242799349786),(784,14352044320389790793794),(785,1783483730447679532),(786,14499618272979467206722),(787,1819512527466643500),(788,544968543817842708),(789,14942340130748496445506),(792,3350833),(793,11363685274753373192237),(794,1878068121400131634),(796,936843839980814476),(797,12544812890898798395412),(798,1121500773102297223),(799,126033652911562739270451205),(800,421967749342159458715783104809592705564676),(801,3383607),(803,1400689311288770615),(806,3547447),(807,3318085),(808,3318097),(809,208919893893245),(810,103374594950228149008785430),(813,66524614721584),(816,3547457),(817,3318111),(819,1044962114592628775),(824,3449161),(825,3481929),(826,3514697),(828,80273342496875),(829,756685010740740136),(830,14610298737421724516418),(831,1026900988382969956),(832,954843394345042004),(833,1134987379439861884),(836,13909417045359224873001),(837,1143994578694602878),(840,1153058409173934249),(841,792729751416569992),(843,1017933926738911410),(845,3800484190580992409622),(847,3449175),(849,3449189),(853,963850593599782998),(854,819735405523927094),(856,1035908187637710950),(857,810728206269186100),(858,80274013601924),(860,1878060425020088388),(861,8437749820696093799595909031845910),(862,3481957),(865,2941225),(867,3449191),(868,3481959),(872,102266461036706),(877,8523224525002107011222),(879,1031448572636463213),(880,9445881510652762488994),(881,114856402490096811181899901),(882,51177427936563469212387987540404125700),(883,51177427936563469212387987541813526534),(886,3121529),(887,1071984270167023814),(891,1117012568181407864),(892,107605761626495690752827428),(894,1333121018595975206),(895,1040457421293019305),(899,3137657),(900,12080611380),(907,3136315825084940058632),(908,1531279404348096532),(912,1491011),(913,1153052362061684941),(918,421967749342159459622661977500297076244501),(922,1040449722765156487),(928,544968543952085012),(934,855784546662424726),(938,1148556459015700687),(940,1121514516997644423),(942,4464566959640202780692),(944,1035926876180766772),(946,119998505593084561080893444),(947,4464494909193460293652),(949,11363649242107861958661),(951,454911396825137160),(953,3468379745759724617748),(955,115465033918161135642271766),(957,881501563282706316697627066372),(958,140204444541112),(960,262463237855265752722788368388),(962,140204444541154),(967,1144039658134085701),(973,117661570228375),(979,463926292795531305),(985,14647106646730057334788),(989,208915598770229),(990,98966516506685),(996,1878056575655444533),(1001,522466313918402277334697787524),(1003,14027227188),(1005,1116993323036344440),(1006,828762948898046100),(1007,262474118076930293647676858374),(1008,126037453499358650271703108),(1009,15384967400829514850324),(1011,1116972980930379896),(1013,2150190453584585897409895756611588),(1015,8560329705973257265287),(1020,208915733127221),(1027,69827377963061),(1033,122060220833975),(1038,1819524075560099884),(1043,15385147574503235821645),(1045,1396207697866973206),(1047,1612356293946564646),(1051,1540287703718486098),(1052,828761848849604741),(1053,855785096552554646),(1054,779215654804922503),(1055,1720444885033271358),(1056,1540282755446382614),(1057,14021056788619290386500),(1058,1720444882952806462),(1059,3416421),(1060,1387155418501308469),(1061,1387155418501275701),(1062,9408812373322977894598),(1063,3383639),(1064,2810185),(1065,3800452665382459850760),(1066,3416445),(1067,1787965339640979460),(1068,1153061708313116883),(1069,2810137),(1070,32947139744644019507281964),(1071,122609238179892),(1072,1540282755446104086),(1073,1396149973036736534),(1074,186922815889428),(1075,3383679),(1076,3137917),(1077,846776246285262988),(1078,633897237842002364171157274676),(1079,1612349146651205702),(1080,9187307311102807556150),(1081,1400667318371532822),(1082,1715904446934171668),(1083,237503035449404),(1084,16711868585),(1085,13135613059885548732452),(1086,1148519072331612310),(1087,3416405),(1088,3449173),(1089,136903627784342),(1090,544965794837348374),(1091,2531449),(1092,1153061709319864508),(1093,1720444884831944759),(1094,1153058408301519029),(1095,2875675),(1096,1715931938080702534),(1097,131406002446470),(1098,136351858475049),(1099,846777897163399315),(1100,544965795038658580),(1101,1603336997244919844),(1102,105015844151461),(1103,3416373),(1104,2793781),(1105,250089580634885928402423152660),(1106,1040432681274720431),(1107,30528992889958886600376340),(1108,8781695141206178586793),(1109,1031427681043259561),(1110,8560329705974331129990),(1111,3514709),(1112,628943059906972537669047459860),(1113,1153058409375244457),(1114,762659319474357768217977749508),(1115,1116994424695840936),(1116,3383655),(1117,15237433991081509568534),(1118,162730942472228),(1119,1531270607113969684),(1120,1144045712428294318),(1121,2793593),(1122,101166009729078),(1123,207266331443260),(1124,1396185707164614694),(1125,972895731307806868),(1126,180324605132841),(1127,274854729019115366590001463342),(1128,1044936280432255139),(1129,1724930340168548422),(1130,828762948898250775),(1131,38387896201690914952200230),(1132,64079746868077093224218708),(1133,824256599484260375),(1134,1139514621721690274),(1135,1387141674270367780),(1136,105015642783906),(1137,3800421137435416928276),(1138,108210298332287599078989862),(1139,1396149973036736550),(1140,9371945888628964769934),(1141,6789226077373598974100),(1142,1126024165750956215),(1143,3121495),(1144,3514711),(1145,76169374120719644240347284),(1146,10920927384338698674214),(1147,13208364209366676987945),(1148,1261055728110870548),(1149,208915733127276),(1150,1396185707164639270),(1151,1387177410411552821),(1152,1387177408264028180),(1153,38387896273771052065603622),(1154,77380034150470326601253037),(1155,1396163717401862182),(1156,1022420481855627428),(1157,1139547610292060348),(1158,77380550686333686760734924),(1159,833265998501306502),(1160,1153058409375260853),(1161,1148555905367113890),(1162,26297162157928486757777430),(1163,118209647976595),(1164,180325276237865),(1165,186923755413524),(1166,186923755413586),(1167,14905203422929881440260),(1168,60150848751903525773131908),(1169,14021056788617746677780),(1170,1026919676791791668),(1171,115457101795687044351639596),(1172,1071984268623085677),(1173,1026920776303419446),(1174,1711436586065436741),(1175,819754093932625941),(1176,186926976639044),(1177,846777897297813668),(1178,1017928977325973682),(1179,15237573608719084118071),(1180,1387155418165714980),(1181,208923115102330),(1182,8449437548707872874653),(1183,1121496924677243028),(1184,810740300292726824),(1185,4612235516961259929620),(1186,14021056788619290386452),(1187,14021128846212858519629),(1188,851279847053607069),(1189,1878069769795043388),(1190,1265540635704983572),(1191,3984951637364395507720),(1192,102770058244436240212721684),(1193,66525822763076),(1194,188022327394323),(1195,1121499673590669445),(1196,92370050818182),(1197,828761849185280148),(1198,188023401275411),(1199,1697904892972613687),(1200,98966516178965),(1201,1481731012152557588),(1202,1121499673590669476),(1203,9224227824150620029085),(1204,1121500773102297238),(1205,1720444882952634419),(1206,762659319474213650280250245124),(1207,2793753),(1208,186923755462741),(1209,2810165),(1210,1265559329550417942),(1211,1400652473018236948),(1212,1950105371452784676),(1213,162730942472230),(1214,117661570228358),(1215,1396146124611698710),(1216,8560320698775009263749),(1217,1711436586065690677),(1218,10920927384338228887560),(1219,7674638263315883761806),(1220,936857034120347781),(1221,1387176309222187028),(1222,1071983720074371111),(1223,186926976639058),(1224,122060220833942),(1225,140754603163886),(1226,15237506057473788264470),(1227,140754200207544),(1228,16711868600),(1229,1135026966690889852),(1230,114360954527880),(1231,1135007721545826428),(1232,16711999672),(1233,1044962122512515238),(1234,1121523316177813670),(1235,3121509),(1236,4612235513111828078633),(1237,972895731106570438),(1238,120411020517574),(1239,13135613059885548470292),(1240,2810153),(1241,188571949088836),(1242,140754603163838),(1243,1333121018059104264),(1244,1477240606530576454),(1245,314470321470415540720478142508),(1246,896317493198864519),(1247,180326282944580),(1248,13209409044479287418887),(1249,116562259910788),(1250,16711999703),(1251,569516195697485668369336287366),(1252,463918596079403028),(1253,102767107193236858792738836),(1254,140752388292815),(1255,140751985631440),(1256,140751985631439),(1257,1121523316177961144),(1258,68727665008700),(1259,69827377963068),(1260,66526292500502),(1261,544992186069606422),(1262,1612398074918617126),(1263,3800484190580791099414),(1264,572025880273731646),(1265,846777897163235461),(1266,1153060609606852796),(1267,1035945576267300947),(1268,1148536666665304214),(1269,127008962560166),(1270,6789226075723526119559),(1271,31133049957874784706805782),(1272,999903582626168977),(1273,8449437547608159715461),(1274,1076461478293684399),(1276,828762948898250902),(1277,262473513724754995070386872324),(1278,1148536666665402518),(1280,1017928977191755954),(1281,96766755176584),(1282,1612345298226036774),(1283,1612345298226176038),(1284,208915733127228),(1285,8781650092566125265041),(1286,631425893781140035533712720034),(1287,1540300898462031959),(1288,116558702747783),(1289,140754199961769),(1290,1720444885033402430),(1291,9445881505702812680354),(1292,5192928279894140721763544531779686),(1293,1130533264211607716),(1294,9445881505701738938530),(1295,1135032458745126981),(1296,139104932765880),(1297,170428463505427),(1298,140754603163831),(1299,544961945942654984),(1300,1396161518378606614),(1301,1026918033095172228),(1302,13208332681418425950249),(1303,7674638254518985359493),(1304,14094708658021262041135),(1305,1477236208819634217),(1306,1121522215793647785),(1307,1076487319165960318),(1308,136903694680233),(1309,208924121587772),(1310,25502392427),(1311,208915598377019),(1312,16711606441),(1313,10920720216006993453064),(1314,1117010915222388856),(1315,1720444884831576111),(1316,1265567026333237268),(1317,74960337625144171764678804),(1318,9150431836806961201300),(1319,3911115112128344326210),(1320,140204713033950),(1321,17114833079),(1322,1819512527802261548),(1323,140204712902846),(1325,140754603065407),(1326,9298127387684947132540),(1327,1396146124343336982),(1328,140204444410040),(1329,1878069770868924493),(1330,25502392379),(1331,30528992813381748808515604),(1332,1612345298024325127),(1333,2924665),(1334,1612345298024915023),(1335,70126220757663846895992982),(1336,1396220891536703526),(1337,9445881511203122577584),(1338,1603340847884836932),(1340,210015244501051),(1341,1612345298225651719),(1342,108312969494662),(1343,1333088032240345093),(1344,1026940575633997924),(1345,1333121018260430853),(1346,66525151657992),(1347,66525822746632),(1348,968378385771675814),(1349,1878056575655616589),(1350,1783486482179801134),(1351,195720251220053),(1352,1612345298024472583),(1353,1387141674136125463),(1354,463918596079673364),(1355,119860593524892),(1356,127008023109777),(1357,3911115112128210067522),(1358,269902968788186869195566759980),(1359,1837529677708247086),(1360,1711436586065633325),(1361,1819512527466668073),(1362,1044962122311065775),(1363,140204712566957),(1364,981902380337037398),(1365,229256698241084),(1366,186923084324932),(1367,841831266384589701591029284930),(1368,1477236207812411397),(1369,1607807609510068232),(1370,31133566403654604560826376),(1371,10920936392636995239944),(1372,4612235513113841639501),(1373,13208332683068297371689),(1374,186931137388612),(1375,1612349146651181143),(1376,15302434948),(1377,8412688192243149996164),(1378,75264044833085625088704680),(1379,68916815471344631917691028),(1380,77380661366798129219485894),(1381,2941239),(1382,1116985623434682453),(1383,77380661294716892325626013),(1384,229255355867204),(1385,1612349146651205719),(1386,1148536114828992693),(1387,7674705805214861066376),(1389,1130504673687797908),(1390,999917328869679127),(1391,70126220933327874010955926),(1392,1878104956851626052),(1394,117110136283270),(1395,564557484106178380711255556244),(1396,4685743240939995267094),(1397,70126220951332925597876358),(1398,1715941285204705342),(1399,1720444885033402462),(1401,114360954527884),(1402,140204444549336),(1403,64382089111547529435299997),(1404,1603350193599430733),(1405,38085074455495893286748226),(1406,99143944944950097314693188),(1407,170980836810834),(1408,1396172513025081391),(1409,421967749342159459622661963987299036446724),(1410,1612345298024800335),(1411,1765480330611507246),(1412,732948758531360015135107252228),(1413,228703116754952),(1414,208923115102268),(1415,186922681139205),(1416,139104932520105),(1417,186923755413509),(1418,9408961004756541432034),(1419,534854480019739119655786397847),(1420,1540287703248683030),(1421,981897982156013608),(1422,6789217039385266790485),(1423,1477236208819552264),(1424,7674638263315883761800),(1425,1044961022799421613),(1426,999919528229519510),(1427,3375225),(1428,314468809833471633322033012780),(1429,140754200338616),(1430,140204444524728),(1431,1121526065091354820),(1432,824251100920053800),(1433,6678478045741919027240),(1435,139104932896952),(1437,981897982156128310),(1438,69520245219352135872135336),(1439,1153058409308528824),(1440,37480722203628425615786021),(1441,119989023840511190087385094),(1442,31133455808773400576843814),(1443,633902377326298265033976938658),(1444,3800484189481279455252),(1445,8449437547608159789189),(1446,1040432681274720391),(1447,15385147574503101579341),(1448,1603340847884836900),(1449,572024231006421054),(1450,572025880273862718),(1451,1531276106215890964),(1452,7748648029807154386458399899836438),(1453,1540278906820018231),(1454,544983389372465174),(1455,66526292500535),(1456,14315123789751604518916),(1457,1148536116573946006),(1458,1044961022799544357),(1459,1126026915805282482),(1460,1387141674270367764),(1461,139102046830646),(1462,8120721449),(1463,140754602934447),(1464,1153061709118496990),(1465,140754603065534),(1466,923334691171475592),(1467,1071984270166999175),(1468,1153061708312993982),(1469,140754602811582),(1470,9445804952206936891567),(1471,70126147164355531113824388),(1472,968391031967482004),(1473,544996034964373574),(1474,140204713124015),(1475,1153043564894740625),(1476,208915598884909),(1477,197367035363369),(1478,136904834859108),(1479,140754200355032),(1480,136904097595600),(1481,1720444884832075831),(1482,1153058409308528856),(1483,999917878962176135),(1484,999917878962151559),(1485,186922681524277),(1486,1121518367436087431),(1487,1040453574143393927),(1488,16712007895),(1489,1139538264443338916),(1490,70126147164364328817426564),(1491,591805464999363113123472277638),(1492,3210102802482377187336),(1493,1396185707164614678),(1494,1396185707164639254),(1495,999917878961823879),(1496,10847144917140509089798),(1497,1441221703773904944),(1498,1117020816129425449),(1499,9445881511201579065520),(1500,1396185709312139317),(1501,140754602885328),(1502,1261055727171174407),(1503,999919528296767638),(1504,1531279404348096589),(1505,1148533915738488982),(1506,1648386740299874343),(1507,139104932913336),(1508,140204444549304),(1509,126457663250599),(1510,14905446623357811671084),(1511,9334867750697129189524),(1512,999917878961578119),(1513,981901280825409620),(1514,9408654726442077364369),(1515,129669839200694831606317076),(1516,1720444884026613847),(1517,140754200363221),(1518,71335183677961894102401192),(1519,1477227411719389189),(1520,103374594981762692249214998),(1521,1860038328989499447),(1522,1878069767647412269),(1523,1603336999258464292),(1524,115457101791187840623108118),(1525,2576128491667288936085707345477676),(1526,119860794368133),(1527,544994935318421572),(1528,4665409826089265289427260156305542),(1529,1012738319093439253098075930628),(1530,1071983720276615337),(1531,32039855025580842439712786),(1532,13909340484164552802326),(1533,999917878961954963),(1534,11363649242107862130708),(1535,8707908163811694452869),(1536,846777347407683748),(1537,8560329705974398263431),(1538,77078245444448234050519202),(1539,3468379745755697676296),(1540,66526292500501),(1541,1396163717401862197),(1542,15436054630),(1543,14093884498192559104071),(1544,1531279404482338836),(1545,140203236565158),(1546,10920927384338698674184),(1547,140203706269886),(1548,17114652855),(1549,208915598770235),(1550,11437445230550093045801),(1551,1261054628464869384),(1552,188567720722440),(1553,10920936392637465042952),(1554,1842018981268070406),(1555,1071984270166507591),(1556,24483625881581596249735172),(1557,116561924366485),(1558,12617996332616565317651),(1559,824244503850303620),(1560,6896281735733863701920082846433286),(1561,9371945897975350673543),(1562,1121523316176773159),(1563,970634455073768626038872539142),(1564,1261030437128667143),(1565,1711436585125773371),(1566,17047724158),(1567,8560329705973257527431),(1568,16980033590),(1569,812120705626194503831615193096),(1570,227056332455986),(1571,123315119627687931564097602),(1572,10920963408737201324040),(1573,140203236565190),(1574,16980410468),(1575,2072683),(1576,104465954168995),(1577,1477228511097069575),(1578,13208364209364596613161),(1579,129757876101316),(1580,57732997103667068974366868),(1581,10773389486384832880644),(1582,89618654216292),(1583,981897982156111924),(1584,855785096552431751),(1585,3800421137433202163720),(1586,229254953082962),(1587,1148522920018280610),(1589,1035947774888738918),(1590,1117012568382251128),(1591,463926292795531286),(1592,1044961022799356068),(1593,125909249401001),(1595,1044961020786090148),(1596,633896635297792662644333117608),(1597,1153058409308160169),(1598,16980230300),(1599,886453927976544622506294968343),(1600,162738928484393),(1601,7748194942240954539450896461873196),(1602,21103644603738430964414112925221240876),(1604,1044962122311000230),(1607,1117015317765783672),(1608,9445795929614452129967),(1609,16980574328),(1610,16644014200),(1612,1400667318572466196),(1613,1477240606329192516),(1615,8560320698774942154884),(1617,140754603163711),(1618,262470492295739762522475110406),(1619,16980426854),(1620,463926292795531319),(1624,13825712275)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2753263,get4 s2753263 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2753263 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x118c28087a70f85 0x16de3e2875f0b6e 0xf2c2c688e31819 0x118c28045b78b6e) (w 0xecc2db88b08a03 0x65611a860f032a 0x3340e3801117e1 0xa3c4ab8263158a)) (q (w 0x235438b40cd848a 0x2e343ba831d11ba 0xa3c5e385c31222 0xa1c09688dc8b6f) (w 0x16dc63180d113f2 0x2f1c59b8441019a 0xf2c1f1828f048a 0x206a066c0691882))) (q (q (w 0xcdc5fb8811134a 0x3745ad816107d2 0x190c427871904ee 0x17d42f9844b10fe) (w 0x36c47c88e3180e 0xf2c03480cd05be 0x33611a81950766 0x127a0cac7b101bd)) (q (w 0x10ac5b543b38662 0x183e41683568b6f 0x3360668c4f06ad 0x323a38bc5510515) (w 0x33464948b188ae 0x23844f885e0819b 0xe260ad838891ab 0x13042428597092e)))) (q (q (q (w 0x2b2c25648e389ea 0x22261c7888893e3 0x24524fbc13904b1 0x27fe06d8b450a8e) (w 0x11ea0e8c2c303a1 0x2c52161c47105ea 0x11ee24284c30a3a 0x1256407831d0929)) (q (w 0x58424a89df1899 0x74c47088a50506 0x23ac0e8895b01a2 0xf2c147824502ee) (w 0x9442e280cd015e 0x746220873d046a 0x167463284e90d75 0x8fc3114495863a))) (q (q (w 0x9dc13989b702c6 0x174463286450c2e 0x1d2c3a3831d0a2a 0x2e405980db00d2) (w 0xb7c13587210796 0x1d4c22087390882 0x746066844103a2 0x110439e828f166d)) (q (w 0x1aee0b489ee8a2b 0x36c35d88e30e91 0x1ce416f83cb07c6 0x8d428a84410ea6) (w 0x237424a41d183a2 0x17144da8b8505ae 0xf2c06d87470b02 0x283439e84410e6e))))) (q (q (q (q (w 0x140224ac4410e6e 0x171424a84410e6e 0x746649823503a2 0x74211ac5c3171d) (w 0x33606680bb032a 0x2b4c18e8ad10d89 0xd5c26d881b1022 0xa4c2e281a318f6)) (q (w 0x742066c1d1019a 0x3360668825159a 0x3320cac2fb1315 0x7ac2cb40cd8136) (w 0x241404c41a3890a 0x144425c40998da2 0x74609681310f0e 0x10e40f5c4410e85))) (q (q (w 0x1b92280c0cd092b 0x1386270825b0286 0xa1a28ac2210be1 0x1b6c2e1c12f025a) (w 0x44c5f680908d77 0x21c08f41138206 0x10f45e946db88c2 0x83c0e948e3885e)) (q (w 0x44e039811291d7 0x50c3b583211135 0x226e11d82568287 0x15842838c2712bd) (w 0x20ac06d886717d2 0x2c9c415c0db0c86 0x277e33387769317 0x1be24f7c32114cd)))) (q (q (q (w 0x6418646f98276 0xcbc1948379002a 0xc1c18483f8941b 0x1d941ce8a8c860f) (w 0x30da184c3ff0eee 0x19941934a598b9e 0x29de1be835c8ccb 0x1ddc1fd82091089)) (q (w 0x4d409043098612 0x219c18441218276 0x8e40904309909e 0xfea090c26b0e42) (w 0x30b23bbc44b07a2 0x58c473484587a6 0x20c0484a8d85ca 0x2a7e1d18a9e958b))) (q (q (w 0x221611c81691109 0x68e27a84c10345 0x1ba4326884f17c1 0x158a565c5630dea) (w 0x15344f24acd97f2 0x281c361898495a3 0xfb61f684968d87 0x245413a854513e1)) (q (w 0x2dc248ac9ff0a92 0x5a4503445588aa 0x27c62388b6e930b 0x124e09e83210925) (w 0xcf448ac0db1229 0x28406549ff82d2 0x25de4bb8c0a95b3 0xc424a6c94d11f1)))))) (q (q (q (q (q (w 0x10ac4714ae386f2 0x2c560f482ea95e3 0x27c65bd89f118cd 0x14e2593c33d1199) (w 0x74a59ac3b7043e 0x21c08e4b378456 0x168c104850c9673 0x1b740b2850e968b)) (q (w 0xfcc2ed84a9095a 0x2b4c40d43f387a6 0x8145834b6b89b6 0x2dac5698a070c4a) (w 0x2dae1be8a4e960f 0x2c62334c4e50cd1 0x2d644af4b859452 0x2ac60338ab096b3))) (q (q (w 0x6a619e895d0351 0x213c4ca85a107fd 0x36c2b286e912be 0xc6c033835c971b) (w 0x114457d86a70b9e 0xffc1e884db0742 0x27045ad8721132a 0xcf445c826b01b6)) (q (w 0x20aa353c84f12ba 0x4f4014482b85be 0x213c45c81a88053 0x294451e88288353) (w 0x20b422d881b0a22 0x2bee14681b4947b 0x159437588551479 0x131c57a4a3d900a)))) (q (q (q (w 0x299c2a488a697c3 0x2f82453c13b063a 0x299e402882d0832 0x206c5338a3d1049) (w 0x1bb6376855e947b 0x15ba533c0ed13f9 0x12a4255833702c2 0x136c2b186e91172)) (q (w 0x2f8622d87c709ba 0x28f25f6c0ed0f8d 0x2f86402882d17c2 0x20145f08a611049) (w 0x6433c4be1905a 0x1ec25f8c015001e 0x3c33c4bf99306 0x2fec5df843d002a))) (q (q (w 0x2f0c5b14c0788b6 0x12a4255833702c2 0x20942b186e91172 0x1f1c26e84db0832) (w 0x29441d68c069787 0x2092603c9e908b6 0x137426d828f1706 0x1ec444889829707)) (q (w 0xcdc60388291706 0x137c26c8bc313d2 0x22463e384dd09b6 0x102e1ea84150815) (w 0x20145f08bed1121 0x1ec2448ca3d105a 0x136c0f649e98576 0x144c37741ed89ba))))) (q (q (q (q (w 0x28f6640828a8ddf 0x22ac12280ed0f32 0x20444c182f90f62 0x137c2c882b1151e) (w 0x206a455c2d709b2 0x102c19b83490952 0x219c2d288ab0fee 0x187442388551172)) (q (w 0x157437a86eb0dd2 0x20a426e84db09be 0x2a3c4d38a3a9157 0x10641dd8b90934f) (w 0x224462788ab104a 0xcca455c7c7100a 0x19e4195832f085a 0x26442058b9d162e))) (q (q (w 0xcae20c877907aa 0xcce38086a3151d 0x269c158895713d1 0xccc5fc49579052) (w 0x3bc5d78443051e 0x137c26c89570cf2 0xcce414841917f6 0xb5c2d288691305)) (q (w 0x155c147828b0f62 0x3bc5d78b970886 0x136c26f84d90cf2 0xe3c24e40ef97f6) (w 0x1ec405d825b0266 0x274c5e54869851e 0x110e20c84110886 0xaec38285e710d1)))) (q (q (q (w 0x110c14787b11306 0x2efc2a98bf1065a 0x204407780ed1106 0x2fec19587f70666) (w 0x20a426f84d90832 0x1a417c819c81df 0x1d34145879902c2 0x1ec407682d7048a)) (q (w 0x187442a859106ce 0x15845aa86f50dd6 0x201426d84df09b2 0x209441488910f8e) (w 0x1f1c402889101de 0x10f45f840ef9156 0x117445580ef085e 0x136c25440ef900a))) (q (q (w 0x58c26b42f989ba 0xcce27489828657 0x2c141cb854507f1 0x100c4de897c8887) (w 0x12e425d82870a26 0xcac42b827489af 0x137611c80b1016e 0x1d36172816f1205)) (q (w 0x12e425b80590315 0x17e44578bd690d3 0x220e5358a748bf3 0x156217bc21b05ed) (w 0x1eaa448c12f0262 0x1a02455c7a9019a 0x29d2481c439019a 0xeb429c4957863a))))))) (q (q (q (q (q (q (w 0x2aa40668bd2934f 0x27a622c8b8693a7 0x12da1a9c40306a5 0x2452201c51d0692) (w 0x124248ac171068a 0xad45f541418282 0x116c52b4491857a 0x121426184b694d7)) (q (w 0x312c02c8c12962f 0x95615f82549707 0x1efa5c3c5c9171d 0x126a5c8c7c1019a) (w 0x124c2d54baf8986 0x18dc35b89b7090e 0x289231bc4810c2a 0x2dc4f74bbf8b7e))) (q (q (w 0x2c641d0854907e6 0x213c45c899507fe 0x4ec361816b0c6e 0xaec509879100d2) (w 0x12042cf87f70fa2 0x16fc57887fd067a 0x2dbc59e43f38fe6 0xa3c50982f308c6)) (q (w 0x16fc1f987a9048a 0x1a436143f38942 0x1ea414282910f22 0x1c5c4b4855102c2) (w 0xfcc06882f3136a 0x16ca1f9c5bf0fe6 0x16fc17984630a22 0x1a021f9c3f30fea)))) (q (q (q (w 0x6144a48037112e 0x914147863d0506 0x2aac30b49ef8ed2 0x1a8c37c4af18576) (w 0x260c38287010bce 0x1c941e3853d09d2 0x4ec578819f043e 0x131c2e482bb0aee)) (q (w 0x1be63d485010ffa 0x20e444b8b4d0d01 0x27bc45288e11292 0x1d0c37c8245051e) (w 0x1a41f987ff0ed2 0x283c1b446f98fe6 0x2b4c18c85db0a12 0x22e4166849312ba))) (q (q (w 0x185c30a8847109e 0x25743c042cd8902 0x179c427848713df 0xc8436086b70b56) (w 0xcf4240894f16a2 0x1b0c0b2816b0276 0x124c4f746b780d2 0x22e442388f10c6e)) (q (w 0x141c56986c50d96 0xf1c35b84e90a72 0x26dc0cf821f0e4a 0x5ac0b285c9059a) (w 0x1fdc3e8813b0d86 0x1a02166c48100d2 0x238407480e31072 0x9143b48283050e))))) (q (q (q (q (w 0x25241e38af28c6f 0x1c9449f89330216 0x1a43b4819b0266 0x1874147863702c2) (w 0x18dc0b08a070d9a 0xb343d48743051e 0x1ffc3f986f90fea 0x29043c842cd87e6)) (q (w 0x19d455842cd859a 0x28e21f9cc7f0d96 0xccc24f46378832 0x96c12b81330a86) (w 0x8e44bb43338576 0x24941aa87888d6f 0x151438c46c38f52 0x4c425d46f9914e))) (q (q (w 0x10e44554977825a 0x27be2668b7e9157 0x2744503c43106f1 0x4b425f4ad3887e) (w 0x13d42cb4af18262 0x2d461ea8890969b 0x22b2503c43f140d 0x22b6098812d0026)) (q (w 0x113a5a8c58116a1 0x2dfe4b883ab8756 0x2fa25e1c45b14a1 0x4ac24c4bd785be) (w 0xcec1ac4be18262 0x16e44f24b05960a 0x2d45a149e58b02 0x5c41a084ae9687)))) (q (q (q (w 0x2fc61e783e697db 0x174a5fcc3a706a1 0x9922e9c1310256 0x4ac009812f15ca) (w 0xb7c54486ac980f 0x4c006812f002e 0x99a613c2d7025a 0x1be2616c75b15ca)) (q (w 0x2f3c3ad46f98176 0x4bc05780bb0e6e 0x21544a24bcf8256 0x25162b086eb10fe) (w 0x24e24b9c97316b5 0x228609d86f91142 0x6a49cc43b0e6d 0x1a8c4ab4c378876))) (q (q (w 0x24e434046a38e02 0x313e0b4897a9273 0x4bc15882bb1859 0x6a616c12b0026) (w 0x11740944c638882 0x9dc13880d10a8e 0x231607688c48253 0x31963c184410e6d)) (q (w 0x246a633c3370815 0x3b446a4c698176 0x3b422e841298eb 0x175a643c6ad18f7) (w 0xfba645c0b30172 0x1a460f43ef882e 0x2d1e2318b46983f 0x29261e58a4911f1)))))) (q (q (q (q (q (w 0x18a4646c54313a9 0x19d435386e8991f 0x114c5cb4c978de6 0x161c04c84b6972f) (w 0x1444264854d0b0a 0x173a04cc5c116e2 0x25cc4254c9d8162 0x215419149738796)) (q (w 0x211c43d4323913e 0x1840d4487b90fe 0xd2437741a980ce 0x32ae4ff88229943) (w 0x125a4a6c2391299 0x32be2668cad89ee 0x2ada1f7c3d507dd 0x8045814ab780d2))) (q (q (w 0x2baa659c86304ea 0xd244d547ef8fde 0x32d621c88349357 0x22f2173c20105cd) (w 0xdf41934cb78446 0x2ebe2428bae864f 0x7660ec81d704b5 0x65e2428197162d)) (q (w 0x299a539c5c114e5 0x16fc51284190a9e 0x2c5e5c484f094cf 0x15843da4cb98b1e) (w 0x32f63d387ae9977 0x32fe1e183bd18bd 0x32f2660c0df0f51 0x13f42924cbd898e)))) (q (q (q (w 0x2b0e56c8ac29987 0x1b1e32686c711c9 0x2b662408b8b0959 0x33161dd83c118bd) (w 0x10bc38e8cbf139d 0x22ac3db85c50832 0x10fc62f4cbf8f6e 0x1c7439d843113d2)) (q (w 0x331e1a0835c93d3 0xcaa055c0ab0555 0x13342b54cc9847e 0x2aee55d845e8ad7) (w 0x169438986c70e19 0x332e43f89708d8f 0x12dc25c8059121d 0x24342898c5e80b3))) (q (q (w 0x3e44b0843f0862 0x17ec339835d07ee 0x24741db86990d2a 0x1a43d683cb0ede) (w 0x23e44b788648edf 0x243e080811090cb 0x315a4b7c43718bd 0x333e5068ccd89ee)) (q (w 0x104a4b7c42d12dd 0x1842e84cd181da 0x2e0c4be4cd380ce 0x10ec39d4cd59896) (w 0x1ef63de89d699af 0xea41d388591099 0x145c2358a508753 0xc7c01183e8909b))))) (q (q (q (q (w 0x130465040238292 0x2d165a285a694a3 0x300a517c06d145d 0x11f2262c485098a) (w 0x117c1f24c038fae 0x39c1434ca18172 0x17244f44cd9849a 0x3376267853699b7)) (q (w 0x1ed421c87bd0f6d 0x13f23dec43b19b6 0x10543de4cdb80f2 0xd41c683308f7b) (w 0xe3605b8c9c806b 0x23aa221c3950885 0x2c1a475c2a103ca 0x10e43e84b078942))) (q (q (w 0x9fc2ee4c9d8fd2 0xa2a2eec24504c6 0x86e0c282810436 0x4424288930975) (w 0x9ec131489387ba 0x327a13dc2450542 0x1214157883b04ba 0xf741ec854f0016)) (q (w 0x224c25c40a98152 0x121405280a904f6 0xeb4073897c814b 0x4425d84b90516) (w 0x91405285590552 0x97c01c40a9890a 0x177406180a11076 0xaac15182a90152)))) (q (q (q (w 0x91424280a50ab2 0x99c0618038814b 0x74c0ab849903e6 0x5c1228485030a) (w 0x97c63840a9814a 0x28410d828703a6 0x2a40528017048a 0x7cc13340a1890a)) (q (w 0x86a054c1570932 0x28405481d301c6 0x9142428017014a 0x74c1f08a008143) (w 0xe427c837304ce 0x240ad849912fa 0x1e0c0958b4c814b 0x624052830e83e7))) (q (q (w 0x12e425b8281025a 0x2960508245090a 0x12140ab80390151 0x109c1f040a9848a) (w 0x15c14582a90ab2 0x91424281890976 0x26c3f3425d8142 0xc3424b85271222)) (q (w 0x121412e86810d56 0x2a40e980a50142 0x1564213800e84bb 0xcb413382a30a26) (w 0x9740ad849b0072 0x294122848503a6 0x1e6c25d425d8152 0x9740c285210436)))))))) (q (q (q (q (q (q (q (w 0x86e0528245090a 0x1dfc5aa88db16b9 0x126429383371222 0x1db43b4897703e6) (w 0x86c095812d18ba 0x128424480a50a0e 0x52052c245090a 0x15641eb8a0d195a)) (q (w 0x25f402b828b0552 0x2c8c0e98245096a 0x2944568485154a 0x18742e641f38a26) (w 0x1f9c10dc5630dea 0x4cc0ad825d8cf6 0xc3212fc18902c2 0x97a13dc49b1302))) (q (q (w 0x9ec37f85271222 0x2840f984bb0312 0x125c05288ad090a 0x12ec0c4827b14fa) (w 0x22b4050848503e6 0x56c13d41f3814a 0x12e425b8189061e 0x29445680a1090a)) (q (w 0x152c3f340a583e6 0x149c0b080691222 0xc3c24b89eb096e 0x5440ad8a7d0cf6) (w 0x1214050827b0266 0x7ce0348a848313 0x1dfc0f98afb0cf5 0x14a419b83151222)))) (q (q (q (w 0x25dc24d84b90a4e 0x34095812d17c2 0x4b624280a10312 0x3a0c4c34d187d) (w 0x97e186832d0a26 0x56c293891104b9 0x97c24d84970266 0x61405481d30d2e)) (q (w 0x1bfc25b897702c2 0x4b405082450976 0x61624280a50312 0x3c34b8aa503a5) (w 0xc3c0ad849b065a 0x4b405082450152 0x6141a484850312 0x174c5d240a1814a))) (q (q (w 0x4b4050800d0256 0x28624280a50312 0x462052c0cd0e89 0x1d42054c10308ae) (w 0x10ec3a7412d8876 0x9761e483e6830b 0x97e3c880cd0f25 0x1eaa050c4c10141)) (q (w 0x9ee3d487b50136 0xa22140c31d17dd 0x1fe2144c28b116e 0x2d32150c6eb10aa) (w 0x49e27a8c57024e 0x65a154c5c91729 0x97444841978986 0x2d443b488c3179e))))) (q (q (q (q (w 0x5c2c089030d56 0x1d5a12ec013001a 0xc74264833703e6 0x31740e8851115e2) (w 0x21ba155c59f0eea 0xd821d6ca05178a 0xf3c66983d78772 0xeb41a08c250e32)) (q (w 0xda431286870dae 0x25c42408b050cfa 0x1bac43f831d14c6 0x1bcc33a86e91172) (w 0x21fc1f543d98aca 0x99a290c5650dd6 0x2bc05d875b15c2 0x1bac095812f0a42))) (q (q (w 0x1b8c13345218aca 0x4bc05780bb0eb6 0x4be18a81310256 0x4c409586df1289) (w 0x1bac42a8315025e 0xaac1ec87710aca 0x14842cf87630ef2 0x6a098c25d0f06)) (q (w 0x1da420a85c115a6 0x4c00680170262 0x1db404d89388263 0x5c00680130262) (w 0x2dc410789128263 0x2ec413a425d94e6 0xf3c38c42ab84e6 0x181430485cb1916)))) (q (q (q (w 0xfaa1ecc06100ce 0x81448345219942 0x275c15a82bd153e 0xb7c37a864d0f62) (w 0x1e8c2bb888b0742 0x1eac2ae86e910ce 0x326a2a5c8ab0f6e 0x189c2eb88fb0636)) (q (w 0x164218dc50b1376 0x76e15e830103b6 0x8fc49b84a304e1 0x2e14225831b07ea) (w 0x1c8426d89e101ba 0x215437a864d04d6 0xcf437986750dd6 0x1ba445c884f1382))) (q (q (w 0xf4418d40dd8abe 0xb8c2d08845106e 0x136c19e89c101ba 0x1bac42a826b0e42) (w 0x19d437488b9109e 0xd6206ec55f0de6 0x18ac1cc84f10642 0xdfc4dc431b89b6)) (q (w 0x19d4375885511f6 0x17421acc55d0de6 0x17c418d8399007e 0xffc1fc83d107a6) (w 0x188c5f586d515de 0x219c42786270746 0x36c4398276807f 0x40408e431b8796)))))) (q (q (q (q (q (w 0x128e21c88e287eb 0x204a02bc05706a5 0x1304377435388ba 0x17361ed8b968b43) (w 0xea22eec3d51701 0x136c54f43a988d6 0x1b7e18e887a88d7 0x6a2183c3070ec9)) (q (w 0x161422a41a980d2 0x252c37544558b82 0x1bbe27481a08dc7 0xda237fc2eb142d) (w 0x36c2728243188a 0x70c4c180d901aa 0x13941b484d909be 0x26623180988387))) (q (q (w 0x1534489820d0971 0x1d962318b708487 0xed23bac4630dfd 0x112c5a247798776) (w 0x1e6e62386dd06d2 0x164a169c1c705a5 0xeec54047f98af2 0x4403748138782)) (q (w 0xb7c36348458016 0x21ce2668ba08d8f 0x83c118858303a5 0x171c1e3853911d6) (w 0x19405c80f88b07 0x9b40ed832a80cb 0x9b6120823f0a86 0x21ee06684390fe9)))) (q (q (q (w 0x303a445cb570755 0x9b413b48918736 0x9ac39082df04e6 0xe641cb8aee84db) (w 0x92c63981d2872f 0x23ac08e43998aaa 0x224e05180ff0222 0x22de3a184390ea1)) (q (w 0x8061008209095d 0x8261af832706b9 0x11f2193c09b1061 0x1064218899b0752) (w 0xea63a8845b0b7e 0xea4461c38508f9 0xea620c85bf08b6 0x19f422f8cd3198d))) (q (q (w 0x236e1e683cf160a 0x1f32471c82906ad 0x21e43cf490786a6 0x24e4471880a9273) (w 0x4b43fe48e38f3e 0x1d42471c8e31273 0x11844cd8945887e 0x247440b497788ae)) (q (w 0x2e1c410497d8796 0x23a24c0c8e313fe 0x1fbc4d28083030e 0x2d6c19b873115d6) (w 0x130c242826b11e2 0x12e42838b92830f 0x9cc13b854302c2 0x130c0c3864b0e22))))) (q (q (q (q (w 0x36c16f859f090a 0x185c4238be6830f 0x8fc19589b7026e 0x4de13982770a8e) (w 0x292405c80b315fe 0xf2c4108187102e 0x1ff406d89ff00d2 0x20a416f89810836)) (q (w 0x25dc47181910fd2 0x21fc244897c830f 0x147c489497d8c8a 0x29542d885b303aa) (w 0x4dc19f85d705ae 0x2ea405c80b31042 0x36c4ff80691492 0x1fa4414831d12fa))) (q (q (w 0x16fc4bb88e30f06 0x147e1e58187106a 0x27fc410847b19a9 0x61c41a83f111c6) (w 0x266a0c3c51f102e 0x273a23dc42d086e 0x21cc50f8355076e 0x61c405841911c6)) (q (w 0x19d42e4812d0ffa 0x61c4e2880a8a3f 0x4a24bbc12d0ffa 0x1b2c4bb882102d2) (w 0x20d416f851f0c96 0x61c40584190752 0x4a6471812d0ffa 0x34434d88a51041)))) (q (q (q (w 0x1d4409989490fba 0x1e0c057893f04c6 0x32fc122828f1016 0x26844104187902e) (w 0x304434a8673164e 0x238c40b8a1f030e 0x106c3fe84191016 0x4a43e68cbf051e)) (q (w 0x238449e8a10830f 0x27e4143818d0fba 0x9143c180d11076 0x87439843a98142) (w 0x66c4fa821f02c2 0x1d440998949033e 0x3e4057893f04c6 0x2c6442785f30c2a))) (q (q (w 0x61c05088210752 0x1e0c65f828f048a 0x1a409487cd0322 0x106440583cb11c6) (w 0x307a0c3c41b0ffa 0x67e1e58b1910b6 0x8761e58963164d 0x2caa1d4c44d0609)) (q (w 0xf2c3b9451f8b92 0x112c1d44615867a 0x67c06c80d50c2a 0x85a1d4c0bb043a) (w 0xea441a8a250aa2 0x67c068851f0ace 0x1f340c888291042 0x106440588e30252))))))) (q (q (q (q (q (q (w 0x31e21d4c41b0ffa 0xf1c218899b09ee 0x94447181910b92 0x61c1d484850986) (w 0x12e413f88d48a3f 0x17244d0851303d2 0x147c13fc3bd08c2 0x1f343c187310ea2)) (q (w 0xea424284c30252 0x4ec45143a9830e 0x2ec1d48817143e 0x202c3fe83cb030e) (w 0x61e47184190836 0x229c34c854712f1 0xea605d813b0df2 0x147e43f8847135d))) (q (q (w 0xea465f85c91119 0x61c47181290f9a 0x202a094c939102e 0x26f4203456786a6) (w 0x4a42e4856a880f 0x19840c94129830e 0x60426b41878c9a 0xc9e09483268327)) (q (w 0x16c226bc2b9039d 0x1fba234c58508d2 0xf6c233841319a2 0xf341e783048c2b) (w 0xa1a325c3eb07ce 0x2cd41b046cb848a 0x8dc53846f9833a 0x1dce56d82650b5e)))) (q (q (q (w 0x255c27480690df1 0x5a43398619063a 0x1dcc3228649108e 0x5a40348ab50266) (w 0x22bc1f54773863a 0x1be235fc31d0d7e 0x1a6434a861d0ce6 0x1afc4ab84e91236)) (q (w 0x1a43d58773015e 0x16f40b4831d1142 0x246a37ccb2d1002 0x1b14134887f015e) (w 0x14643a288f71292 0x4cc3b686f90a0e 0x13542b4813b0f56 0x15a60c884890942))) (q (q (w 0x2fc178863d0d55 0x25943a28949018a 0x1db42b487c1127e 0x135409d87ab0266) (w 0xbc60c884890942 0x1c0c11b865304c1 0x117c34788af0bd2 0x15dc24088051236)) (q (w 0xcec5c5886e89ab 0x2be426a45698a12 0x12041d487ab0d7e 0x2f2226ac31d0ad2) (w 0x4cc26a880d05e2 0xf8c20e81c1055a 0xc7446683410902 0x10744d088030d7e))))) (q (q (q (q (w 0x2aec00342f187c6 0x1c6415683cf14d2 0x211c53188b901f2 0x19bc33685fb10fe) (w 0x200c24082f10cee 0x1a440287d51342 0x202a003c3e3083a 0x1d12003c0070882)) (q (w 0x135640582f18882 0x17ac2e780710051 0xa64a383b90d0e 0x1c14787c101a6) (w 0x233402383950e8a 0x1c0c07c89b71466 0x22bc2fd861d0ce6 0x1a418e86990d2a))) (q (q (w 0x1afc1d487ab083a 0x246c3ea83e309aa 0x58455981c0800f 0x238445282831006) (w 0x98c4ad81331292 0x1db41478245127e 0x25c454d8a32808f 0x1bcc43f8a630cea)) (q (w 0xc742b281f30dd6 0x1a4078813680e3 0x295432680b90166 0x322c034861d136e) (w 0x202209bc7d5100a 0x4dc3e0804700e2 0x1a418e88050faa 0x1d1405783a90f56)))) (q (q (q (w 0x20143ea8070826f 0x1f0406b81668ad3 0x4dc2b48809008e 0x1a418e80af0e8a) (w 0x187432683a90f56 0x11f42308aa8808f 0x20242e4843f0862 0x1c9c0388745078e)) (q (w 0x20143ea8047000e 0x151448e400789aa 0x25c41ca8a4f15f2 0x1a643608a33119a) (w 0x1f5426a80070cee 0x1412003c31d100a 0x1b72023c1f50722 0x29dc1af41378396))) (q (q (w 0x1b5c36c862519a6 0x7a412e41678a1e 0x144422a85b3198a 0x1ea20e5c5c10eb6) (w 0x24944a741f599ae 0x2f6c3d587a9067a 0x120424485bf14ce 0x331458a85ae84bb)) (q (w 0x1e1428884550a9a 0x1faa1c8c5c90eb6 0x13b456c80b30172 0x1d8412e821d0a0b) (w 0x299c3d583910f5e 0x249403487a50f62 0x17245ed87a90912 0x10644ff87aa84bb)))))) (q (q (q (q (q (w 0xa543be85730f5e 0x17240c8825d0f46 0x29843d5425d8f6a 0x6443d1829513fe) (w 0x14144a745698f6a 0x1e943d88925043a 0x141624080690912 0x1ea41798b7b12dd)) (q (w 0x299c3d587610a0a 0x97426387af0ad2 0x217a12ec7b50b92 0x106c6018569886e) (w 0x17243b085050f52 0x27a22f4c4a10f6a 0x17a43d585eb8832 0x17aa2f4c7b50b92))) (q (q (w 0x25c428a45eb8b92 0x187443f897b136e 0x145603487130e16 0x17c42fc861b136d) (w 0x2f641fb8c2505c2 0x1454577879b0b4a 0x12dc25d850702c2 0xcfc19b857700d2)) (q (w 0x17ec27280f887ef 0x272c35f86990926 0x1a424487a5184a 0xda4665870a8a2b) (w 0xfdc23f85150f36 0xcfc3d787a50f62 0x1456275840487ef 0x272c1fe80b90385)))) (q (q (q (w 0x21fc42a884f12e2 0xfdc466866f0cda 0x145424489250f4a 0xfe20e1c5770796) (w 0xce422688cd10a2 0x17ac3d583cb0386 0x131c5ed87a9124a 0x9743dc85e90f5e)) (q (w 0x70e24487b50b92 0x9763d287b100e1 0x251c54341c38386 0x70c0fa43198632) (w 0xfde2bb8b928387 0x2cfc3d489250edd 0x100426385c917b6 0x27fc3d7877d0f72))) (q (q (w 0xa543d18cbf0b1a 0x213c32a45e98322 0x15445df461b8c86 0x10042248c028ca7) (w 0x284c57a87a30f72 0x134c2e48cbf0836 0x19de3898b928cab 0x3302360cc250bf1)) (q (w 0x2cda32ac7b10caa 0x2bb461d46d98462 0x14f429d84e90a0e 0xb6c38e83c70db2) (w 0x17243ad829d056a 0x317a14eccbf0aee 0x250c4b0843104fe 0x12143ad84e909ee))))) (q (q (q (q (w 0x17245ed87a90796 0xe443dc8cbf0aee 0x17241e38c79098e 0x1c7424284c70caa) (w 0x1ee414e81c30f5a 0x1e2465f84c70722 0x8c466d41c38caa 0x10c446a843f18be)) (q (w 0x1c8c3d6427f8eb6 0xa7457985050a4a 0x217c23087b900f6 0x1f5c2e48cbf08c6) (w 0x1cec3b087af0e3a 0x127a14ec6550f12 0x1de4048852912b2 0x1eb4039802b1312))) (q (q (w 0x317c3d386b3010e 0x10fc02b80e901c6 0x10c414e8c0304fe 0x1ea43eb871d0e76) (w 0x19543c485c917b6 0x1e2202bc1c30f5e 0x13343d68655197a 0x15a43d4405780ae)) (q (w 0x1ea420d8c0300ae 0x1e242f485c900ae 0x10c400a40578caa 0x15c2f587aa8387) (w 0x9fe645862680af 0x1b541b484f106e9 0xe4602b8cba853b 0x7d2282c0790c71)))) (q (q (q (w 0x14a602b87b50136 0x211c1db8929091d 0x8bc2b186eb12a6 0x11fc3ad80ed14de) (w 0x1ed419b81810972 0x1324454892500ae 0xede3de87a90912 0x2c7c19b845d15bd)) (q (w 0x322c40e45698f52 0x14fc2a285a50e32 0x17a4492877a8bd3 0x15a4033806107b2) (w 0x19d40768a6f03aa 0x1bcc43f884710ce 0x141c2b086eb0dd2 0x1ec43ad8489076e))) (q (q (w 0x6443de87a90f4a 0x15c3da84c90302 0x93449a828a876f 0x1acc0e983dd01ce) (w 0x15a63ad8153029a 0x2d5416b83991511 0x141c2b48b4d0f6e 0x12145fa84c51912)) (q (w 0x60426483b70f5a 0x1ee429487ab0eb6 0xa221dbc0570f6a 0x2d5416b805701da) (w 0xd7418a85bb0f6e 0x158c03486f30cea 0x1ed425089a3066e 0x1eb426080570f12))))))))) (q (q (q (q (q (q (q (q (w 0x2f740ac85968513 0x317c1ee84f70d66 0x624528861519a2 0x2bbc22484850982) (w 0x1ed42b086e910ce 0x49c3d644c580ae 0x15a426287b68ad3 0x1eb43de8289096a)) (q (w 0x1ee429487ab0a0e 0xe5c14e4289876e 0x2d340a487b70c16 0x4cc0eb8317063e) (w 0x66c0ce891906ba 0x12e425b8161066e 0x215443386750982 0x1bac37486f30c3a))) (q (q (w 0xa242b180690dea 0x1e943d887ad090a 0x14a43d587bd0f52 0xedc3c487b50f72) (w 0x9743d4414980ae 0x15c3da87ab0f7a 0xa0455684f284bb 0x23341ca8a8b136e)) (q (w 0x97449286c300d2 0x1bcc30e887f0cea 0x12242b186f50dd6 0x1ea41db87890292) (w 0x1e9429487ab0f7a 0x52602b87b50f72 0x9ea12ec03117fd 0x305a144c05719ae)))) (q (q (q (w 0x52423781490a22 0x5260a482f30512 0x104a144c03503ed 0x2dec2a787171796) (w 0xbcc23785c1136a 0x9ec07681490f72 0x317a1dbc05707c6 0x1acc38e86db00ee)) (q (w 0xa6c0bf81a70356 0xf6c1458285198a 0x9ec076855707ba 0x1c7203bc05707c6) (w 0x1dc209852f0db6 0x9ec22e80ed0292 0x337203bc05707c6 0xf643bd41a789f2))) (q (q (w 0x24942408ab1163e 0x1e940c881a70f5a 0xa7453283a28517 0x1edc5aa83970a16) (w 0xdf449284f90b06 0x1a448c81f3163e 0xf1c118828b0f12 0x104c19b88c10e3a)) (q (w 0x21fc3d287b10eb6 0x219c3758855108e 0x158437986750dd2 0xf8c13d87b50f5e) (w 0x75416b859f00ae 0x155c14d8406896b 0x101c368828a880f 0x1ebc3ad83371182))))) (q (q (q (q (w 0x9ec1ed8cc50292 0x1eb2145c05707c6 0x1c72203cc73123a 0x5844bd821f012a) (w 0x271c2b7804d00a2 0xa2c20387890536 0xf242a983db198a 0xba417788e1096a)) (q (w 0x18743ad845d00ee 0x1bac423887f0dea 0x5242b086f30cea 0xf8c13d80ed0f6a) (w 0x7d41db859f00ae 0x1d8420587aa80a3 0xe8c14e4077866e 0x9ee18b83548293))) (q (q (w 0x151413a8add0959 0x1752145c5490792 0x9c51343b785ba 0x3742a543c98042) (w 0x215443381db1726 0x1bd437586e90cc2 0x22ac3db85770722 0x1e8c16f87bd0f56)) (q (w 0x37602b87b500a2 0x121423581f910d1 0x141c1d082b50982 0x76c41f89d70f5a) (w 0x1ec42bb807116aa 0x19843d182df0f4a 0x219c37588550dea 0x1ebc02885610dd2)))) (q (q (q (w 0x1ed43c480dd0f52 0x8a203c70900ae 0x188c3028857055a 0x151c2a4823f0baa) (w 0x232413b81d70442 0x101c0b48ab71846 0xb7c3d287b100d2 0x1bd430e864d0f46)) (q (w 0x1584375884710fe 0x1443c480dd0f52 0x1eaa06ec0570f6a 0x1e8c224845b17c6) (w 0x1c40fa42ad80a2 0xab40e584c10f5a 0x1e943d885610dd2 0x1ee43c480570f6a))) (q (q (w 0x2f0c45541cb81ba 0x1edc52d81ca83eb 0x1ee42e0851103ea 0xcdc5b141cb81ba) (w 0x34406d8a2d0f56 0x216413882770a8e 0x118c37488b914b6 0x1e8c0b486f50c9a)) (q (w 0x153c65142ad80a2 0x151c3d5827116c6 0x12ac06880db066e 0xab42838acd095e) (w 0x1bd4374864d1172 0x1443d181690abe 0x72c3d780570f6a 0x1e2406e87b90b82)))))) (q (q (q (q (q (w 0x145c0dc87b681bb 0x1ea449285208373 0x2be4437833b00ee 0x116c3d884890902) (w 0x1e8c5f6884710fe 0x287203bc7af00a2 0x72e22d85c10eb6 0x6d40dd804d031d)) (q (w 0x6ee11784cf029a 0x72c0dd80770f59 0x3740288057052e 0x22e437585190a0e) (w 0x1de1c881b90dd2 0x19d437486a70f5d 0x1eac3d185610de6 0x6e602b87b500a2))) (q (q (w 0x6e203bc59f00ee 0x24ec29c41b98b3e 0x1bac3688cc510aa 0x15842ba85870b0a) (w 0x1edc0dc845b0b5a 0x1d6c2e0807703ea 0x1de06e80570f6a 0x255c27487d70a71)) (q (w 0x13a447d41b98f5a 0x1224267886d0a6a 0x211c3d780dd0372 0x1ea42b086eb10aa) (w 0x15c3da80770f72 0x374119871c8373 0xd8c4b8829c8377 0x2eca0e5c6af089e)))) (q (q (q (w 0x18c41d18225056a 0x76c28585090396 0x1edc2bb8b55107e 0x1e943d881b90b8e) (w 0xb7c3d780dd0322 0x1bac42a887f07e2 0x19840dd86e910ce 0x1e8c3d485610dea)) (q (w 0x15c3da80510f7a 0x120a0dcc0770f72 0x2d5437a895f0c9a 0x22ac06d87b70ac2) (w 0x1e8c02b87b50f56 0x2d5438441bb80a2 0xb7c0dd81b90a0e 0x1e8c3d780770f72))) (q (q (w 0x1de02b87b500a2 0x152406b8b571861 0x814464827701e2 0xe8416f8a2308d6) (w 0x219c0ed883f14ca 0x1984326887f10aa 0x2d5437a86eb0dd2 0x1eac3de87a90ac2)) (q (w 0x6f43db85771316 0x1443d187b105be 0x132425080570f6a 0x1ee2028c0dd00ee) (w 0x37403b80510132 0xf640a240518eb6 0x1de1d784e680af 0x2c8a04cc0d31605))))) (q (q (q (q (w 0x187a06ec4850982 0x5162bf823f05c6 0x2a020dcc8871095 0xed20ddc45708c2) (w 0xef4108408d811a 0x6f633f80150096 0x6ea046c04f0119 0x43c4b341cb80f6)) (q (w 0x74c33f8589049e 0x21c04280831502 0x1cc03d80790ee2 0x3fc0de81d283eb) (w 0x4741fa811f0206 0x1ec03c877103ea 0x2520dec1cb00e6 0xbdc107808d077a))) (q (q (w 0x1dc417688e103a6 0x2d3c3608368811b 0x141c2d2870b0e22 0x10041de844b076a) (w 0x3341e588170aee 0x23a406880eb1002 0xe4c04681cd1866 0x1f0c16b87d91022)) (q (w 0x1dc4176881911c2 0x10c4540408d807a 0x10ec3f9808d00f6 0x23603c81bd0396) (w 0x20444ff80df0f29 0x29c0878ae681bf 0x1cc33f881106ae 0x11aa053c8010846)))) (q (q (q (w 0x1c440ed85a5040a 0x37c2fc865f0e06 0x302c1398277047e 0x100422680a71932) (w 0x200406688170aee 0x3fc08c80d101ca 0x1fcc046867f0146 0xb5c0e580730876)) (q (w 0xbb440c88e10f86 0x2363b88079037a 0xf7c152810d0159 0x45454081d30cfe) (w 0x45c04380850106 0x1ec03981bd011a 0x237a046c77100f2 0x292a051c5e7030e))) (q (q (w 0x29e1348bd10832 0xec4056c9ff101d 0x26c40a893f0f86 0x178c02880a71002) (w 0x23ac0838101113a 0x47c08c83b50f2a 0x1dc4025804f00d6 0xef404980910376)) (q (w 0x10c421f8a81010e 0x37e2f18050814f 0x6ec04983f50db1 0x2a0404383bd0ee2) (w 0x41e0468431087e 0x23ac08881010db1 0x24433f802d020e 0x2341de80931126))))))) (q (q (q (q (q (q (w 0x6ec2188a81010e 0x2340538771087e 0x1d1c3948441102e 0x29e1208cc8811b) (w 0x41e40583270ff9 0x84c10380f30335 0x35c326861d0bce 0x221437a82e301a6)) (q (w 0x4360b485630246 0x142c0b781fd0415 0x32ca087c2e50406 0x193451441158472) (w 0x48e22d86fe822f 0x1ffa0c3c6ed0341 0x1d0a0ddc80d0136 0x2f4a0dec7450136))) (q (q (w 0x1fd20e5caa90136 0x96a0fac8030136 0xafc0d0820383be 0x83e43d88028417) (w 0x14ea108c43b0e79 0x10c439e421380b2 0x1262120c38f1676 0x144c12084970712)) (q (w 0x130c14a84770426 0x26842e482a90836 0xec4e14241890a 0x1f041ab82408077) (w 0x1f1c20d84190f7e 0xacc42442418552 0x23441cc8192849f 0x2a9414886910a56)))) (q (q (q (w 0x242a0c9c4850986 0x68e0508b110346 0x260a0c9c1931469 0x140417842a58a86) (w 0x8d41f681a28553 0x68e261848509ea 0xfd400783af0b41 0x162415742358862)) (q (w 0x11cc11a82d1088e 0x106447080a1090a 0x32bc27c812b03a6 0x2845978baf13de) (w 0x68c24284c3154a 0xec63c42358836 0x109c5b3403b8932 0xa8c08842ad8b12))) (q (q (w 0xab41f0844711da 0xcc4125800b0156 0x13e427b81d31856 0x172401a88ad0076) (w 0x130c55280a10832 0x106c11a81a3090a 0x2fd201ac241170e 0xd612080350326)) (q (w 0xa5201dc3a509c1 0xaf41d140ab84a2 0x68e15282568327 0x1d0a11ac3a90929) (w 0x90622080a5814a 0x97c40083a90fe1 0xd2423684128497 0x97e1d4874684af))))) (q (q (q (q (w 0x2502151c3a9102d 0xb343f842a584a2 0x10c421f800e855b 0xb361d48818855f) (w 0x1e14288854d0b5d 0x14442a6899285a3 0xd5c14a42e38f0a 0x140412542958f8e)) (q (w 0x37c156424b80a2 0x2684148824b0252 0x131c2e48bdb1222 0x37e2638ba1006a) (w 0x2e843df82950f81 0x37c26385c917b6 0xaec13c803a8497 0x15dc02887c70e42))) (q (q (w 0x19842fd85e710ce 0x1f0460886990d1e 0x2f1c43886370252 0x24bc1d4878b0496) (w 0xd43e184a100a2 0x17245ed80df0f7e 0xce4014403b898e 0x26dc4668a3301aa)) (q (w 0x19cc3818bbd01f2 0x1a5445785fb0c3a 0x1a460886bf0d32 0x1a344a383b88053) (w 0x28cc6298339184a 0x19cc35e8703119a 0x35648e8695115e 0x1f0c01483cb0e42)))) (q (q (q (w 0x1f045c881290e42 0xec4598ba10f16 0x37c3df80351256 0xa626385c917b6) (w 0xfa01ac3a90ff9 0x12f201dc9270672 0x236201fc5130692 0x203206fc743018a)) (q (w 0xcfc652424b8c1e 0x333451b8196852b 0x23340cbc3150f1e 0x1d4c35086730862) (w 0x203406d83cb07fa 0xb96014824b0f42 0x182445e8c5b06e9 0x2cc6458aa317ee))) (q (q (w 0x24741f28a650172 0x21fc42a861910ca 0x9ac39085f50bee 0x33419383cb105a) (w 0x65c1f24389867e 0x9da0cbc80d0796 0x1fe45c482fb0656 0x22bc326870314ca)) (q (w 0x107c2bc81970d32 0x2cc61286af08a2 0x1c841c4806511f2 0x334193882d04d6) (w 0x1e8401480db04a2 0x203419f83390496 0x107c5fb438985ca 0x23e405983e5032e)))))) (q (q (q (q (q (w 0x1a9434e85fb10fe 0x36c17283891082 0x1e8440683cb105a 0x21920cbc0290496) (w 0x65c028880d0176 0x65e014824b0f42 0x65a125c2391201 0x84a0cbc4b3138a)) (q (w 0x1214014826b08ee 0x84e5ca8b3f0986 0x1c8413980a704ed 0x14745bc42e584d6) (w 0xaec05188768713 0x21a40e38386871f 0xb7c1c7405980b2 0xe3e18e8790870f))) (q (q (w 0xbd604282f50239 0xc3a1c8ca830655 0x9b21ccc2af1962 0x1bec2f9864d00ca) (w 0x2d6c30d86a50cae 0xe8e1e582df01b6 0x2b8a1d2c06505c9 0x11c42d643af801e)) (q (w 0x25ec15a83908763 0x2440f380808723 0x10fc3a14081812a 0xf7e1d083aa87b3) (w 0x1a7c13b8c3516b5 0x2e4c389870d0c9a 0xf8601480db05be 0x2e4c1f081170e25)))) (q (q (q (w 0x45e01480db05be 0x1d120e1c43f0385 0x144c5d381c3022e 0xa4c014826b0a0e) (w 0x26843c281970aee 0x45e02884850986 0x4a408b85c90425 0x45e5c38419024e)) (q (w 0x22ca0e1ca6316fd 0x35452442138996 0xc741e5826b0e42 0x24342898b1a81ab) (w 0x16341e3843f0862 0x1dea1f0c5c9098e 0x184406a82ab0a8e 0x128405c8c8b0c12))) (q (q (w 0x193419f831d01b6 0x14c434a86bd0d32 0x356014826b0e42 0xaae39c83e10e35) (w 0xa406a8a4906ae 0x268414982aa81ab 0xff43508673119a 0xf2c06d805101aa)) (q (w 0x101206ac029063a 0xf2c06a84d909be 0xaae14989a081ab 0x14406a80070f26) (w 0x1c109879281ab 0x35409485c5019a 0x172417140d580a2 0x45c06a808c8427))))) (q (q (q (q (w 0xb440cb408d938a 0x35601482d705be 0xd543438ab90771 0x218419085e5137e) (w 0x58c2a18547047e 0x35413b827305ca 0x26dc12081290b92 0x191430b866f0d3a)) (q (w 0xa43f880db0fee 0x19da168c0690fe6 0x16432681970a0e 0x14fc23f82730f0a) (w 0x131c014826b0a8e 0x1c4c1fb405981aa 0x141c288864d032e 0x13a4276853305ca))) (q (q (w 0x35606a84c70052 0x163c4868577146d 0x3543a18431087e 0x1fdc2c680590926) (w 0xf1c26387f30322 0xa406d85c90e4a 0x164120812880b3 0x215442387f11342)) (q (w 0xaac3c8405985a2 0x45c4e2808d00b2 0x1665c3841b00a2 0x902046c015075d) (w 0x17145c784190836 0x15dc3238bac81ab 0x3542f1880a822f 0x10ec4e287f100b2)))) (q (q (q (w 0x27a120c9c50e8a 0x48418383d301fa 0x1374300894d0272 0x9ac39086230c4e) (w 0x190c13a8163109e 0x28fa04fc23901b6 0x188433240fd856e 0x35606a81288243)) (q (w 0xaae15f86330b21 0x27e11c8255013d 0xaec5dc8aab0c89 0x2da426e862285a3) (w 0x8e4135872104aa 0xa4168805884ab 0x84c12080d5032e 0x16614980508053))) (q (q (w 0x3563f183150665 0x3961ee80e50819 0x85a0cbc2d9076d 0x272401480d10ca6) (w 0x2d1a109c0290f2e 0x144147824512b6 0x16fc10980af0176 0xbbc0c642138eae)) (q (w 0x19ec1268285050e 0x1b6401542419662 0xa161648050849b 0x24ea149c9d11635) (w 0xb262d685390aea 0x3e201bc03700a1 0x9fa168c067016e 0x1ba13fc16f02e2)))))))) (q (q (q (q (q (q (w 0x2fe2015c0950056 0x1e44c3808f009e 0x31c028404f80ee 0x14645be85ae80ef) (w 0x31e2378174811f 0x2dea0bac96900a1 0x32c406742e38b7a 0x11a2067c43b055e)) (q (w 0x10e43fb42e585e6 0x124c3f943079052 0xcce25084c10612 0x248a1abc33d1719) (w 0x1421dbc6990e0a 0x55402842c7858e 0x52e0a5805082ab 0x142130c26100a1))) (q (q (w 0x20e4028426584ca 0xf8641d805087a7 0x142131c26300a1 0x99c028428f851e) (w 0x9a6134805084cf 0x32a1f6c86b00a1 0x31402840cb84a2 0x2fe05f8050818b)) (q (w 0x142061c0c300a1 0x53c02840c98192 0xa361468050829f 0x142122c24500a1) (w 0xb040284247848e 0x5460a880508583 0x1420abc15700a1 0x94414d415b82b6)))) (q (q (q (w 0xa5e12882968537 0x1420aec25102b9 0x24cc02842cb8596 0x10164b2805087ef) (w 0x142203c7dd00a1 0x24fc028440b9292 0x107e4888050881b 0x142211c9e300a1)) (q (w 0x2374028442791e6 0x11464fc8050888f 0x14222bc9f300a1 0x245c02844719212) (w 0x11fe3f0805088e7 0x142241caa700a1 0x2b3c0284493949a 0x12d657b8050895f))) (q (q (w 0x142261cae500a1 0x2b5402844c58c7a 0x132e3ac8050898f 0x14226ecb3300a1) (w 0x2d2c02844e1927a 0x13b65ea805089cf 0x142279cb1d00a1 0x9444b0451d9802)) (q (w 0x14ae2f780508a53 0x142297cc5900a1 0x301c0284531912e 0x153e1288ac28a97) (w 0x142246c2510919 0x28402845699646 0x15be36580508143 0x14206fc0df00a1))))) (q (q (q (q (w 0x944067405181ba 0xc9445f876a819f 0x8400f895081bb 0x1fec01487f48043) (w 0xc9606b8c3884a3 0x15dc2d283df107d 0xe5c448835e87bf 0x2f409c88988b07)) (q (w 0x2f431f825a8273 0x162637a85e70dd6 0x16be07480e30d55 0x13dc29e8383093d) (w 0x16ee05b89f68707 0x99a2dfc70715dd 0x64a160c2470582 0x21540d14193856a))) (q (q (w 0x2ac427845c5913e 0xdd436785e98bae 0xd644dd85d50c4e 0x9cc2538171047e) (w 0x21545aa850b04ee 0x288c37986750dd6 0x17ae2b086f50c9a 0x64c31386d50bd1)) (q (w 0xeac3fc8375056a 0xc841eb45e986b2 0x113c1b1837509e2 0x1b3c35485d719a6) (w 0x71431386230d0a 0x129c464823f0baa 0xd5c2f580d70bd2 0x19d45aa850b0a12)))) (q (q (q (w 0x15dc33081db0de6 0x193451186eb10aa 0x1ba4433883f0dea 0xb7c3e887f70ac2) (w 0x22ec4ef83fe838b 0x23ea190c867109e 0xf5e2258a4f06fe 0xfec19085450665)) (q (w 0x9b2190c84f0fa2 0x1fdc1eb8355004a 0x215432686610fa2 0x17ec47c86f30cea) (w 0x211c190844d0dea 0x1ff42b086e90dd6 0x36c4ff87f50a02 0x1324415426d8fe2))) (q (q (w 0x9b43c883570fea 0x9b63f885610dd2 0x22e413885471459 0xc8637a86e90c9a) (w 0xcce2c284650b59 0x11ac0348a311485 0xad4326861d10ce 0x1bd437483a1057a)) (q (w 0x157c4f08b5513ae 0xf5e16f8791038a 0x8cc39a8a2f0d01 0x11cc3fa8725078e) (w 0x157c3a182a104da 0x202a0e2c1c507ae 0xfee3fe83d7920e 0xc82193c0cd064d)))))) (q (q (q (q (q (w 0x6fc62a432182d2 0x1ba419088b905ae 0x11960de874e837f 0x31222eac3c70055) (w 0xeac64145e9826a 0x17be0b486c68757 0x17ce27c8157093d 0x17de42a8b0d093d)) (q (w 0x146e2cc851b088d 0x1ce22ccc1550925 0x17045bd45f98876 0x183e4eb87a08c03) (w 0xee2bb88670075 0x15aa308c15704cd 0x2ec06a456b8836 0x6e206ac8550576))) (q (q (w 0x179c06a46158576 0x158406ac6f50dd6 0x18c63358afc8c43 0x10644d685cd06a1) (w 0x21741d081ae86a3 0x7ec41745cd953a 0xdcc1a84633948e 0x29443c943518052)) (q (w 0x17e43c8879d0136 0xdce21f84311636 0xbdc131855716c5 0xed405781090202) (w 0x2243258119023e 0x11641c9803d01d6 0xb0c307410988ee 0x91c24981d30562)))) (q (q (q (w 0x115c0ad83d30aa2 0x42426e811f8cf6 0x1d5c3cc829908e6 0xa9421f84311636) (w 0x26c3c984410f3e 0x1e742ae86eb10fe 0x16b2084c5f90f22 0x164c3d085750a46)) (q (w 0x1d5c158840b13ae 0xbde0ab81228587 0x2bc26e803d0c95 0xed62fc87910f32) (w 0x2074313850b16a9 0xf74073841288ef 0xf4645864a81cf 0x2e2423b80e70cf6))) (q (q (w 0x56c17b87a10aee 0x1e6408482c30926 0x1e4c22c878d0eae 0xed442a8a650136) (w 0x1e5c2ae86eb10fe 0xe4c152879d06e6 0x1e7c21f84311636 0x11e42fc87910882)) (q (w 0x56c239867a8213 0x4241a582c30926 0x26c3c9845908f2 0x1bac43f83b510aa) (w 0xe4c152879d0aba 0x1e7c21f84311636 0x1ce42fc87910882 0x15d42918c048213))))) (q (q (q (w 0xb1c4eb85930f42 0x56c24982b10816 0xa943ab8bfb0cf6 0x56e3ce85f90f22) (w 0x56c14c8473023d 0x17e43c882a50eae 0xed40848b990f3a 0x1574375887f10aa)) (q (w 0x1e7404d879308b2 0x10fc2188b1b0726 0x1ce4220879f054a 0x2e62084c5f90f22) (w 0xdd208fc4590832 0xc5c1828579162e 0x1b4c43f885507ca 0x2d6c0598c8b0d3a))) (q (q (w 0x56e19e83cb152a 0xa3c26284e111c1 0x47c3c9815b0f16 0x1e343ab8799007a) (w 0x10c458d83930912 0x11043cf82a5087e 0xa43cb85f90f22 0xa3c2738240807b)) (q (w 0x11043cf82a5048a 0x17e43c8803d0052 0x1e2c48a815a807b 0x1e343cc8793007a) (w 0x10c458d83930912 0x4240148797087e 0x1e4439c84410f3e 0xf608488730bf2))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,963825851366547497),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,85771705958532),(14,1333091880732368901),(16,102770058244427991660699653),(17,841887481988622120654861598757),(20,2040039),(21,7674638260566299361414),(25,125355601207437),(26,9298113844447115911209),(27,846777896961876020),(28,8560320698774942154901),(29,309073252423276170384538224800821650056762813061644332),(30,15369306152),(31,1044962121573064870),(35,138554371768461),(39,8486398587000874836113),(40,127008962355252),(43,56494238554698649290322470890641629188),(44,136901614182452),(45,7305658333200229924999),(47,103374078441400680801665031),(49,1333122117772058631),(50,1261054627659563013),(56,37783396452460090964328489),(59,117108525670452),(64,62871669594184056575164548),(69,113812205592726),(70,981900731069595794),(71,9445881521099062771887),(76,421967749342159459622661963987299036487684),(77,8120885333),(78,155037179535383),(79,8377397775155182643885397886017577),(80,127008962437172),(81,15975159623998408925225),(82,139102583947420),(83,262463237633895815541051154436),(84,120407060562062),(85,101717040758837),(86,8486529149602854527017),(95,86321663205428),(96,117110270566547),(97,117107988783156),(98,86321663090740),(99,1153061706769203362),(100,117107988668468),(101,702643465285042229),(102,16979255381),(103,113260234973237),(106,13909889992593022558261),(110,102770058316503180099354629),(111,954845043612090420),(114,122060287959187),(115,999917328065290387),(119,7181353014),(126,208915598368821),(131,138552828133500),(134,314473343895703583032531656745),(135,1052357243690982082456530075695),(137,5792975780109901430917),(138,421967749342159459622661977496996930535428),(139,4686036005152478371862),(141,918843738142515350),(144,2150183033198864486649485104529412),(145,9445881501854052221090),(146,140751985631377),(147,139103724937428),(148,16913473660),(150,16913178748),(151,114856402206330995014672405),(152,17114095737),(155,13540410107939457957927),(156,4464494902046164852741),(159,1387164214124494893),(160,13134568224772871004165),(161,13135468944695324999685),(162,15385156547615750807578),(163,10773348923201055662084),(164,63140865363457474773759198135855726636),(165,95119098552372),(167,92919806599220),(168,125905424130100),(170,95118829854772),(171,125905692565556),(174,774711505958502453),(175,1026915284316102788),(179,54500903685646339475868968051882180626),(185,262460819745340580137078677510),(186,1121500773102043188),(187,824248351939559476),(194,16644743288),(195,572025880273846332),(196,8560329705974398378119),(197,819750800968704134),(198,1035923583082487942),(199,1035927981531652230),(201,1842040974185308206),(202,1387176309423513620),(203,1751958533391704108),(207,3800421139084550152214),(208,1711437685778645052),(209,114859316620748507757060116),(210,828762948495523990),(211,8781681617761436278953),(212,124825391345890243123789833),(214,136353267556472),(215,210015244632123),(217,544992185599803414),(220,544982288182992949),(221,1144031967324389497),(222,117661972529273),(223,933484170282471396879815335977),(224,1603338098971279396),(225,69292905609071031525290133619095486530),(226,7821991513133123534903),(229,8043744303019680432249),(231,1319612968828518444),(232,127558852305022),(233,102266259734690),(236,1387137825576951828),(237,14020966716627682312237),(244,1153052362061512877),(245,16980279380),(246,66527634972710),(249,66525151658025),(250,1035945576267456614),(254,13209264929289064030255),(256,1612345296145604655),(257,11363685274753373151252),(259,1387138925356941332),(260,99143871148965503038455812),(261,114859316629765052390809620),(263,139103657705574),(264,14295679030),(265,77078208303232413868924968),(267,9408875406123427233942),(269,66523205255204),(270,3800421139085556785172),(282,139094999343145),(289,631425288912419899384035377314),(290,12282388532),(291,12550823988),(292,4686035992510108131383),(293,1387177408398270484),(294,7674683293264038183045),(295,169330495414325),(296,116556286443604),(297,12544168813478311010341),(298,51513832128340463358948483600830808105),(299,1040449725517127830),(302,8707908163810150654085),(303,1026906482652127273),(304,846777896962129972),(305,846777896961998900),(306,828760198978109492),(307,846774597487591476),(308,846777896022474804),(310,7896161296495799861303),(316,14094753694022032130095),(317,1477227412391043113),(319,2150190459327278751542655389589525),(320,66527702065237),(322,1148557007630123060),(324,71334445664062866655125668),(325,886458768070675109866157563942),(326,101717107875892),(327,136901614297140),(329,77379296208648135249297448),(330,2150158273491421307821162794336277),(331,136351858475061),(333,136351858360373),(334,8276163990502581445083038784962604),(335,126941712344346214680379418),(336,207266465685557),(337,9298185902040080097321),(339,981889732597473426),(340,2072790),(341,114859316620756203868667949),(342,9187505487084369928276),(343,13825712261),(352,842263300809064500),(354,1139514621251829917),(355,103915459944500),(356,940911810518255801553451876477),(357,139100905775156),(358,9371972879434429931561),(359,8191178622027722571918),(360,153935184838661),(361,138551150108828),(362,1720444885033271351),(369,140204444344510),(370,140754602909879),(371,38085074311363111413973031),(373,1148522920622260386),(374,140200551743650),(376,16980295766),(378,1148539962515472529),(380,196819762864198),(385,80273342496835),(386,32039855016569794759639046),(387,8322375764),(388,1022576859608056048777880059908),(390,887298196832829572),(391,896305396087570564),(392,950348591616016516),(393,124804368744580),(396,114861087508186733451255816),(397,3210116313280856645670),(400,13909308940825689251881),(401,1878069768117198884),(402,1261038134985129991),(403,8322211925),(405,2150098843603716459575852614696964),(408,116561924366468),(409,1153061708313092311),(410,125358554259588),(419,12027736550504854511622),(423,17047396478),(424,16711901399),(425,14430150839),(426,180325276221481),(427,572023680042459191),(428,572025880273592390),(435,208915598762037),(436,15053020595190753755202),(438,923326993851793540),(440,932334193106534532),(443,986377388634980484),(444,119860593524899),(448,116561924366471),(449,9445777926760680521892),(451,572025875844210729),(452,1153061707843231934),(453,1720444885033271343),(454,1769950940997263366),(455,954855486757838888),(456,402915093772010781875689143081213387677714),(459,1720444885033164879),(460,927850935518208134),(463,68629144009654251201440942259461283910),(465,314474552821451150514035548201),(466,6288240255593688089911211581579286),(468,55531041890345),(469,519972560624343503778511696795090024939564),(470,110629920931005530200719430),(471,8043730788922128744582),(472,1153061709118554319),(473,71335183677954199131553924),(475,1945623764205535252),(484,544973491284549637),(489,828757449729155124),(491,1135024212407926838),(492,14228758612),(495,7748194943147759566609713067475006),(496,855785096552300596),(502,846763051474583604),(503,1121514519011033236),(505,5963283469650676715366618245554181),(506,999903583431532686),(507,846777897297674292),(509,1134975281590337590),(512,572025878461734967),(513,9408884439714182652111),(514,1121499673590530100),(515,828762946817654836),(516,140203706269883),(517,851275997957562420),(518,1121496923536261172),(519,4686017986907825692713),(527,1153058409375260724),(529,846777894210412596),(531,76169374120717993496444980),(532,102265051635858),(533,17114833103),(545,13209409044479287631951),(547,1139514621251829812),(552,828762948495392820),(554,17114652891),(555,8449437545956878884916),(559,32039670540121858879045636),(562,136353804877980),(564,140754602909886),(565,4095636594410358423596),(568,1022420481855488052),(569,118208037281844),(571,1000293939749591038858117988396),(573,138552760975484),(575,126037453499314668732710964),(577,140204712501300),(579,11363649245956354228265),(581,1819512527668027438),(582,1134975281522974741),(584,2576175536713622981926657091674158),(586,2072660),(593,16980230228),(599,77380661294716891050516532),(600,828762948695810071),(601,17046683732),(602,64382089098034530724585524),(609,117107988676660),(611,1148536114828992564),(613,1121514516997267508),(618,14362312790),(619,10810269442293295915054),(624,8449437548707335872564),(625,12214829110),(626,1842020080779714564),(630,9408636703796895031348),(632,1639370194458083372),(633,6788964835605768478772),(638,113811265822860),(640,2072663),(642,936843840786145422),(646,1648378493358686254),(647,1648386740299874350),(650,4612235513112969232461),(653,626468995061985794956127911988),(654,846777346602336308),(655,1878056575655247892),(656,102762605759835960655773702),(658,1144045712428351662),(660,85767611654165),(661,9408623198495906701364),(663,57732997090154069860974644),(664,846777895552704564),(677,117110337724468),(679,564565947767651412423493058613),(691,1135024216367661142),(692,1044961022799355956),(693,140754200338645),(695,828762947891413044),(696,1121522215793655977),(705,14094789722819252576264),(708,1697903792789823493),(709,1144052860663316671),(714,544996034964398118),(715,129757876101284),(716,74960337571093828068220980),(720,127008962633926),(725,2150190453584401461496005454520324),(727,963870935705747542),(731,140204712575030),(733,1387137825644027909),(735,572025880273862750),(737,101167352012950),(738,15385147566804842225684),(741,1751936540138848260),(742,519972560360672178024530102026839299309612),(743,1769950938648330244),(744,1787965337157812228),(745,127558718431395),(746,792725903125889158),(747,1823994134176776196),(748,3318039),(749,1842008532686258180),(750,118211795779732),(751,1878069768117198868),(752,67102135280663800927461526),(753,8389304373),(754,1769972931565568044),(755,3547445),(756,10920963413135516311560),(757,21104030033899525782759295535204892694),(758,14646976032994075500562),(759,4686022494356817502249),(760,262470492037476332793191841836),(761,1044961020786090036),(763,126039077015507370509312060),(764,14295564328),(765,3547417),(766,3186971),(767,3219739),(768,17114456254),(769,3350811),(771,3252517),(773,3350821),(774,970653193461077826065112825862),(776,8449455560357066211380),(777,3350823),(778,563016479579496501),(780,3481897),(781,15237402456538739040278),(782,3547433),(783,126035017979635242799349786),(784,8560320643243497398325),(785,1783483730447679532),(786,14499618272979467206722),(787,1819512527466643500),(788,544968543817842708),(789,14942340130748496445506),(792,118486831845760458948198468),(793,115465624213971494951591983),(794,1878068121400131634),(797,12544812890898798395412),(800,421967749342159458715783104809592705564676),(801,3383607),(805,12544263398417475207174),(806,3547447),(807,3318085),(808,3318097),(813,66524614721584),(816,3547457),(817,3318111),(819,1044962114592628775),(820,1463717712080592900),(824,3449161),(826,3514697),(828,80273342496875),(830,14610298737421724516418),(831,1026900988382969956),(832,954843394345042004),(833,1134987379439861884),(836,13909417045359224873001),(837,1143994578694602878),(841,792729751416569992),(843,1017933926738911410),(845,3800484190580992409622),(847,3449175),(849,1715930838569099349),(851,15238487854838012633143),(853,963850593599782998),(854,819735405523927094),(856,1035908187637710950),(858,80274013601924),(859,3210012724991399206932),(860,1878060425020088388),(861,1040432681274671254),(868,3481959),(877,113812205387921),(879,229254953082916),(880,9445881510652762488994),(881,1697925784700223548),(882,51177427936563469212387987540404125700),(883,51177427936563469212387987541813526534),(887,1711498159052529724),(891,1117012568181407864),(894,1333121018595975206),(895,9445881505702342918306),(908,1531279404348096532),(912,1491011),(913,1153052362061684941),(918,421967749342159459622661977500297076244501),(928,544968543952085012),(934,38387896273771052065546287),(938,1148556459015700687),(942,4464566959640202780692),(946,140754603163879),(947,4464494909193460293652),(954,1153061704621719714),(955,1540300897656692758),(956,1071978770998018190),(957,881501563282706316697627066372),(960,262463237855265752722788368388),(967,1144039658134085701),(979,463926292795531305),(985,14647106646730057334788),(989,208915598770229),(996,1878056575655444533),(1001,522466313918402277334697787524),(1005,1116993323036344440),(1007,262474118076930293647676858374),(1011,1116972980930379896),(1013,2150190453584585897409895756611588),(1020,208915598630972),(1027,69827377963061),(1033,125358957011044),(1043,15385147574503235821645),(1045,124830151204862004552196151),(1051,1540287703718486098),(1054,779215654804922503),(1055,1720444885033271358),(1057,14021056788619290386500),(1058,11275493513),(1059,3416421),(1061,1387155418501275701),(1062,140204712845519),(1063,3383639),(1065,3800452665382459850760),(1066,3416445),(1068,1153061708313116883),(1070,32947139744644019507281964),(1073,1396149973036736534),(1074,391859900516737044),(1075,3383679),(1079,1612349146651205702),(1081,16711983319),(1082,1715904446934171668),(1084,16711868585),(1086,1148519072331612310),(1087,3416405),(1088,3449173),(1089,544994935452770372),(1092,1153061709319610556),(1093,6896281737245057883437319374520340),(1095,2875675),(1096,1720444885033148487),(1098,136351858475049),(1100,544965795038658580),(1101,1387141674538803220),(1102,105015844151461),(1103,3416373),(1112,136354408792184),(1114,762659319474357768217977749508),(1115,10469998676),(1116,3383655),(1118,162730942472228),(1121,140752388292813),(1122,968375087236669494),(1123,207266331443260),(1124,1396185707164614694),(1125,972895731307806868),(1127,274854729019115366590001463342),(1129,1724930340168548422),(1130,67102135271651103778979985),(1131,38387896201690914952200230),(1133,487338849928801524487330248098301910466564),(1136,105015642783906),(1138,108210298332287599078989862),(1139,1396149973036736550),(1140,9371945888628964769934),(1141,105016045478050),(1143,3121495),(1144,3514711),(1146,10920927384338698674214),(1147,13208364209366676987945),(1149,208915733127276),(1150,1396185707164639270),(1151,1387177410411552821),(1153,1139490979067232343),(1154,77380034150470326601253037),(1159,846779544820154508),(1161,1148555905367113890),(1164,180325276237865),(1165,186923755413524),(1166,186923755413586),(1167,14905203422929881440260),(1168,60150848751903525773131908),(1173,1026920776303419446),(1174,1711436586065436741),(1176,186926976639044),(1179,15237573608719084118071),(1181,208923115102330),(1186,16913113212),(1189,1878069769795043388),(1193,66525822763076),(1194,188022327394323),(1195,1603340847884836949),(1198,188023401275411),(1199,1697904892972613687),(1205,1720444882952634419),(1206,762659319474213650280250245124),(1208,186923755462741),(1209,3210116313280722427957),(1210,1265559329550417942),(1213,162730942472230),(1215,1396146124611698710),(1217,1711436586065690677),(1218,13208332683068834242601),(1219,7674638263315883761806),(1222,1071983720074371111),(1223,186926976639058),(1224,122060220833942),(1226,15237506057473788264470),(1227,140754200207544),(1228,16711868600),(1229,1135026966690889852),(1230,114360954527880),(1231,1135007721545826428),(1235,9445795929614452318384),(1236,4612235513111828078633),(1237,1040450275608510671),(1240,2810153),(1241,188571949088836),(1243,1333121018059104264),(1245,314470321470415540720478142508),(1247,180326282944580),(1252,463918596079403028),(1254,140752388292815),(1255,140751985631440),(1256,140751985631439),(1257,9335034403677772824780),(1258,68727665008700),(1259,69827377963068),(1260,66526292500502),(1261,544992186069606422),(1262,1612398074918617126),(1264,572025880273731646),(1266,140204712960188),(1267,1035945576267300947),(1269,127008962560166),(1270,6789226075723526119559),(1272,1153061706232332450),(1277,262473513724754995070386872324),(1278,1148536666665402518),(1279,56630687752233),(1281,96766755176584),(1282,1612345298226036774),(1283,13825761437),(1284,208915733127228),(1285,8781650092566125265041),(1287,1540300898462031959),(1289,140754199961769),(1290,1720444885033402430),(1291,9445881505702812680354),(1292,5192928279894140721763544531779686),(1293,1130533264211607716),(1294,9445881505701738938530),(1295,1135032458745126981),(1296,139104932765880),(1297,170428463505427),(1298,140754603163831),(1301,1026918033095172228),(1305,1477236208819634217),(1308,136903694680233),(1309,208924121587772),(1310,89467521238487166968266793),(1312,16711606441),(1314,1117010915222388856),(1316,3726634162789846163476),(1319,3911115112128344326210),(1320,127008962699471),(1321,17114833079),(1322,1819512527802261548),(1323,140204712902846),(1324,49183504813245866964854251157456994308),(1325,140754603065407),(1326,9298127387684947132540),(1327,1396146124343336982),(1329,1878069770868924493),(1330,25502392379),(1332,1612345298024325127),(1333,140204712845502),(1334,1612345298024915023),(1335,70126220757663846895992982),(1337,1148545463832150192),(1338,1603340847884836932),(1340,210015244501051),(1341,1612345298225651719),(1342,108312969494662),(1343,1333088032240345093),(1348,968378385771675814),(1349,1878056575655616589),(1350,11437553313092724973609),(1351,195720251220053),(1352,1612345298024472583),(1353,1387141674136125463),(1355,119860593524892),(1356,127008023109777),(1358,269902968788186869195566759980),(1360,1711436586065633325),(1366,186923084324932),(1367,841831266384589701591029284930),(1368,180326685523973),(1371,1333122118241820708),(1374,186931137388612),(1375,1612349146651181143),(1376,15302434948),(1378,936828446482432135),(1379,68916815471344631917691028),(1380,77380661366798129219485894),(1381,4464535452035601326102),(1384,1153060608197550268),(1387,7674705805214861066376),(1388,3800484181234002763814),(1391,70126220933327874010955926),(1396,4685743240939995267094),(1401,114360954527884),(1404,1603350193599430733),(1408,1396172513025081391),(1409,421967749342159459622661963987299036446724),(1410,13209345994085242626116),(1411,7261414630130764430353781572075586),(1412,732948758531360015135107252228),(1413,228703116754952),(1415,186922681139205),(1417,186923755413509),(1420,1540287703248683030),(1423,1477236208819552264),(1424,7674638263315883761800),(1426,999919528229519510),(1427,1477237308465381417),(1428,314468809833471633322033012780),(1429,140754200338616),(1430,140204444524728),(1436,999912929481670801),(1438,69520245219352135872135336),(1440,37480722203628425615786021),(1441,14647097636781151133702),(1444,3800484189481279455252),(1446,139103724937380),(1447,15385147574503101579341),(1449,572024231006421054),(1450,572025880273862718),(1451,1531276106215890964),(1452,63478284034711521827191134588122882070),(1453,1540278906820018231),(1455,66526292500535),(1456,14315123789751604518916),(1457,1148536116573946006),(1458,1044961022799544357),(1460,1387141674270367764),(1461,3911115112128344268866),(1462,8120721449),(1463,140754602934447),(1464,1153061709118496990),(1465,140754603065534),(1466,923334691171475592),(1467,1071984270166999175),(1473,140203236565127),(1476,208915598884909),(1480,1139528367697477686),(1481,1720444884832075831),(1485,186922681524277),(1486,1121518367436087431),(1487,1040453574143393927),(1489,1139538264443338916),(1492,3210102802482377187336),(1493,1396185707164614678),(1494,1396185707164639254),(1498,1117020816129425449),(1499,9445881511201579065520),(1500,1396185709312139317),(1501,140754602885328),(1502,1261055727171174407),(1503,140204511797431),(1504,1531279404348096589),(1505,140204713033943),(1508,140204444549304),(1510,14905446623357811671084),(1515,14093884495994609393686),(1517,140754200363221),(1519,1477227411719389189),(1520,129757943210147),(1522,1878069767647412269),(1523,1603336999258464292),(1524,115457101791187840623108118),(1525,2576128491667288936085707345477676),(1526,1612349146650828807),(1528,186922681139219),(1529,1012738319093439253098075930628),(1534,11363649242107862130708),(1540,66526292500501),(1541,1396163717401862197),(1542,15436054630),(1544,1531279404482338836),(1545,140203236565158),(1546,10920927384338698674184),(1548,17114652855),(1549,208915598770235),(1550,11437445230550093045801),(1551,1261054628465025046),(1552,188567720722440),(1553,10920936392637465042952),(1554,1842018981268070406),(1555,118208439771199),(1556,24483625881581596249735172),(1557,116561924366485),(1558,117108928127037),(1559,824244503850303620),(1563,117107787350148),(1566,17047724158),(1568,16980033590),(1569,812120705626194503831615193096),(1573,140203236565190),(1574,16980410468),(1575,1333122118241878057),(1576,104465954168995),(1579,129757876101316),(1584,855785096552431751),(1585,139098019905668),(1586,1335420),(1587,122060220833863),(1588,186923755413557),(1589,1035947774888738918),(1590,1117012568382251128),(1591,463926292795531286),(1594,67103315912816914985099409),(1595,1044961020786090148),(1597,118211594469559),(1598,16980230300),(1599,886453927976544622506294968343),(1600,162738928484393),(1601,7748194942240954539450896461873196),(1602,21103644603738430964414112925221240876),(1603,64987511328590275713990710),(1604,1044962122311000230),(1605,1824004582758588422),(1606,68727597400115),(1607,563016477901758484),(1608,9445795929614452129967),(1609,16980574328),(1610,16644014200),(1611,1697926335664152631),(1614,8322187331),(1619,16980426854),(1620,463926292795531319),(1621,9371981886633818906665),(1623,1121522216464916676),(1626,139652271947900),(1627,162730741145636),(1628,14021164875011286925388),(1633,76775608125120868756103308),(1639,8523427206229543993549),(1640,999917328870719671),(1641,218257487446025),(1642,1148544913942167758),(1644,968375087236694163)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2753263 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x426473804510c5 0x18c208fc93104cd 0x2f406e415b8c4a 0x906220879e81bb) (w 0x94e43f82530dbd 0x15943758a630481 0x17e43c880290f3a 0x90214cc03d0f2a)) (q (w 0x17e41c7888309d6 0xa4a152c03d0f2a 0x1e742e483510832 0xdec14c8797054a) (w 0x172421f82928533 0x247a149c41906a2 0x310a152c0b91916 0xa941f480f5079a))) (q (q (w 0x120458281c114f6 0x3e400f88da854b 0x236c1f242c387d2 0x1e6415282c30172) (w 0x1bd42fd82990f1a 0x120437488b910fe 0x7040ef86f30cea 0x1e442b286eb108e)) (q (w 0x1e742fc838f1106 0xa9601e87950526 0x2ec06e88db07d1 0x1e443c68799054a) (w 0x120414c85f9071e 0x1bd42f3803d0f2a 0x1ba445c86eb10fe 0x1e742b286f30cea)))) (q (q (q (w 0xd1c58f40dd8526 0x19ac3bd8001003e 0xf341b486250c16 0x2c7a149c54517ce) (w 0x15a152c361072a 0x77c14982a5003e 0x1e642a28be7091e 0xe3c1f887910f1a)) (q (w 0xa6401e87950bf2 0x19d4375884710fe 0xa43ce85650de6 0x1e441f280dd0f2e) (w 0xf43ca85f9071e 0x1e742b286eb10fe 0xa4e06e87970052 0xe3c3c882bb1295))) (q (q (w 0x1bac01e87950bf2 0x1e5c014879d0aca 0x376120829301ba 0x2fca120c3cb1365) (w 0x14541b4861307e6 0x1e842bb844b089a 0x2c644aa878b0426 0xcf41208b5b07f2)) (q (w 0xc9c3c68799071e 0xa43cb84810796 0x17e43c8809b0f3a 0xf43ca80dd0f26) (w 0xc74129403d8e72 0xa463540dd8dd6 0x2a3c40842138dee 0x12c08281188483))))) (q (q (q (q (w 0xae04a802b108a 0x1f22025c4390149 0x1fc206ec6eb01ba 0x12458f42538872) (w 0x11341cf40418082 0x219c42783970a12 0x34c06b85ca8527 0x21fc42a88428533)) (q (w 0x1efc04d87c08587 0xd1e371856085ef 0xdce29c850716a5 0x5221bac5490e31) (w 0x54401e4149969e 0x13b4590852a82a3 0x15c401e438f933a 0xed627c8538873f))) (q (q (w 0x11aa1eec14b0a39 0x25ac5c983e98742 0xa440143f38a86 0xa0c0bc840a87f3) (w 0x11e6146824518a2 0x91401b82d31679 0x85e1228216891f 0x91410b828d10f9)) (q (w 0x5e41ee852a842f 0xa3423c8c510506 0xe3a1eec2f3048a 0x18041e38a0700de) (w 0xe3e1ee82f30d6a 0x180421f8469001d 0x26c39243dd8b82 0xe3a249c7270e5e)))) (q (q (q (w 0x85c07480e307ba 0x170450e438f85e6 0x2ce21eec4630e6e 0x10dc2168a97020a) (w 0x7240aa840d08ca 0x73421482f4820b 0x130c4e480de82ab 0x5541ee8105015e)) (q (w 0x1d1417984630e92 0x3b407480e30036 0x85c068838f0e2a 0x556102897a820b) (w 0x1aaa0e6cc190209 0x1c40042178136 0x3a44f68ac485eb 0xb1c03c83ed0d02))) (q (q (w 0x4421c7c24507a6 0x44603984230226 0x44e0888af30815 0x38c06f868100e6) (w 0xe3c47083e101d2 0x44c1f0438f8ed2 0x3141e9807311c2 0x13456241138eda)) (q (w 0x1e429886ab009b 0xa1c22888e10816 0x1db408985af07c2 0xf1c122838f0136) (w 0x86a089c55b0926 0x11e4141803d02c2 0x99413182ef0266 0x44c03b854b096a)))))) (q (q (q (q (q (w 0x4cc10d4113848a 0x33443e983f7007a 0x238420583d31242 0x15bc1f0845102c2) (w 0x3b422e84730b86 0x1752089c2450226 0x2140748179041a 0x21612282ef0506)) (q (w 0x2cf2088c0c50221 0x29042ac89d30b16 0xdb41b883130052 0x4443ed83770622) (w 0x3b412284b50816 0x2b5a088c0e301d2 0x42c5098b3d00de 0xf1c2e48029080a))) (q (q (w 0x34095877f02ee 0x91407480850222 0xab2042c113039a 0x4cc2e489970d36) (w 0x31422b840d0e52 0xa439386b50e56 0x1cbc07680e901c6 0x44c12280d1010a)) (q (w 0x1c9c1e58b48810b 0x101439481330996 0x102c27087250d6a 0x2bc0628077017e) (w 0x1cac2e1845111c2 0x1cbc0148175080e 0x132085c0850226 0x2904595818d0066)))) (q (q (q (w 0x102c20283c70b92 0xa42e1828708a2 0xce0858085048a 0x102c1e985310fcd) (w 0xf843bf82ef11c2 0x261c5158260809b 0x238420584e1107a 0x2a463683e105de)) (q (w 0x1dfc02680090106 0x44c042810b0066 0x22741fb4033848a 0x118454b807d0126) (w 0x3a400882a70232 0x20c174801311c2 0xdbc4f680808023 0x3a400482450022))) (q (q (w 0x7c404940098106 0x20c1e3800903ca 0xcc00988e10e2a 0x462e489968013) (w 0x26074800907c1 0x6c01b82b113ad 0x2412283e101c6 0x1360e680330ea6)) (q (w 0x1d4402580ed07c1 0x1d1a026c033009a 0x2bc09981570a3e 0x914223852f07ee) (w 0x1c43a3407d8e6e 0xf40c680718142 0x1d1a040c74b0e7e 0x8b41e381a70386))))) (q (q (q (q (w 0x20fc28383a10102 0x219c03e875116aa 0x158437586e910fe 0xfc41a9856f0e86) (w 0xbbc16b874b0e7e 0x109a03ec73711c2 0x2060de804b0986 0x13404080ed00f9)) (q (w 0x73412287150ea6 0x280a026c0090066 0x14bc4758075005a 0xdc24782d311c2) (w 0x632016c737048a 0x1d6122828708a2 0x292016c0290059 0xb4617407d9442))) (q (q (w 0x1f4520802900ea 0x106451c8074805b 0xa438a802d01da 0xcc004804d0e9e) (w 0xb61b1844e8013 0x142c284858f10ba 0x11dc2d289e10cc6 0x275c15a82bd05f6)) (q (w 0x21541f885770e96 0x158437488670dd6 0x18d405985ec8067 0x142c1e68b570c46) (w 0xbec2d289e107be 0x13643f8577056a 0x1fe46418a6d0755 0x12045318aa1009a)))) (q (q (q (w 0x15dc3a5873f0066 0x22e4375885507e2 0xce2b086e910ce 0x1d0c01980710e91) (w 0xa3401e826b06a6 0x1d2c0e687530e7e 0xce004828f0e9e 0x29e401d82fb030d)) (q (w 0x1ba443389e10716 0xee2b086f30cea 0xbfc24881550b49 0xc6401d89d705f6) (w 0x18743a5873f00d2 0x1ba443388470dea 0x1d1c550828d007a 0x1bac42a87490142))) (q (q (w 0x1d3c01987450ac2 0x1d4c2bb8009051e 0x12444eb403b839a 0x15dc2d289e10a16) (w 0x1362b086e910ce 0xd6402682fb13ad 0xcc3a2803b067a 0x7343a9874b0e7e)) (q (w 0xce004828f0e9e 0x79c15388450121 0x1174043802b0232 0x10f42178a97077a) (w 0x3b439b88e105d2 0x1b6c63e402b8096 0x1d4402580ed0056 0x2414687150066))))))) (q (q (q (q (q (q (w 0x9ea019c4410057 0x4bc3b8403b86fe 0xf7c5ab8aad12e2 0x169c3b188fb0076) (w 0x21fc42a88670cea 0x158437586e90de6 0x1e0c61387690aee 0xee1f887870efe)) (q (w 0xebc007830f19a1 0x102c470808a8097 0x22c2f0404d858e 0x314026859911c2) (w 0x10fc218804b06e2 0x12e076847308ba 0x1174044834b0ef1 0xf6c21f808c809b))) (q (q (w 0x52038c45d19a2 0x14c08c8103087e 0x141c025804d00e2 0x117423980ed16aa) (w 0x20c157806e8097 0x8c4282809709fa 0x117463a8079078e 0xbf46408a88809b)) (q (w 0x1bd430e804b05ae 0x13439882450ac2 0x9ac1f880ef0076 0x73414780330876) (w 0x24146803d0056 0xec02687330e5e 0x9ac1f8843b01de 0xa3401e828f039a)))) (q (q (q (w 0xee019802b0012 0x1e411884fd0359 0xfd4126404b91c2 0x22c436d80870fb6) (w 0x12c1e3843f035a 0x1b6c00a404b8e5e 0x9f408c404d81d2 0x9341874053823a)) (q (w 0x238407f8101009a 0x21c3bc850500a6 0x20fc28384490396 0x1ba417d886716aa) (w 0x6ec2bb856113aa 0x10c421f843b020e 0xac0258033078e 0x73401d8009051e))) (q (q (w 0x12c21d84928097 0xec0158009051e 0x1da461689d48057 0x1e0c3b685770136) (w 0xec01587870efe 0xcc004828f039a 0xae21c8b908013 0xce229845906f1)) (q (w 0x2f842748c2d0341 0x1a2c2e9830d0662 0xc342b186eb10aa 0xc3201dc8730fce) (w 0x12e43987e70262 0xc4c5d1803b0d05 0x7ca01dc04b14fa 0xc54194803318ce))))) (q (q (q (q (w 0xc3401d84cf007a 0x1482019c8730fce 0xd741ca804b8682 0x1bcc43f867506aa) (w 0xcc42b1837b0dd6 0x1ac403480330d02 0xec26784c1007a 0xc5433c88730fce)) (q (w 0xcc61b83348067 0xee3378b268067 0xf4358833d03e5 0x133426784c10fce) (w 0x17242b5404d862a 0x1bba038cac100a7 0x1343758be110aa 0x240c3418561185a))) (q (q (w 0x1c43bf404d861a 0xc3401986ab009a 0x17042b5404d9582 0x1c409887e680e3) (w 0xc34560804d0f0e 0x13342e98330809b 0x134340809b0efe 0xcd418680330d56)) (q (w 0x318c3414033809a 0x1c643c803c809b 0xc1a03ac3271939 0x130c06f407d864e) (w 0x21619388b68103 0xe62044c36b199d 0x209c193408b940e 0x2462e08122811b)))) (q (q (q (w 0x1d32050c4d910b9 0x136c46740a58a16 0x37e26c8a9c8153 0x18ca071c249064d) (w 0xaec2e240e983fe 0x4062bb827881ff 0xa4a085c59b0a35 0x2e401041118686)) (q (w 0x44e269803c8043 0xf208ec22d0079 0x52c01e4123845e 0x4c6268803c825f) (w 0xf20a5c4cf0079 0xa4401e41558992 0x5de119803c82eb 0xf20c6c2290079))) (q (q (w 0x1b401e41a1844e 0x1ae035803c80db 0xf20a7c14f0079 0x5e401e41a7851a) (w 0x5ee0bd803c82f3 0xf20bec17d0079 0x60401e41838306 0x5360a6803c8303)) (q (w 0xf20a9c1530079 0x6c401e41ab8356 0x5fe0bf803c8363 0xf202cc0590079) (w 0x6dc01e41b5836a 0x62e0c8818a807b 0x5720afc19102bd 0x644037415d8322)))))) (q (q (q (q (q (w 0x6de0c8829a80df 0x59a055c1910155 0x23ec345416789b6 0x13a429684f9018e) (w 0xc4c55b8133093a 0x215437a861d0066 0x1f9c02685630dd6 0x52c26086b1099a)) (q (w 0xc441878c7b0d5a 0x177406780ca8323 0xc4c5b28ab6819f 0x158c37a861d0066) (w 0x644188830f190e 0x334422485be8387 0x1a2c28382190316 0xc4c62584bb096e))) (q (q (w 0x644188830f009a 0x7340e186b0839b 0x7360a8849a8387 0x33c35686150d01) (w 0x70c0e6845d19a2 0xc3c02680330626 0x33e0c883710622 0x33e06788730fcd)) (q (w 0x125c24d81ef02b9 0x64615d804c82bb 0x4cc24e84e90f75 0x62a0e1c8550646) (w 0x52c0e641e7842a 0x576266815c83e3 0x8e435681b71189 0x5743f381910c52)))) (q (q (q (w 0xcc1d4867f019e 0x126a0c8c0bb0626 0xcc0a580cf0256 0x12da067c1910626) (w 0xc4c28881d1061e 0x21fc634412b8d16 0x83606e856283a3 0x1c2067c0cf0cfe)) (q (w 0x33e06787e70322 0xcc1f7843b0195 0x4aa065c0cf0d02 0x10ec2a7412b82aa) (w 0x64620a83d513fa 0x70c0c889d70d15 0xc4c019855d0dd6 0x32c3f380cf0d02))) (q (q (w 0x323a065c04d0576 0xcf44b940cf8576 0x32c35580290d62 0x13461b86810576) (w 0x1a3c0d48b0a8323 0x120418e81d1067a 0x5d4595867f1822 0x1ac42e481910d5a)) (q (w 0x1a0405d83030052 0x64606586ab186e 0x30dc34080cb042d 0x5741d4867e8197) (w 0x1a0406587e70322 0x32e1898033186e 0xc7463784b115b1 0x9141478b2b0cfe))))) (q (q (q (q (w 0x172406589ff0d5a 0x57601486b1067a 0x107c33f8ca90d59 0x17240ae811303e2) (w 0x1ac406583130066 0x1642b9415d8052 0x106c2e489ff0226 0x1a0401486b10196)) (q (w 0xa3c008419182ba 0x644356815d0d02 0x1ad20aec7e70196 0x1aac20c85c9024a) (w 0x192a0aec7e702ba 0x70e06b819181e2 0x9dc11f820507e5 0x70c2f581d184e6))) (q (q (w 0xb545aa81db0742 0x1934330857705be 0x1bac42a887f0dea 0x70e2b086e910ce) (w 0x2a640c5808b1431 0x1ad435885110256 0x1a2c2e0843f16de 0x32c00486ad0386)) (q (w 0xc0c33c804d02ba 0x73a00dc45d0036 0xa2c0eb802303fa 0x5a455b8c2309e6) (w 0x19342ad8069112a 0x1bac43f86f50c3a 0x8e2b086e91172 0x141c5828bed08bd)))) (q (q (q (w 0x298c240891d1626 0x5dc33f82c9063a 0x299400d802303e2 0x19d40e1868b0b82) (w 0x1bcc43f88551172 0xf1c22e86eb0dd2 0x2435686b50ac2 0xc4c01986790606)) (q (w 0x6e026815d0196 0x6c011cc370d01 0x1aac04d815c8037 0x2fcc36e40338036) (w 0x22e458383ad07a2 0x136427895d067a 0x8a095ca0f149d 0x2a840e840238066))) (q (q (w 0x70e2bb82df1726 0x1c942e083c71775 0x280a0e8c41d0ffe 0x85e03981d782ee) (w 0xf210cc595102d 0x6a10dc123029a 0xbe01781b119b2 0x1b4341845d01cd)) (q (w 0x2c944cd40e780d6 0x25c1e183bd08ea 0x1e4027841101ce 0x3b422e8c75023a) (w 0x41c3c187cd0ea2 0x39e39884a107c6 0x1bd42f3802117bd 0x1bcc33a86eb10fe)))))))) (q (q (q (q (q (q (q (w 0x2c040e7896c8043 0x212c11c80dd0572 0x1234414824f01ce 0x8437a85e70c9a) (w 0x6dc00440218ac6 0x17c52c40e78f9a 0x24c043847a80bf 0x62c0aa4093820e)) (q (w 0x14442a684b7097e 0xa440d41b196e2 0x6340e941cf904a 0x3c0ae42278246) (w 0x27441a88019002a 0x10642e4855b1186 0x2d6c252897e82bb 0x2962114c54501b6))) (q (q (w 0x3e411e85ab008a 0x17ec09d8bfd0286 0x1a437588470bce 0x50e37a861d0dfa) (w 0x8b6058823d04b1 0x1f7a117c32f1195 0x219c0e14233840a 0x1bac374864d10aa)) (q (w 0x44c5e441c38dea 0x9c01282068493 0x93615b889a804b 0x98e15a82bd0655) (w 0x9e6170850b1429 0x3641a289751779 0x9f61d389a684f7 0x22242238385011d)))) (q (q (q (w 0x2d02047c58109f6 0x12044ab81c1160a 0x5540be8c888383 0x19340b488e4851b) (w 0xa3e37488b90dea 0x3c00a80190035 0x29a2148c43d085e 0x2ed411342938a8a)) (q (w 0x2e8a14dc5330a72 0x54408582a795a2 0xade2c68c650296 0x3e41f382930c95) (w 0x1ba42fd887f1172 0x1a42b186f50dd6 0x13e4091853c8527 0xf1c39842d38296))) (q (q (w 0xd5402b836085d3 0x2ab40ef81c11516 0x287c36f86b91626 0x211c43f87e9102e) (w 0x52c0a8849e80af 0xd7c221804c8383 0x6a433a8af91562 0x1bcc423884f1172)) (q (w 0x120419e86eb0dd2 0x21bc09b83ac8353 0x1c8c4cd4137940a 0x90a0efc4c114a2) (w 0x90e2888a7303d2 0x8363fe820d102d 0x286a151c2a30ff9 0x5662818159065a))))) (q (q (q (q (w 0x3c00c80150195 0x116c30085b10b0a 0x14ec1da8bb48197 0x2d8a177c3bb0a2e) (w 0xcdc28380d110b2 0x5a40df828f04ee 0xc0e37a864d08b6 0x6400a800f0045)) (q (w 0x2d8a00ac3bb001f 0x21640d884bf00aa 0x116c5b8854d0a22 0xf0427f85388033) (w 0x641a4800f00ab 0xc1e21b800e8363 0xc3620a89d1085a 0xc3e2168461001d))) (q (q (w 0x131a188c54712d9 0x941f54313834e 0x21fc37a85e7017a 0x16d205ec55f0dd6) (w 0x153406382ed0a4e 0x11bc0e681c10be6 0x294c08341c18296 0x192a176c2f7039b)) (q (w 0x8424683410676 0x26c077887f0882 0x1d42010c5650dd6 0x86271802114a6) (w 0x138c0108a531041 0x6e426b88b48043 0x110441480bd049e 0x159437a85e70912)))) (q (q (q (w 0xc64220820c8633 0x1bd432682391602 0x2f44fd420d8aca 0x22643a0824f01ba) (w 0x2c0410685290e96 0x1bd42f382390c9a 0x860108c0d0aca 0x8205ec2a9020d)) (q (w 0x9fc13b40218bc6 0x7ac3fe40dd81e2 0x93e2158290841b 0x3a13fc2f1020d) (w 0xa143e64319887e 0x11a4007432398ca 0x15a194c5c10c02 0x22e437582e905a6))) (q (q (w 0x159437986750dd2 0x20842e08c65018e 0x15e0108c65050a 0x1414142c087001d) (w 0x10fc38f83c70862 0x1d7c2e0873d018e 0x13fc03f81f685a7 0x16c40978585001e)) (q (w 0x116c2e08601142e 0x3c1dd8bb680ff 0x17040a581510706 0x13e414481c083ef) (w 0x4da144c12f0246 0x298c2408b050096 0x8418982d28097 0x15ec11f861e826f)))))) (q (q (q (q (q (w 0x18b42ff85e501f6 0xdd413842d3844a 0x297c0fd880f01e2 0x288c18082d303fa) (w 0x12bc03f828905ae 0x22e443f864d08b6 0x215451d87f90dd2 0x31c09181d50dd6)) (q (w 0x4dc2b086f50cc2 0x170401080570b1a 0x16c42ba89d480ff 0x7f416941fb8b82) (w 0x7ec16b8a230602 0x31c0ea807f0e92 0x116c2e087f91476 0x1bd432686610b1a))) (q (q (w 0x1ba445c86eb10aa 0x1fe02b81370ac2 0xeec09bc5170591 0x170421f8431001e) (w 0xc7402541fb88b6 0x9040fd87490e8e 0xad406381230512 0x167c03f82b1057a)) (q (w 0x211c43f80210b82 0x1ba445c86eb10aa 0x15c2b086f30cea 0x34009801a8043) (w 0xbda00dc021002e 0xeec0e540218012 0x170421f847d0862 0x6c20e846508c6)))) (q (q (q (w 0x7ec3a1401b8ab6 0x93c3fe80c70246 0x17042b286eb10aa 0x5ca025c01b0ed2) (w 0x12c0e84057840a 0x6e2cf855b0036 0x47a025c4f90765 0x127c24c83150aaa)) (q (w 0xca08fc4e900ff 0xce00b800d0026 0xd1c37583150bed 0xac408f41cb8ac2) (w 0xce0198768823f 0x3a0fec445001d 0x153412184030782 0x11542e0845b16e2))) (q (q (w 0x23c199800e8483 0x25a047c84d0b72 0xb0a04bc079023a 0x16a08ec4e9062a) (w 0xd340c1806b01d6 0x2b2411389048307 0x144423184090dc2 0x90e2e0845502aa)) (q (w 0x2fc200dc0330036 0x23fc6064289816a 0xba65a186e48587 0x1842173c2e712f5) (w 0x313c4104313858e 0x91e1238696865b 0x9dc1ce80f10525 0x25ec17e828f0642))))) (q (q (q (q (w 0x1bd430e864d02d2 0x7458742938abe 0x76511897b04c6 0xa6407986051611) (w 0x2d4195426394fe 0x1c843ae88f5027e 0x1bd42f3861d04d6 0x2d611c81390ac2)) (q (w 0x28f209cc19716c1 0x4fe2a8815914ba 0x8640b080e70505 0x158c37a861d027e) (w 0x141c288800f1042 0x1bfc2d985510b0a 0x29ac22d85b10f9a 0x6c2e080330ab6))) (q (q (w 0x1f02073c2d70c02 0x39e04d80e7039a 0x187446382b505cd 0x6c2cf85650dea) (w 0x15d4073809b01de 0xb5c2e0845b0b62 0x4fe21f874881cf 0xb5c194843f0e89)) (q (w 0xcb2073c0e70136 0x5662af86f50c3a 0xdec0cbc0a10b1d 0x73447b813e839b) (w 0x1ba445c86eb10aa 0x15d42c2800f02b2 0x16cc2d885070a22 0x18042e08a6b08b6)))) (q (q (q (w 0x41a0acc01b0abe 0x190417881390496 0x6640218547003e 0x5a40df84ab11ee) (w 0x141c28881f51846 0x564402846316e6 0x170416b82d905ba 0x1874326826b0e42)) (q (w 0x1ba445c86f50bce 0x26c073801b0abe 0x170422d8a16803f 0x7542e087748087) (w 0x6f2073c033003e 0x5a40cc81350a56 0x118c5b786e103ea 0x1bd430e80e705ee))) (q (q (w 0x7c0ea80430aca 0x6c01982d70b82 0x4cc44a8260803f 0x39e17987cc8087) (w 0x4e66098b8303cd 0x308c0b480f504ed 0x2d615980b481eb 0x6664ea81e10b1d)) (q (w 0x170452b89450195 0x93c07340cb88b6 0x2419140cb8196 0x160451240cb8196) (w 0x1704065810705ee 0x39e15d865a8197 0x18042d88585001d 0x9820e6c45b0b82))))))) (q (q (q (q (q (q (w 0x161c1648895113a 0xeec28b85ad0aa2 0x10fc0e68431001e 0xc0400482b10e7a) (w 0x1bd4375866110aa 0x116c00d85c10ab6 0x7c06580e70aca 0x7c06580e70042)) (q (w 0x2d402188bc8043 0x77c5b888170aa2 0x2084414851108aa 0x116c30e826b0ab6) (w 0xac412785c10606 0x157c37a86610602 0x10e00f801b0042 0x16cc0e68511027d))) (q (q (w 0x7205ac45b0b82 0x7613587211036 0x7bc00c827d001d 0x22740af81c700aa) (w 0x161c44a803704c2 0x115409c8b710aa2 0x7422d85c10a22 0xc0c02180e7016a)) (q (w 0x193413585c10ab6 0xac4375887f0c3a 0x157c37a86610602 0x6600f801b0042) (w 0x141c288828f03e9 0x4e417a401d8036 0x17042d980f503ea 0x1bd430e864d04d6)))) (q (q (q (w 0x157c00c801d0136 0x118c00f80210036 0x7609c87c28033 0x7e375885514c9) (w 0x164c174853f1521 0x88c110801f0c46 0x22e442a86f50bce 0x1bac43f8b9b0dd2)) (q (w 0x111a00fc2bb0b12 0x864f2808f0a32 0xc62021c5b70f99 0x93c02ac7510862) (w 0x170410f855b05de 0xcc04880190036 0x130440b40438086 0x10c28882411786))) (q (q (w 0x23e04d827f0066 0x2f0c3e680350011 0x23c00d80430a22 0xbf4181404385da) (w 0x642e0824f1042 0x23e00d80430abe 0x31c25781ef04c1 0xf1c44a85390ea2)) (q (w 0x15443988817006a 0x9045b88bc30982 0xcc2ad808f0a22 0x10c13585c1043e) (w 0x2f400c801b08b6 0x144422a81b0806b 0x1592021c1c70b82 0x7ec3a4401f803e))))) (q (q (q (q (w 0x6410f801f011f 0x6c2b286eb10aa 0x7e04d80ef006a 0x24621f8137001d) (w 0x1c7c1e3873d0862 0x41405ac45b0b82 0x15943758855003e 0x7e00c821f006a)) (q (w 0x1bac42a8c190169 0x6410f80350aca 0x7b4149401f803e 0xd410f808f02d2) (w 0x7c2af86eb10aa 0x57a047c0190036 0xac444a8261006e 0x14e427489830b22))) (q (q (w 0x12fc1a4800f0782 0x15442ba8913042a 0x10c2d984c10a9a 0x1444120845516e2) (w 0x157c3758855011e 0x170410f80330ab6 0x116c00c801b006a 0x24200fc01f04d6)) (q (w 0xf1c01a85c1043e 0x156c00f84930862 0x21540de84630032 0x6600f855f0dd6) (w 0x179c32682bb04a9 0xca200fc2dd05b2 0x6401ac2f307b2 0x128a01bc0190f7e)))) (q (q (q (w 0x6c60e82d70c02 0x23e37a864d0032 0x23c24189f10945 0x643fe85c10066) (w 0x23c3b287f4811f 0x170400c87fd0b02 0x562047c0370aca 0xb6416e81d505fa)) (q (w 0xcc18180c705ae 0x6c01b85c10aca 0x24419e87f08123 0x170400c8463037e) (w 0x24601b801b0aca 0x98205ac2bb0145 0x10c44a81e503c6 0x17042318b710aa2))) (q (q (w 0x1b8416b80b503a2 0x1fd4288846316e6 0xdc135808f0122 0x167c2ad85650dea) (w 0x170400d80190066 0x5440a5803c8033 0x3400980228037 0x3c4431400d802e)) (q (w 0x5e21d80188027 0xce00c85c10619 0x334200fc01f0169 0xa1404a4037809e) (w 0x2e4c077404396ea 0x3a027c4df09b6 0x5dc5ba8043077e 0x168c0ca85a88087)))))) (q (q (q (q (q (w 0x141423682ce811f 0x3407683bf010e 0x104c1828abc8123 0x1e0204ac3370682) (w 0x2a3416f80a30212 0x5fc02d40a38c9a 0x4c42b6405b80d6 0xf60a9803c816b)) (q (w 0x13dc57985250a65 0x31d205ec3c500f6 0x341ed8467006e 0x32e2e3830c806f) (w 0x8a037c25d00dd 0x68434940e780d6 0x4160bf828681eb 0xb12098c00d03a5))) (q (q (w 0x342054137801a 0x54e00682ea827f 0x12ba0acc00d088d 0x34470415f801a) (w 0x686006852a832b 0x23520d8c00d14dd 0x3463a41bd801a 0x31e00680c6837f)) (q (w 0x89a085c00d0215 0x340e041cd801a 0x746006829a8383 0x820e9c00d0485) (w 0x178c3fd400d801a 0x1d3c64988310876 0x4dc48781308043 0x3a40ce40f581ea)))) (q (q (q (w 0x116418340e982ca 0x5961a9873c826f 0x67640783a90fe9 0x77e3df83a90f85) (w 0x119c01b82310379 0x6f616687fe806f 0xd4c008c0ab0021 0x78601080710042)) (q (w 0x21cc62683a903d5 0x494392407180e2 0x4a420c85c90bc6 0x1c601081e100e2) (w 0x4963e283871041 0xca20f0c5e3064d 0xb4a0f1c2f3087e 0x227c42a80b10556))) (q (q (w 0x45c32286b703fe 0x36c5dc82df15d2 0x45e2bb82bb0472 0x17045dd843b0839) (w 0x6040d841e5878e 0x79e46985a28363 0x127a01ec14b0079 0x53427c818f0702)) (q (w 0x12a0a6c14b0436 0xaa4094404b8706 0x10042258116831f 0x11f421b830e822f) (w 0x172420d8727078e 0x7ae03880210fe2 0x7ac03885e309a9 0x2f605e800e83d7))))) (q (q (q (q (w 0x39a0bac1750ad9 0x1c415440e780da 0x840898bda83df 0x14ec28b800e83f7) (w 0x10fc1e381770862 0x45c3a187ff0e4a 0x7bc09481fb0fee 0x45e0f580210226)) (q (w 0x44c08b8bdb0f7d 0x8408981750042 0x45c0f081ea822f 0x3a08bc0210b92) (w 0x10dc216830f139a 0x329c09241758836 0x4960108029022e 0x17240ba8b2b03bd))) (q (q (w 0x7ac010812513fe 0x672092c1170156 0x208c2de8b2d132e 0x67608b80210052) (w 0x1f3c596801103bd 0x84055819d13fe 0x46092811703d6 0x84055c5c902e9)) (q (w 0x2c9c5b58918824b 0x113450487010ce2 0x2820cec33d0896 0x40441f85e905b6) (w 0x21543888983125a 0x1a7447886610c3a 0xcf442983ff0d4a 0x14d20efc5770576)))) (q (q (q (w 0x8c427c80791986 0x152443a41c7838e 0x7be15d88371412 0x1c442f481010dcd) (w 0x198430e85e701fe 0xaec352869d11e2 0x1a406c80f103de 0x41c15d819d03be)) (q (w 0x1f441568489092a 0xa403887f50fee 0x7ac09280110042 0x7ac0f0811700d2) (w 0x14241a181e681ff 0x78c3a44101889a 0x440148823024b 0x20620cec0ff0042))) (q (q (w 0x5d2029c7ff00a6 0x8407f80530b7a 0x78610284ac83bf 0x4407f803500a5) (w 0xab201ac1df0042 0x4403884890156 0x2f201ac021006a 0x71c21881950db6)) (q (w 0x1d4c26685c90e66 0x440108029037a 0x67c06883e301fe 0x2efa029c11703d6) (w 0xb8c0078caf0a9a 0x1c62de82e505e6 0x8403881e304bd 0x54a008c011022e))))))))) (q (q (q (q (q (q (q (q (w 0x86300851703d2 0x87418a801100a5 0x7ac01a80bb033a 0x83c4104011822e) (w 0x14e21c812c806b 0x136c0778b931059 0x34c051407189be 0x1fc2051c64d175a)) (q (w 0x12541fd40bd8876 0x45e05d820c81ff 0x4b605d84390ffd 0x1d120a9cc3d1069) (w 0x32d40dd419d8876 0x33c008419f87e2 0x19f43d9835c838f 0x302400841218242))) (q (q (w 0x79e403801083bf 0x8220f4c34f0375 0x27a079c0f30cd2 0x215437a85e701fa) (w 0x442b086e90dd6 0x17c41008b54813f 0x283c1ac820b1376 0xcf445c884f0222)) (q (w 0x1fd207ec011049a 0xfc14841118586 0x8e44648161007f 0x159437a864d02aa) (w 0x5dc0da41eb8022 0x7ac464873102c2 0x8e42f382070266 0x159437a864d02aa)))) (q (q (q (w 0x44414b81170022 0x179c2ad84d500a6 0x44600885650dea 0x1efc05d81270c75) (w 0x1f043e687c50196 0x1594375887f0222 0xcc40141118022 0xcc3e741179046)) (q (w 0xcc0a941b58f82 0x7ae008815389aa 0x60401f41118222 0xc5463b403f82aa) (w 0xcdc58f835d102e 0x25c56f805d005e 0x117407681bf0306 0x1cc41e3818102aa))) (q (q (w 0xd4c01f87fd0ea2 0x442b286f30cea 0xbe26a8111181a 0xfe41a80331015) (w 0x1bd43268bb90f99 0x6c204bc0110ac2 0x24c0398079133e 0x1cc40aa83c702ee)) (q (w 0xd428080970ea2 0x20d2076c02f07e2 0x140401a80ed03a6 0x27aa017c02f07e2) (w 0x66c0f98161066e 0x2d3462b8133062a 0x1bd430e806909ea 0x16ec05140ed8ac6))))) (q (q (q (q (w 0x8d462640a38472 0xbc606801101da 0x179c05187cc8223 0x1bc50140a39052) (w 0x1aec11884f900f2 0x3443a881b70e62 0x6242b387fd183e 0x17ec2ad84850982)) (q (w 0x158c37a880b0146 0xa8a037c01116da 0x28c135806f07ae 0x1bd45b681111042) (w 0x1be008802f0ac6 0xcc07684390379 0x45c01f82f10022 0x1be017801100de))) (q (q (w 0x7ca051c2d10611 0x168419b891906fa 0x10cc0908089001e 0x1ddc05180b1089a) (w 0x1a45b682d101f2 0x1ba442786f50bf6 0x442b186f30cea 0x1e404940898912)) (q (w 0x22406886bb0462 0x1d440db8731078e 0x41c03e83270ab6 0xd40178501012e) (w 0x226008806f07e2 0x2dc02fc54900bd 0x26dc17f8143090e 0x205c09d8c15045a)))) (q (q (q (w 0x2db404b826b0112 0x1bd42f3861d00d2 0xbc2b186e9109e 0x1bc008850100fa) (w 0x1f3452d8c0a805f 0x20d460c85c10a22 0xfc42808035005e 0x158c37a864d00de)) (q (w 0x1584150802f8022 0x6e4259406f8022 0x1884008407d8022 0x2243c787668113) (w 0x6d41a987ff0176 0xaec0e9880d00fa 0x1f6008811702aa 0x6f43ff84c101a9))) (q (q (w 0x6d408b803306a6 0x1bac42a8367003e 0x4403e85630dea 0x22460c880c8113) (w 0xd9c00f81b5022e 0x158c37a86eb10aa 0x44037802f00fa 0x22621d874880fb)) (q (w 0x12ca04bc01103ea 0x44037807d0136 0x1f41f8809703a6 0x25e1f880968147) (w 0x17e09d805f090d 0x144460c801d16e5 0x25c02f81e90b82 0x27c0e380b70162)))))) (q (q (q (q (q (w 0x2db403482bb06ce 0x179c42a884f0146 0x1bd437586e90c3a 0x1bc03e83f10ac2) (w 0xa9a00ec011005e 0x8e4396402f8296 0x561e0801480bf 0x129c1dc802d011d)) (q (w 0x941b0835d0676 0x2c0c328866319a6 0x774159848b0c46 0x2da447e87211446) (w 0x8e408782df040e 0x179c32686f104d6 0x13c37986751172 0x157437a86e910ce))) (q (q (w 0xc4453440258022 0x3e4070800114f6 0x1bd42f385fb19a6 0x442ae86e91172) (w 0x246c07f406f8c0e 0x1bc001823d12da 0x189c31185d90c0e 0x1bd4375887f0bce)) (q (w 0xe008801d0aba 0x1504037c3e701fd 0x21fc28582e10b4a 0x1ba443380250dd6) (w 0x1f6008801d0aba 0x44159823b0c51 0x13c03e8002812f 0x942ae86e910ce)))) (q (q (q (w 0xe008801d012e 0x1574375887f00dd 0xae400886290a92 0xe00e80250006) (w 0x2e6c3ea83530fa1 0x1bac43f80030e42 0x2a4a001c0110aba 0xb7c5d581090f02)) (q (w 0x2c405b8239021e 0x175c1a08208804b 0x9407f406f8c9e 0x1bd42f3864d0de2) (w 0x1ba4433804f1172 0xc05d80110aba 0x32c3e84025803a 0x2ec01287d50fd2))) (q (q (w 0x262001c1e70006 0x7aa012c2391602 0xcc416407d8006 0xcc2594099900a) (w 0x20340f18744813f 0x177a04fc09f0147 0x1574375807d0576 0xcc3f6407d8022)) (q (w 0xcc09640d58faa 0x4401f82530022 0x2f9402f40e18176 0x8e4580801305b2) (w 0x157437586f50c9a 0x27c0da40138022 0x2ec070801300bf 0xc04c80d500fa))))) (q (q (q (q (w 0x1f32001c011003a 0x46c02d40138056 0x1ec0ca899f0046 0xf1c049807900e6) (w 0x1ff439880c102ee 0x3f40428013092a 0x1bac42a86f50bce 0xbe41ab809b07e2)) (q (w 0x157437488b9067a 0x11345b5402b8022 0x3dc4ed835d06be 0x213c507802b01e2) (w 0xcf417c86f30cea 0x442ae86e91172 0x193c03082088057 0x16e30286090b96))) (q (q (w 0x12b40d9804500ad 0x9642a38549157e 0x4419e82f9028e 0xb440ee8114808b) (w 0x193406d820716d2 0xbe4427895d0bf6 0x93437488b9067a 0x442ae86f50bce)) (q (w 0x2afc02b84ac80c3 0x96c12c82bf0a8e 0x4033835d004e 0xcf417c86f30cea) (w 0x179c12686e91172 0x6008855d0dea 0x11415f82030345 0x1840d4800100b6)))) (q (q (q (w 0x215437a85e7049a 0x1bcc33a88b90dd6 0x213c4ae809b067a 0x6008855d0dd2) (w 0x67c04281e30025 0x1bcc33a80010d4e 0x442ae86e907e2 0x29b40b340018056)) (q (w 0x276c4ca820107a2 0x36c605822916b6 0x19d445c86f50c9a 0x213c4ae833d0de6) (w 0x9e008855d0dd2 0xf441d081e102cd 0x276c0d989950a8a 0xcf437986751172))) (q (q (w 0x1574374884f12ba 0xe3430640458022 0x9c02280d901e6 0x22e40158001016e) (w 0x157437986750dd2 0x6008809b067a 0x5cc36e820b0a1d 0x31fc12682050c26)) (q (w 0x27640ef8abf095a 0x141858b5f00ea 0xcf417c800106ca 0x215437a85e70006) (w 0x157437488b90dd6 0x432000c011003a 0xe008816903da 0x1609a81d91179))))))) (q (q (q (q (q (q (w 0x23c2d2857d089d 0xbfc331897b094e 0xcec373848b05f6 0x3bc2f380050682) (w 0x1a40748b6d0006 0x187437488b910ce 0x9e008855d0dea 0x1b9c314854714d1)) (q (w 0xa24104402b8022 0x193c03183c90ba2 0x25c24582ff0c46 0x1bac43f802703e6) (w 0xac0a186f30cea 0xc077886701d2 0x17ec07c861d000a 0x1ba445c8b6d00d2))) (q (q (w 0x442ae86f50bce 0x8e42dd8024804f 0x24401b8318804b 0x28c01987530e66) (w 0x26404b8025036a 0x3e40688005004e 0x18742fd864d0942 0x742ae86f50bce)) (q (w 0x4034801116da 0x189c37e806e800b 0x19d437a861d0fd6 0x445b6855d0de6) (w 0x2c405b80bb00d2 0x113c44780fa804b 0x6bc30f8509084a 0x8ec53c82db0afe)))) (q (q (q (w 0x4d465b40278566 0x3a40778027004a 0x1bd430e86eb0006 0x157437488671172) (w 0x2c4034801116da 0x1bd400f81ea8007 0x17c00880990aba 0x1400880030176)) (q (w 0x4aa001c001003a 0x110c5b68b2706fa 0x213c37986751232 0x1ba445c833d05f2) (w 0x1ff2002c0110aba 0x33c04284950876 0x3ca00fc0110136 0x11400f80b7009a))) (q (q (w 0x2464221837d000a 0xc19e8b270136 0x22e433a800116da 0x157437486f3109e) (w 0x4e2000c011003a 0x13041dd83890042 0x2002001c5c119aa 0x1d12002c8190066)) (q (w 0x1ffa008c7530066 0x13ac53a401d8032 0x74c3a4401f925a 0xe5c4a940218ea6) (w 0x219c2c140259122 0x9e37986750dd2 0x91a015c70b1429 0x325c2b240338002))))) (q (q (q (q (w 0x11621d8010806f 0x6340bd806b0035 0x4004404d8002 0x402c839e80af) (w 0x17e094883080b7 0x2d2030c0c9045d 0x9da031c00100b2 0x2f32033c61b131a)) (q (w 0x1be13b827302c6 0x34421d89910e89 0xb540ed84490bd6 0x1c842bb82df009e) (w 0x215437a866104d6 0x158437488670dd6 0x60c38a407980a6 0x1dc04087450e92))) (q (q (w 0x814138823704ce 0x275c15882b508d6 0x76c0a883e300f2 0xe84375885505be) (w 0x11416a85771726 0x219c37a86610c9a 0x402985610dd2 0x186000806080ef)) (q (w 0x136c11f833f0465 0x2eac30d81db04ee 0x15dc1ab82df1726 0x1bd4326866101b6) (w 0x1ba443386eb10aa 0x10ec01040798ac2 0x1ba437986750d4e 0x1dc029856100f2)))) (q (q (q (w 0x1cbc0bb801a80ef 0x61203cc00100ba 0x3234138407780ee 0x5a461182fd05fe) (w 0x1874044807b80d2 0x1f62af86f50c9a 0x11ac040c16312f5 0x9c0ed82b505fe)) (q (w 0x15dc16f89d71726 0x187442a8867008a 0x1bac37480690cc2 0x1f425085610dea) (w 0x22203ec07700a6 0xc1a7408593fe 0xfc404284c11056 0x1dc03e85610dd2))) (q (q (w 0xdfc496835480ef 0x15dc47d819901be 0x84403b818480fb 0x8a004c0010012) (w 0xd4409b8b9d01ca 0x186004841700c2 0x67202dc05b0011 0x106c02d406180c2)) (q (w 0xa4042405b8012 0x84402d80610012 0x47c47d400980ae 0xc4a02dc0011412) (w 0x18600085690aaa 0x21fc42a893b00fd 0x309432540778002 0x20c4006880880ff)))))) (q (q (q (q (q (w 0x400487fb064e 0x126c08e8498801b 0x22628b83b0810b 0x17ec44083250c95) (w 0x23e2c983b70e02 0xb1a048c32709a9 0x413240938002 0x26600083d2812f)) (q (w 0x99a04fc00107c1 0x413440a38002 0x2d600080c28163 0x91205bc0010191) (w 0x40ab40bb8002 0x30e00082ca8183 0x107a064c001027d 0x40ac40cf8002))) (q (q (w 0x37e000847081ab 0x11fa070c00108e5 0x40af40e58002 0x3b60008b0881d3) (w 0x142079c0010341 0x405f40518002 0x31600080c4817f 0x42a07cc0010581)) (q (w 0x42f940fb8002 0x166000805881fb 0x53a07fc00102a1 0x40d341098002) (w 0x436000812e8217 0x702087c00103ed 0x40f841118002 0x46e00082b6822b)))) (q (q (q (w 0x6a08ec00104c5 0x172403140018002 0x152411f81488037 0x232413c889103b6) (w 0x15dc0b4868905be 0x215437a864d0cc2 0x157c37488670dd6 0x61c3fc85cc80c7)) (q (w 0x1bac42a829d0326 0x47e2af86e910ce 0xfa2090c009024d 0x27845aa82b5057a) (w 0x7e40c5412793ae 0x141c25c8b77024e 0x4741f3412996aa 0x4ae13882770a92))) (q (q (w 0x2adc158813300ed 0x192442a86190b26 0x76c0cb40778c8a 0x186442a8b4f0cba) (w 0xeec08d412d8c2e 0x243fe85c70946 0xd7c18b83b88237 0x734000805d06ba)) (q (w 0x1fc057868d01f2 0x1c8428484a70c96 0x5c40b0887f01fe 0x29b404a84a880bb) (w 0x16a4068853f0afa 0x21fc02e8bd70b4a 0x193451188b90dd6 0x13c37a845d05be))))) (q (q (q (q (w 0x19d41f886e910ce 0x13e08d85610de6 0x154c08a831507c9 0x151c25683370826) (w 0x9dc464828b01a2 0x193416f845d009e 0x22e4375887f0dea 0x13e08d85610dd2)) (q (w 0xbc14883bb01f5 0xbe0a580ff0b8e 0xfc401f804f0ea1 0x13e439802f1062) (w 0x4c427b80331335 0x144528828d0b2e 0x3fc0278821090a 0x215402d402f805e))) (q (q (w 0x1584375804f90fe 0x1b3a02dc009038a 0x176278809d0bfa 0xd7c18f83171851) (w 0x5c4253807906ba 0x243fd872102c2 0x284331802c80f3 0xb60ed858f0c4e)) (q (w 0xb438088810321 0x9dc46480d7047e 0x9e450a850900f2 0x20942bb848905aa) (w 0x13c3228a230cde 0x241f8805b0ff6 0x3fc0a5802f10e6 0x1fec027870b05be)))) (q (q (q (w 0x3fc0a5802f00b6 0x196203cc8730012 0x243fd8079009e 0x3fc0a5802f00b6) (w 0x39c000404f90e6 0x9cc02e829e8003 0x17611f82b51836 0x58439981770001)) (q (w 0x28c145898e8003 0x72c04282b10aaa 0x52c07f80e10002 0x21fc37a864d003a) (w 0x158437488b90dd6 0x44004801908ba 0xc40a6400187e2 0x2dbc091804b0706))) (q (q (w 0x3fc00480c70222 0x20cc2e0845b0296 0x21cc250804f0002 0xcc1094001805e) (w 0xa342cb813109ee 0x207c242805114a2 0x3e4008403381fe 0x14414680390262)) (q (w 0xcc02d8117090a 0x3fc0a5802f0002 0x643983f10012 0x4742a483e70419) (w 0x187443f82771192 0x159437a86eb0c9a 0xb7c39080090912 0xbe4398c9502d2)))))))) (q (q (q (q (q (q (w 0x152019c0c50045 0xbc6068a510242 0x12e2208010805f 0xbc0a9800d1065) (w 0x202006c87307e2 0x136c03181270442 0x158437a8b550c3a 0x1c840048489038a)) (q (w 0xbe000800d05be 0x23c09682ff12f5 0x23240788549047e 0x13e2bb82df04ee) (w 0x1c4c532802d05a9 0x190c32688550cae 0x142c284804f0c8a 0xfc424481690bde))) (q (q (w 0x1fec412857705be 0x4006802f0012 0x29440d6405590e6 0xbc3a78055103e) (w 0x193403d402f90e6 0x1562b086f50c3a 0x9c401c8237012d 0x25ec0cd82fd0266)) (q (w 0x22a031c0690012 0x18c0b089eb069a 0x12142608a510022 0x193430e80551046) (w 0x2400c85610dea 0x34439889507e2 0x1272006c02f0002 0x13e404c833101be)))) (q (q (q (w 0x31c074843f0182 0x1d3c22d85c10012 0x2254017800d1066 0x4aa000c8730002) (w 0x21fc30e864d02d2 0xb7c2b086f50dd6 0x3c45a7888a801b 0xbe46482770a92)) (q (w 0x15607f814b00b5 0x1214260816300c5 0x225400681f5024e 0x1bd4326861d00aa) (w 0xaa4083826d0ac2 0x156c00c81bb05be 0x439080090912 0x46c4ff8250801b))) (q (q (w 0x2408382f1019a 0x76c02e8bea80ab 0x195c37d864d011a 0x1a9434e869f02de) (w 0xcf458c831b0c36 0xf2c06d857705be 0xf202dc4010896 0x734098803102fa)) (q (w 0xe427b80f90662 0x12140288597022a 0x20243a7805b103e 0x52c00d87fb104a) (w 0x1c84004848901fe 0xc6000800d00aa 0xf1c0d685131415 0xcdc40f872f0892))))) (q (q (q (q (w 0x1d3c1d189ff0802 0xe63fd88251012 0x13a01ec9ff0fe1 0x17bc285850900ee) (w 0x5a42bb8489100a 0x13e4ff8009007a 0xda4283808d0055 0x21940438c250ef2)) (q (w 0x112c21f84310426 0x10043a4872b0892 0xe8c0718337067e 0x13c0e7880304a2) (w 0xc401c8029099a 0x1c8400482df0aee 0xae000800d00aa 0x43a018cb6f01e5))) (q (q (w 0x119439781770862 0x13e004801b1066 0x20cc4ff8003103d 0x30ac03040039012) (w 0x2421f803101fa 0x20343a2805188c6 0x1d2202ac5c9099a 0x15465589ff00a2)) (q (w 0xc01484cd0b92 0x4006802b009e 0xe532802c8003 0x134075808311d1) (w 0xae0368216801b 0x38438f800d0046 0x439e859f08ba 0xb60008c40801b)))) (q (q (q (w 0x1bac42a836300f9 0x1362b086f30cea 0x15dc0ed811f107d 0x163c5c480a0809f) (w 0x13402782db00ab 0x122413c8069004e 0x1bac42a86f50cc2 0x15dc2b086e910ce)) (q (w 0x1f2c006802d0f9a 0x439087c710e6 0xb6c1708054809f 0x1a40138129009a) (w 0x13c3e284850982 0x3401687cd0aee 0x12242b086eb10aa 0x443987cb0e42))) (q (q (w 0x176c0b580ec801b 0x1b5465c40278c16 0x2e40598026805b 0x1394610895c804f) (w 0x23bc507404d8bb6 0xc5c0268369005a 0x40413d821d063e 0x13603483cb0aee)) (q (w 0xee046892d0075 0xf2c01389b117e5 0xb2013c0b30172 0x364182402d8076) (w 0x19c41fe8a0f164e 0xb437d8701109e 0x1a402680b3004e 0x1f1c3908101067a)))))) (q (q (q (w 0xa43e285770796 0xbdc3e687cb0036 0x12240068b910f82 0x3600080090f7e) (w 0x1f2c26680510e79 0x343e780190b82 0x2eaa000c0090002 0xad40a28603013a)) (q (w 0x262f88369047e 0x1fea006c3f91011 0x64406401b803a 0x15c00040279012) (w 0xb62ba83728003 0x1ac08c81030085 0xe4201dc0eb0106 0x2dc011404385fe))) (q (w 0x42404b404d816a 0x25c453183de809f 0xac4072405190fe 0xf3c19588d680ab) (w 0xf94532813d0a92 0x1c2c43f88550dbe 0x15dc18e82df05aa 0xbb))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,229),(1,517282369375261150965513987850844567486510),(2,1026889992394014806),(3,963825851366547497),(4,4650127345132646885461379822987662047930859564),(6,117655798071382),(7,14631420108),(8,85770363674710),(9,117659959001142),(10,1786065),(11,17114046585),(12,17114497145),(13,136353669955668),(14,116556689252436),(15,114861087508187283341484109),(16,85770363519016),(17,9798992004),(18,14093884498194371043396),(19,1117010369560166486),(20,2040039),(21,86321394655272),(22,633901168917095567008012902462),(23,2556457008687339670089530811083880409144208725638363144230),(24,1153061707238965405),(25,86321663197318),(26,126458199507046),(27,567520080415088695),(28,614082944838889512143868583977),(29,8191322728968320245800),(30,7896161283299177062441),(31,1134976383652405334),(32,1477236208819298311),(33,49183971407716159896934709848512471058),(34,117106445066326),(35,138554371768461),(37,139096677621846),(38,14295408774),(39,828760197904244776),(40,69293757475231887634727092326685491262),(41,1745020),(42,15385413275336244232253),(43,183),(44,16711622696),(45,2576175536713918188384680189378615),(46,21104029996759813114967546266934149161),(47,16912449656),(50,1261054627659563013),(51,8377402761072106501554490648748054),(55,1000349247404596392922376904726),(56,210023767433302),(58,8322211907),(68,140754603163855),(71,2535603289865714953374445525606420),(72,14362312789),(73,12684992669),(76,101166680875141),(77,8120885333),(79,104465954168982),(81,103366039732372),(82,4686022490508392587311),(83,262463237633895815541051154436),(84,33551455035463848864268334),(85,2040021),(86,8486529149602854527017),(88,103366442385556),(93,1499315),(94,117658280968276),(95,10537312403),(97,16980091037),(98,10537312389),(99,140754602877100),(100,12685000861),(101,16980304085),(103,140754200363191),(106,16980091054),(110,51509735027124817353792082289768103957),(112,14429692051),(113,572004987136761911),(115,80274080735272),(119,7181353014),(122,626449649481590099767108632616),(130,6789226075723526103080),(132,11074052136),(133,12416639016),(134,11611185192),(137,16712015912),(146,140203169079398),(147,4686036011202946514990),(160,13134568224772871004165),(170,15638257704),(173,54500498015166509884480244650269507650),(174,16711925975),(178,118211795451958),(186,17181909205),(187,11879456808),(188,100617059360808),(191,100616522227752),(193,1040449721154461736),(194,16644743288),(199,16711860348),(202,12819292332),(210,828762948495523990),(213,101716033871912),(225,113945944534679557234941974),(226,7821991513133123534903),(231,8053940326),(232,633900262296643962814129111226),(233,17114652712),(235,79723989368872),(237,14020966716627682312237),(241,17114259613),(242,1148554258783903889),(254,139102852333725),(262,14228095060),(264,14295679030),(270,3800421139085556785172),(292,140204444155944),(296,116556286443604),(299,1040449725517127830),(316,1720444885033345071),(320,66527702065237),(328,16980304078),(330,2150158273491421307821162794336277),(338,12101519022650376617992),(340,2072790),(343,13825712261),(362,1720444885033271351),(376,16980295766),(378,1026938368556703785),(379,963886880704634934),(397,3210116313280856645670),(403,8322211925),(423,17047396478),(424,16711901399),(436,15053020595190753755202),(465,314474552821451150514035548201),(466,6288240255593688089911211581579286),(512,572025878461734967),(519,4686017986907825692713),(562,136353804877980),(565,4095636594410358423596),(584,2576175536713622981926657091674158),(585,136353804877968),(601,17046683732),(618,14362312790),(646,1648378493358686254),(650,4612235513112969232461),(656,102762605759835960655773702),(743,1769950938648330244),(747,1823994134176776196),(757,21104030033899525782759295535204892694),(765,3547417),(781,15237402456538739040278),(789,14942340130748496445506),(794,1878068121400131634),(801,3383607),(806,3547447),(816,3547457),(819,1044962114592628775),(826,3514697),(849,1715930838569099349),(851,15238487854838012633143),(868,3481959),(912,1491011),(938,1148556459015700687),(955,1540300897656692758),(967,1144039658134085701),(979,463926292795531305),(1005,1116993323036344440),(1007,262474118076930293647676858374),(1033,125358957011044),(1045,124830151204862004552196151),(1059,3416421),(1063,3383639),(1066,3416445),(1068,1153061708313116883),(1075,3383679),(1087,3416405),(1093,6896281737245057883437319374520340),(1098,136351858475049),(1116,3383655),(1124,1396185707164614694),(1173,1026920776303419446),(1179,15237573608719084118071),(1189,1878069769795043388),(1199,1697904892972613687),(1208,186923755462741),(1218,13208332683068834242601),(1224,122060220833942),(1228,16711868600),(1236,4612235513111828078633),(1237,1040450275608510671),(1243,1333121018059104264),(1247,180326282944580),(1255,140751985631440),(1262,1612398074918617126),(1264,572025880273731646),(1267,1035945576267300947),(1279,56630687752233),(1290,1720444885033402430),(1297,170428463505427),(1305,1477236208819634217),(1314,1117010915222388856),(1316,3726634162789846163476),(1319,3911115112128344326210),(1322,1819512527802261548),(1329,1878069770868924493),(1330,25502392379),(1349,1878056575655616589),(1360,1711436586065633325),(1367,841831266384589701591029284930),(1379,68916815471344631917691028),(1381,4464535452035601326102),(1404,1603350193599430733),(1428,314468809833471633322033012780),(1450,572025880273862718),(1452,63478284034711521827191134588122882070),(1464,1153061709118496990),(1481,1720444884832075831),(1487,1040453574143393927),(1492,3210102802482377187336),(1493,1396185707164614678),(1498,1117020816129425449),(1504,1531279404348096589),(1515,14093884495994609393686),(1524,115457101791187840623108118),(1544,1531279404482338836),(1554,1842018981268070406),(1568,16980033590),(1569,812120705626194503831615193096),(1574,16980410468),(1584,855785096552431751),(1591,463926292795531286),(1602,21103644603738430964414112925221240876),(1608,9445795929614452129967),(1610,16644014200),(1620,463926292795531319)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2753263 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x252a019c0bf0065 0x5e40d2405580aa 0x5fc63040618216 0x462640638216) (w 0x1b602b87c280d7 0x1ae000806b102d 0xa03bc43b0e8d 0xb545c982790742)) (q (w 0x19842bb881105be 0x219c37588550dea 0x403585610dd2 0x1934102802e8007) (w 0xb7c375887f0dea 0x219c5c982d50742 0xbe2bb85610dd2 0xc0178a6508d5))) (q (q (w 0x21540ed88110fb2 0xb7c37a86610dd6 0x219c5c982d50742 0x1ac2bb85610dd2) (w 0x1dc3f940038002 0x273a001c0010006 0x172420c83511026 0x44008003102a)) (q (w 0x11aa001c00100da 0x113410284a7047e 0x2e4c0ed82771756 0xb7c06d840112be) (w 0x1bd432686610aee 0x1ba443386eb10aa 0x1b403580030ac2 0x44c2b940778002)))) (q (q (q (w 0x172420d89ff00b2 0x1e60008029101e 0x1f6403c805b0fe5 0x2054014880f1022) (w 0x4035800300ee 0x1672001c00100da 0x3242016c5c7005a 0x171c148859b0776)) (q (w 0x1a8c2c7405b81aa 0x354115805a80d7 0xac01d802280b7 0x1d4407087310057) (w 0x13a4016403b88ba 0x16c1e381770502 0x83401d84410e2a 0xb616f800300a6))) (q (q (w 0xee21d80cb0ea1 0xc741528a8b155d 0xec10680691466 0x21fc433867500e2) (w 0x157c37586e90de6 0x1c84001859f005a 0x24dc06e402d84d6 0x49c44583cd0902)) (q (w 0xe840178a630012 0x136c374887f13c2 0x76c135872116aa 0x15dc37588550cc2) (w 0xc2af86f50c9a 0x9bc4ee402f85be 0x108406886350822 0x9e400f80090bd6))))) (q (q (q (q (w 0x27841d084490902 0x219c45c88470c9a 0x1c845aa84db0dd2 0x1bd433081db04d6) (w 0x15dc2af86eb10aa 0x71420a800305be 0x3444c8401f805e 0xbc0e2801f0386)) (q (w 0xc2af89e10892 0x1f3200fc02d05be 0x15c620402d80ae 0x592016c01f005a) (w 0x2ca201dc7bf0876 0x24ac0288971004a 0x2a8443f80ef0e42 0x4531857710aa))) (q (q (w 0xee02b803a804b 0x219c01d80570049 0xc2af86eb0dd2 0x135400fc02d003e) (w 0x1d1401780bc804b 0x1f02012c01f004a 0x7e00f802500ae 0x26ac026842d158d)) (q (w 0x10541ea845d173e 0x5743fd40258002 0x5743a7402d88ba 0xee02b87ca805f) (w 0x17c22e8441005d 0x7c02f82f1003e 0x38422e802a805f 0x7c3a7872f0057)))) (q (q (q (w 0x1744df808e809b 0x26a430b866f0086 0x15dc06980f100aa 0x10e18e826b0e42) (w 0x17ec42a81db0749 0x1c4c38586610c9a 0x1944db80a680a7 0x17d430b82771756)) (q (w 0x10c02980510c8a 0x209439085770ff6 0x9ac44a806905be 0xc017804d030a) (w 0x298c2904043803e 0x11740ae404d90fe 0xea021c04300a3 0x7c021845d02ba))) (q (q (w 0x10e275858e8077 0x1c9c1e381770a79 0x1724089806b09d2 0x1fc400380030aee) (w 0x3401780030156 0x1e01d801f1012 0x129c01a81551055 0xb7c5f4827712be)) (q (w 0x19341f8801301b6 0x3637488670dea 0x36c16f8b590385 0x1ba443386f50c9a) (w 0x7e00180070ac2 0x15c006402f8e7a 0xba006c0070ac2 0x34017c0570876)))))) (q (q (q (q (q (w 0xee02b82f6806b 0xfc4006801f006a 0x199c50a400d800e 0x190c433861b04ee) (w 0x14e0068184806b 0x186c13b84a71429 0x89202ac64310ce 0x124431583010c5e)) (q (w 0x1bec3478aa11782 0xc05280550cae 0xf2c2bb82df01b6 0x1c200844b089a) (w 0x14dc02381d680ab 0x12f41e381770356 0x81418d83370e5e 0x113450a85070152))) (q (q (w 0x1bec02184010896 0x15440f8155006a 0x36c16f88250fca 0x14c3fd810b0f96) (w 0xfc415488310aee 0x4001800d000e 0x5b46128c10808f 0x1c2c32682770012)) (q (w 0x10c1b480470e26 0xd437d868f1542 0x112c02a881f02aa 0x14c3fd8401089a) (w 0xb7c06d87e5104a 0xaa441880030aee 0x42c3e5800707e2 0xcfc1ad4009801a)))) (q (q (q (w 0x304407b8c25149e 0xfc4154805e808f 0xda418e804680b7 0x1bec336868f0086) (w 0x15440f8155006a 0xb7c200844d0896 0x1f94412800301b6 0x14c3fd805b0aee)) (q (w 0x1f6a01ac007001a 0xcc058809f0212 0x13c3ed404380c6 0x10c01980c900c2) (w 0xca021c0bb00c6 0x26405887db020a 0x10c0ca810d0126 0x1d3c01a87cb0176))) (q (q (w 0x173a004c00d0012 0x11ac36b84ef0282 0x151c11f80a90a1a 0x9dc1cd8049040a) (w 0x2f5c5658bab0eee 0x103c16f8a2312be 0x1d402b801301b6 0x211c37a864d07e2)) (q (w 0x1ba4433884f0dd6 0x3600380030abe 0x3400f802f0075 0x36003800907e2) (w 0x20c43a7843b0071 0x1f2c00483f10552 0x2602b8007001a 0x172408980590ad9))))) (q (q (q (q (w 0x321416a400d8012 0x1c3c0ed88c915f2 0x1984326884710aa 0x29436686c50d92) (w 0x1fdc240898502d2 0xc2bb800704a2 0x2ac004401f85be 0xe8c28a8294805f)) (q (w 0x73c4f38a490896 0x27fc00f80e30802 0x342ad80290006 0xbc0c785770e42) (w 0x7e00383f10012 0x7c3df87a70f89 0xa40038003005e 0xe02b800d0012))) (q (q (w 0x1e2e48113019d 0x12004c0010e8d 0x440a87c3006e 0x10e401f40058006) (w 0x1a9c009400d8006 0x19d4374800d07e2 0x36001855f0de6 0x64193804b1069)) (q (w 0x3254001800d0036 0x4e0018044801b 0x64013802b0e65 0x7e00180110026) (w 0x13a40354027830a 0x145c04481d10aea 0xc400a800f0392 0x116c0028431087e)))) (q (q (q (w 0x1284404800d0b82 0x7c41980270036 0x7c3a780030002 0x8440018036801b) (w 0xc006809b0036 0x31bc0c2801a802b 0x3400a87cb01b6 0x1602b8003000a)) (q (w 0x208c40680250035 0x1cca006c003000a 0x4407080230306 0xc40680051046) (w 0x10d412b81fc802b 0x1f7c0ea80f4803f 0xb64020807301ce 0x9cc13a873305ba))) (q (q (w 0x8dc2ab801f01a2 0x4406180c50146 0x3400a800b0212 0x193440680051046) (w 0x158437a86f30cea 0x40018819105a 0x1401288228017 0xaba006c003101a)) (q (w 0x293c0ad401f8726 0x1e3c4b88011003e 0x3400d8a63002a 0x21fc33a800b106a) (w 0x142b086eb0de6 0x40018819105a 0x2e00187cf0e42 0x26c001834f0035))))))) (q (q (q (q (w 0x5c010400b8016 0x2e001800b000a 0x20cc00281d3103d 0x1602b80030016) (w 0x924005c0030965 0x2062006c00500b2 0xc00080590492 0x2664654880c8023)) (q (w 0x92400180291046 0x1f3a008c01100b2 0xc02c80110492 0x12006c005001a) (w 0x19a002c00d000e 0x2dc42d9854d05ae 0x118c21d87490a22 0x1ba42e080db13fe))) (q (q (w 0x142b186f50c9a 0x1d3a003c0130422 0x1c2e0843b02ea 0x1efc016803c800f) (w 0x2c003801d04a2 0x1e02b8003000a 0xa94621400b87c6 0x20b44b88007063a)) (q (w 0x28cc545887f0fda 0x1bcc33a80690dd6 0xc00388190aca 0xc4198001000a) (w 0x216412b8bb4801b 0x26428b8755148a 0x10c4063843f001e 0x170422d8441112a)))) (q (q (q (w 0x4002800d0032 0x3400c874f0016 0x124a007c0570016 0x2c006800f03ca) (w 0x2e005800f08ca 0x1417a800d80a2 0x2b2007c001000e 0x4007800b0052)) (q (w 0x32a40034011800a 0x1ba009c00f0022 0x191430b89b714aa 0xce419f85d7009a) (w 0x29245d480b30172 0xf2c048831d00d2 0x441358721001a 0x4c06d855b039e))) (q (q (w 0x1c002800f0016 0x20640f18008801b 0xc000800d0f86 0xc74078821c8003) (w 0x1c002800f0002 0x1c007800118de 0x208c09287c48003 0x2c014800d0002)) (w 0x6 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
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
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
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
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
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
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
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
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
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
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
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
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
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
  intro h12 h16 h28 h32 h36 h44 h52 h58 h59 h64 h79 h100 h110 h112 h120 h122 h123
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u15 := (R u79 Z724 79)
  have u80 := (R u16 Z777 16)
  have u14 := (R u32 (R u16 (R u12 Z789 12) 16) 32)
  have u8 := (R u32 (R u16 (R u12 Z794 12) 16) 32)
  have u48 := (R u32 (R u16 (R u12 Z796 12) 16) 32)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u46 := (R u110 Z2329 110)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2753263 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4125,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u21 Z1140 21),Z2201,Z3447⟩,⟨(R Z298 u69 69),Z1384,(R u57 Z2490 57),Z3670⟩,⟨(R u79 Z647 79),(R (R u32 (R Z1628 u28 28) 32) u64 64),Z2797,Z3876⟩,⟨Z971,(R u37 Z1911 37),(R u121 Z3132 121),Z4013⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4152,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u32 Z1187 32),(R u37 Z2287 37),Z3519⟩,⟨(R u65 Z434 65),(R u85 Z1475 85),Z2594,Z3721⟩,⟨Z830,(R u36 Z1728 36),Z2851,(R Z3904 u8 8)⟩,⟨Z1016,(R u37 Z1972 37),Z3231,Z4033⟩⟩,⟨⟨(R u1 Z91 1),(R u57 Z1251 57),(R u112 (R u110 Z2371 110) 112),Z3570⟩,⟨Z492,Z1532,(R u120 Z2674 120),Z3783⟩,⟨Z902,(R u36 Z1775 36),(R u57 Z2924 57),(R Z3948 u14 14)⟩,⟨(R u21 Z1050 21),(R u120 (R u112 Z2051 112) 120),(R u120 (R u112 Z3298 112) 120),Z4055⟩⟩,⟨⟨(R u36 (R u12 Z150 12) 36),(R Z1336 u122 122),(R u112 (R u79 Z2417 79) 112),Z3619⟩,⟨(R Z538 u15 15),(R u32 Z1562 32),(R u101 (R u85 Z2736 85) 101),Z3833⟩,⟨Z936,(R (R (R u36 Z1844 36) u44 44) u52 52),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z3990⟩,⟨(R u21 Z1085 21),Z2112,Z3333,Z4093⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4130,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1144 21),Z2214,Z3495⟩,⟨(R u79 Z344 79),(R Z1392 u123 123),Z2541,Z3691⟩,⟨(R u110 Z707 110),(R u37 (R u1 Z1677 1) 37),Z2823,Z3881⟩,⟨Z982,(R u110 (R u101 Z1936 101) 110),(R u121 Z3150 121),Z4017⟩⟩,⟨⟨⟨Z61,Z4158,Z61,Z61⟩,(R u120 Z1215 120),(R u110 (R u101 Z2311 101) 110),Z3525⟩,⟨(R u65 Z447 65),(R u85 Z1488 85),(R (R Z2615 u52 52) u59 59),Z3754⟩,⟨(R u21 (R u1 Z849 1) 21),Z1755,(R u120 Z2889 120),(R Z3910 u8 8)⟩,⟨Z1022,(R u101 Z1987 101),(R (R Z3236 u59 59) u64 64),Z4039⟩⟩,⟨⟨(R u1 Z104 1),(R u121 Z1271 121),Z2382,Z3577⟩,⟨Z505,Z1544,(R u120 Z2680 120),Z3789⟩,⟨Z908,Z1808,(R u57 Z2928 57),(R Z3954 u14 14)⟩,⟨(R u85 Z1062 85),Z2064,(R u120 (R u112 Z3307 112) 120),Z4060⟩⟩,⟨⟨(R u36 (R u12 Z161 12) 36),(R Z1340 u122 122),(R u79 Z2424 79),Z3641⟩,⟨(R u79 Z555 79),(R u79 Z1591 79),Z2753,Z3858⟩,⟨Z945,(R u37 (R Z1888 u5 5) 37),Z3098,Z3996⟩,⟨(R u85 Z1106 85),(R (R Z2141 u44 44) u58 58),Z3341,Z4099⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4142,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1158 85),(R Z2221 u123 123),Z3505⟩,⟨(R Z401 u80 80),Z1429,(R (R Z2563 u52 52) u58 58),Z3708⟩,⟨(R Z718 u80 80),(R u101 (R u65 Z1703 65) 101),(R u120 Z2837 120),Z3885⟩,⟨Z989,(R u101 Z1941 101),(R (R Z3180 u58 58) u64 64),Z4023⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4165,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u120 Z1224 120),(R u112 (R u110 Z2359 110) 112),Z3551⟩,⟨(R u12 Z462 12),Z1500,Z2630,Z3763⟩,⟨(R u85 (R u65 Z875 65) 85),(R Z1760 u100 100),(R u120 Z2904 120),(R Z3916 u8 8)⟩,⟨Z1029,(R u101 Z1998 101),(R Z3260 u123 123),Z4044⟩⟩,⟨⟨(R u65 Z126 65),Z1288,(R (R Z2406 u15 15) u48 48),Z3593⟩,⟨Z512,(R Z1549 u96 96),Z2688,Z3813⟩,⟨Z924,(R Z1814 u100 100),(R u121 Z2941 121),(R Z3959 u14 14)⟩,⟨(R u85 Z1069 85),(R u57 Z2076 57),Z3321,Z4081⟩⟩,⟨⟨(R (R (R Z271 u5 5) u8 8) u14 14),(R (R Z1363 u28 28) u59 59),(R u79 Z2428 79),Z3654⟩,⟨(R u16 (R u12 Z566 12) 16),Z1597,(R Z2776 u56 56),Z3862⟩,⟨Z956,(R u101 Z1894 101),(R (R Z3102 u122 122) u123 123),Z4002⟩,⟨(R u85 Z1110 85),Z2170,Z3428,Z4114⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4147,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1168 85),(R u112 Z2255 112),Z3512⟩,⟨(R u1 Z408 1),(R (R Z1445 u76 76) u96 96),(R Z2589 u122 122),Z3715⟩,⟨(R (R u79 Z772 79) u80 80),(R u36 Z1724 36),(R u120 Z2841 120),(R Z3899 u8 8)⟩,⟨(R (R Z1011 u28 28) u52 52),(R u37 Z1961 37),(R u110 Z3200 110),Z4028⟩⟩,⟨⟨(R u65 Z70 65),(R u57 Z1239 57),(R u112 (R u110 Z2367 110) 112),Z3564⟩,⟨(R u12 Z474 12),(R u32 Z1511 32),(R Z2642 u123 123),Z3776⟩,⟨Z897,(R u36 Z1770 36),(R u120 Z2909 120),(R Z3943 u14 14)⟩,⟨Z1039,(R (R (R Z2035 u8 8) u48 48) u56 56),(R u120 Z3292 120),Z4049⟩⟩,⟨⟨(R u65 Z130 65),(R (R Z1312 u28 28) u58 58),(R u112 Z2413 112),Z3615⟩,⟨(R u12 Z521 12),(R u32 Z1554 32),(R u37 (R u21 Z2710 21) 37),Z3821⟩,⟨Z928,(R (R (R u36 Z1839 36) u44 44) u52 52),(R (R (R u121 Z2945 121) u122 122) u123 123),Z3983⟩,⟨(R u21 Z1078 21),(R u121 Z2100 121),Z3326,Z4087⟩⟩,⟨⟨Z287,(R Z1367 u59 59),(R u112 (R u110 Z2473 110) 112),Z3661⟩,⟨(R (R (R u12 Z589 12) u28 28) u44 44),(R u32 Z1608 32),(R u120 Z2792 120),Z3868⟩,⟨Z967,(R u101 (R Z1904 u69 69) 101),(R u57 Z3111 57),Z4007⟩,⟨Z1129,(R (R Z2191 u44 44) u59 59),Z3437,Z4119⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4126,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u21 Z1141 21),Z2205,Z3449⟩,⟨(R u79 Z331 79),(R Z1389 u123 123),Z2511,Z3680⟩,⟨(R u79 Z648 79),Z1659,Z2798,Z3878⟩,⟨Z972,(R u101 Z1932 101),(R u121 Z3138 121),Z4014⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4153,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u32 Z1193 32),(R u37 Z2290 37),Z3521⟩,⟨(R u65 Z437 65),(R u85 Z1482 85),Z2607,Z3722⟩,⟨(R u21 (R u1 Z836 1) 21),Z1729,Z2852,(R Z3905 u8 8)⟩,⟨Z1017,(R u37 Z1974 37),(R (R Z3232 u59 59) u64 64),Z4034⟩⟩,⟨⟨(R u1 Z92 1),Z1256,(R u110 Z2374 110),Z3572⟩,⟨Z495,Z1533,Z2675,Z3784⟩,⟨Z903,Z1782,(R u57 Z2925 57),(R Z3950 u14 14)⟩,⟨(R u21 Z1057 21),(R u112 Z2052 112),(R u120 Z3301 120),Z4057⟩⟩,⟨⟨(R u36 Z151 36),(R Z1337 u122 122),(R u112 (R u79 Z2418 79) 112),Z3620⟩,⟨(R u79 Z550 79),Z1566,(R u101 (R u85 Z2742 85) 101),Z3835⟩,⟨Z941,(R u37 Z1875 37),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59),Z3991⟩,⟨(R u85 Z1103 85),Z2117,Z3337,Z4094⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4131,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1154,(R Z2217 u123 123),Z3496⟩,⟨(R u79 Z346 79),(R Z1393 u123 123),Z2547,Z3694⟩,⟨Z714,(R u37 (R u1 Z1678 1) 37),Z2824,Z3882⟩,⟨Z983,(R u101 Z1937 101),Z3155,Z4018⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4159,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u120 Z1218 120),(R u101 Z2320 101),Z3540⟩,⟨(R u65 Z450 65),(R u85 Z1490 85),(R (R Z2616 u52 52) u59 59),Z3755⟩,⟨(R u85 (R u65 Z862 65) 85),Z1756,(R u120 Z2894 120),(R Z3911 u8 8)⟩,⟨Z1023,(R u101 Z1995 101),Z3247,Z4040⟩⟩,⟨⟨(R u65 Z116 65),(R u121 Z1274 121),Z2394,Z3578⟩,⟨(R Z506 u76 76),Z1545,Z2682,Z3791⟩,⟨Z920,Z1809,(R (R (R u57 Z2929 57) u58 58) u59 59),(R Z3955 u14 14)⟩,⟨(R u85 Z1064 85),(R u57 Z2067 57),Z3317,Z4062⟩⟩,⟨⟨Z173,Z1341,Z2425,Z3644⟩,⟨(R u79 Z556 79),Z1592,Z2770,Z3859⟩,⟨Z946,(R u101 Z1889 101),(R (R Z3099 u122 122) u123 123),Z3997⟩,⟨(R u85 Z1107 85),(R (R (R Z2143 u44 44) u46 46) u58 58),Z3373,Z4100⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4143,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1159 85),(R Z2222 u123 123),Z3506⟩,⟨(R Z403 u80 80),Z1435,(R (R Z2565 u52 52) u58 58),Z3710⟩,⟨(R u79 Z761 79),(R u101 (R u65 Z1704 65) 101),(R u120 Z2838 120),Z3886⟩,⟨Z990,Z1958,(R (R (R Z3181 u46 46) u58 58) u64 64),Z4024⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4166,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u120 Z1227 120),(R u110 Z2362 110),Z3557⟩,⟨(R u12 Z463 12),(R u32 Z1501 32),Z2636,Z3773⟩,⟨Z883,(R Z1761 u100 100),(R u120 Z2906 120),(R Z3917 u8 8)⟩,⟨Z1033,(R u101 Z2000 101),(R Z3262 u123 123),Z4045⟩⟩,⟨⟨(R u65 Z127 65),Z1305,(R u112 Z2409 112),Z3610⟩,⟨(R u12 Z515 12),(R Z1550 u96 96),(R u120 Z2691 120),Z3816⟩,⟨Z925,(R Z1815 u100 100),(R u121 Z2942 121),(R Z3960 u14 14)⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u57 Z2080 57),Z3322,Z4082⟩⟩,⟨⟨Z284,(R (R Z1364 u28 28) u59 59),(R u112 (R u110 Z2462 110) 112),Z3656⟩,⟨(R u12 Z567 12),(R u79 Z1598 79),(R Z2777 u56 56),Z3863⟩,⟨Z957,(R u101 Z1895 101),(R Z3104 u122 122),Z4003⟩,⟨(R u85 Z1111 85),Z2181,Z3432,Z4116⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4148,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1170 85),(R u112 Z2261 112),Z3514⟩,⟨(R u1 Z414 1),(R (R Z1446 u76 76) u96 96),(R Z2591 u122 122),Z3716⟩,⟨(R (R u79 Z773 79) u80 80),(R u36 Z1725 36),(R u120 Z2842 120),(R Z3900 u8 8)⟩,⟨(R (R Z1013 u28 28) u52 52),(R u37 Z1969 37),(R u110 Z3204 110),Z4029⟩⟩,⟨⟨(R u65 Z71 65),(R u57 Z1242 57),(R u112 (R u110 Z2368 110) 112),Z3566⟩,⟨(R u12 Z475 12),(R u32 Z1513 32),(R Z2644 u123 123),Z3778⟩,⟨Z898,(R u36 Z1771 36),(R u120 Z2910 120),(R Z3944 u14 14)⟩,⟨Z1041,(R u120 (R u112 Z2045 112) 120),(R u112 Z3293 112),Z4051⟩⟩,⟨⟨Z139,(R (R Z1314 u28 28) u58 58),(R u112 Z2414 112),Z3616⟩,⟨(R u12 Z522 12),(R u32 Z1557 32),(R u37 (R u21 Z2716 21) 37),Z3823⟩,⟨Z929,(R (R u36 Z1840 36) u44 44),Z3052,Z3984⟩,⟨(R u21 Z1080 21),(R u121 Z2102 121),Z3327,Z4088⟩⟩,⟨⟨Z288,Z1372,(R u112 (R u110 Z2475 110) 112),Z3663⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R u32 (R u16 Z1609 16) 32),(R u120 Z2793 120),Z3873⟩,⟨Z968,Z1905,(R u57 Z3112 57),Z4008⟩,⟨(R u21 Z1130 21),(R (R Z2193 u44 44) u59 59),Z3439,Z4121⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4127,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u21 Z1142 21),Z2207,Z3488⟩,⟨(R u79 Z334 79),(R Z1390 u123 123),(R u121 Z2516 121),Z3689⟩,⟨(R Z669 u69 69),(R u37 (R u1 Z1666 1) 37),Z2804,Z3879⟩,⟨Z980,(R u110 (R u101 Z1933 101) 110),(R u121 Z3143 121),Z4015⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4156,(R u1 Z44 1),(R u1 Z44 1)⟩,(R (R Z1205 u8 8) u56 56),(R u37 Z2291 37),Z3522⟩,⟨(R u65 Z441 65),(R u85 Z1484 85),Z2610,Z3724⟩,⟨(R u21 (R u1 Z842 1) 21),Z1732,Z2858,(R Z3907 u8 8)⟩,⟨Z1019,Z1983,(R (R Z3233 u59 59) u64 64),Z4036⟩⟩,⟨⟨(R u1 Z102 1),(R u121 Z1265 121),(R u110 Z2375 110),Z3574⟩,⟨Z502,Z1536,Z2677,Z3786⟩,⟨Z904,Z1785,(R u57 Z2926 57),(R Z3951 u14 14)⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u120 Z2053 120),(R u112 Z3302 112),Z4058⟩⟩,⟨⟨(R u12 Z155 12),(R Z1338 u122 122),Z2420,Z3632⟩,⟨(R u79 Z551 79),Z1571,(R u101 (R u85 Z2745 85) 101),Z3841⟩,⟨Z943,(R u37 Z1878 37),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),Z3992⟩,⟨(R u85 Z1104 85),(R (R (R Z2138 u44 44) u46 46) u58 58),Z3338,Z4097⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4132,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1156 85),(R Z2219 u123 123),Z3500⟩,⟨Z392,Z1422,Z2560,Z3696⟩,⟨(R u110 Z715 110),(R u101 (R u65 Z1692 65) 101),(R Z2829 u56 56),Z3883⟩,⟨Z985,(R u101 Z1938 101),Z3158,Z4020⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4160,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1220,(R u112 (R u110 Z2356 110) 112),Z3546⟩,⟨Z455,(R u85 Z1493 85),(R (R Z2618 u52 52) u59 59),Z3756⟩,⟨(R u85 (R u65 Z868 65) 85),Z1757,(R u120 Z2896 120),(R Z3913 u8 8)⟩,⟨Z1026,(R u101 Z1996 101),(R Z3258 u123 123),Z4042⟩⟩,⟨⟨(R u65 Z117 65),(R u121 Z1277 121),Z2399,Z3579⟩,⟨(R Z507 u76 76),Z1546,(R u120 Z2684 120),Z3792⟩,⟨Z922,Z1811,(R u121 Z2939 121),(R Z3956 u14 14)⟩,⟨(R u85 Z1066 85),(R u57 Z2070 57),Z3318,Z4063⟩⟩,⟨⟨Z179,Z1352,(R u79 Z2426 79),Z3652⟩,⟨(R u79 Z557 79),(R u79 Z1595 79),Z2771,Z3860⟩,⟨Z953,(R u101 Z1890 101),(R (R Z3100 u122 122) u123 123),Z3998⟩,⟨(R u85 Z1108 85),(R u110 Z2154 110),Z3401,Z4101⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4145,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1166 85),(R u112 Z2250 112),Z3508⟩,⟨(R Z404 u80 80),(R (R Z1441 u76 76) u96 96),(R (R Z2567 u52 52) u58 58),Z3712⟩,⟨(R u79 Z764 79),Z1712,(R u120 Z2839 120),(R (R Z3896 u8 8) u14 14)⟩,⟨Z992,(R u37 Z1959 37),(R (R (R Z3184 u46 46) u58 58) u64 64),Z4026⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4167,(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z1229 u96 96),(R u110 Z2365 110),Z3560⟩,⟨Z469,(R u32 Z1504 32),Z2639,Z3774⟩,⟨Z894,(R Z1762 u100 100),(R u120 Z2907 120),(R Z3941 u14 14)⟩,⟨Z1037,Z2009,(R Z3263 u123 123),Z4047⟩⟩,⟨⟨(R u65 Z128 65),(R (R Z1310 u28 28) u58 58),(R u112 Z2411 112),Z3613⟩,⟨(R u12 Z516 12),(R Z1552 u96 96),(R Z2697 u100 100),Z3817⟩,⟨Z926,(R u36 Z1819 36),(R u121 Z2943 121),Z3981⟩,⟨Z1076,(R u121 Z2093 121),Z3323,Z4083⟩⟩,⟨⟨Z285,(R (R Z1365 u28 28) u59 59),(R u112 Z2466 112),Z3658⟩,⟨(R u16 (R u12 Z570 12) 16),(R u79 Z1599 79),(R u120 Z2790 120),Z3864⟩,⟨Z959,(R u101 Z1896 101),Z3105,Z4004⟩,⟨(R u85 Z1112 85),Z2183,Z3433,Z4117⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4149,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1180,(R (R Z2273 u76 76) u100 100),Z3515⟩,⟨(R u1 Z417 1),Z1447,(R Z2592 u122 122),Z3718⟩,⟨(R (R u79 Z774 79) u80 80),(R u36 Z1726 36),Z2849,(R Z3901 u8 8)⟩,⟨(R (R Z1014 u28 28) u52 52),(R u37 Z1970 37),(R Z3206 u122 122),Z4031⟩⟩,⟨⟨Z88,(R u57 Z1245 57),(R u112 (R u110 Z2369 110) 112),Z3568⟩,⟨Z479,(R u32 Z1515 32),(R Z2645 u123 123),Z3780⟩,⟨Z899,(R u36 Z1773 36),(R u120 Z2911 120),(R Z3945 u14 14)⟩,⟨(R u21 Z1044 21),(R u112 Z2046 112),(R u120 Z3295 120),Z4052⟩⟩,⟨⟨Z141,Z1325,(R u112 (R u79 Z2415 79) 112),Z3617⟩,⟨Z528,(R u32 Z1558 32),(R u37 (R u21 Z2719 21) 37),Z3825⟩,⟨Z930,(R (R (R u36 Z1842 36) u44 44) u52 52),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z3985⟩,⟨(R u21 Z1081 21),(R u121 Z2106 121),Z3328,Z4090⟩⟩,⟨⟨Z289,Z1373,(R u112 (R Z2486 u80 80) 112),Z3665⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R u32 (R u16 Z1614 16) 32),(R u120 Z2794 120),Z3874⟩,⟨Z969,(R u37 Z1906 37),(R u57 Z3117 57),Z4011⟩,⟨(R u21 Z1131 21),(R (R Z2194 u44 44) u59 59),Z3441,Z4122⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4128,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 Z1143 21),Z2211,Z3491⟩,⟨(R u79 Z335 79),(R Z1391 u123 123),Z2537,Z3690⟩,⟨(R u110 Z704 110),(R u37 (R u1 Z1672 1) 37),Z2806,Z3880⟩,⟨Z981,(R u101 Z1934 101),(R u121 Z3144 121),Z4016⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4157,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1214,(R u110 (R u101 Z2307 101) 110),Z3524⟩,⟨(R u65 Z446 65),(R u85 Z1487 85),Z2613,Z3752⟩,⟨(R u21 (R u1 Z847 1) 21),Z1737,(R u120 Z2887 120),(R Z3908 u8 8)⟩,⟨Z1020,(R u101 Z1985 101),(R (R Z3234 u59 59) u64 64),Z4037⟩⟩,⟨⟨(R u1 Z103 1),(R u121 Z1268 121),(R u110 Z2380 110),Z3575⟩,⟨Z504,Z1543,(R u120 Z2678 120),Z3787⟩,⟨Z906,Z1791,(R u57 Z2927 57),(R Z3953 u14 14)⟩,⟨(R u85 Z1060 85),(R u120 (R u112 Z2057 112) 120),(R u120 (R u112 Z3304 112) 120),Z4059⟩⟩,⟨⟨(R u36 (R u12 Z156 12) 36),(R Z1339 u122 122),(R u79 Z2421 79),Z3639⟩,⟨Z554,(R Z1579 u15 15),(R u101 (R u85 Z2746 85) 101),Z3854⟩,⟨Z944,(R u37 Z1885 37),Z3097,Z3995⟩,⟨(R u85 Z1105 85),(R (R (R Z2140 u44 44) u46 46) u58 58),Z3339,Z4098⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4141,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1157 85),(R Z2220 u123 123),Z3501⟩,⟨(R Z400 u80 80),Z1424,(R (R Z2562 u52 52) u58 58),Z3707⟩,⟨(R u110 Z717 110),(R u101 (R u65 Z1698 65) 101),(R Z2830 u56 56),Z3884⟩,⟨Z988,(R u110 (R u101 Z1939 101) 110),(R (R (R Z3179 u46 46) u58 58) u64 64),Z4021⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4161,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u120 Z1221 120),(R u112 (R u110 Z2358 110) 112),Z3550⟩,⟨Z459,Z1496,(R (R Z2619 u52 52) u59 59),Z3757⟩,⟨(R u85 (R u65 Z873 65) 85),Z1758,(R u120 Z2903 120),(R Z3915 u8 8)⟩,⟨Z1028,(R u101 Z1997 101),(R Z3259 u123 123),Z4043⟩⟩,⟨⟨(R u65 Z118 65),(R u121 Z1280 121),(R (R Z2404 u15 15) u48 48),Z3591⟩,⟨(R Z509 u76 76),(R Z1547 u96 96),(R u120 Z2686 120),Z3810⟩,⟨Z923,(R Z1813 u100 100),(R u121 Z2940 121),(R Z3958 u14 14)⟩,⟨(R u85 Z1068 85),(R u57 Z2074 57),Z3319,Z4064⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z1355,(R u79 Z2427 79),Z3653⟩,⟨Z558,(R u79 Z1596 79),Z2772,Z3861⟩,⟨Z954,(R u101 Z1891 101),(R (R Z3101 u122 122) u123 123),Z4001⟩,⟨(R u85 Z1109 85),(R Z2167 u122 122),Z3427,Z4102⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4146,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1167 85),Z2252,Z3509⟩,⟨(R Z405 u80 80),(R (R Z1443 u76 76) u96 96),(R Z2588 u122 122),Z3713⟩,⟨(R u79 Z767 79),(R u36 Z1723 36),(R u120 Z2840 120),(R Z3898 u8 8)⟩,⟨(R Z1010 u28 28),(R u37 Z1960 37),(R u110 Z3194 110),Z4027⟩⟩,⟨⟨(R u65 Z69 65),Z1235,(R u112 (R u110 Z2366 110) 112),Z3563⟩,⟨(R u12 Z473 12),Z1507,(R Z2641 u123 123),Z3775⟩,⟨Z896,Z1765,(R u120 Z2908 120),(R Z3942 u14 14)⟩,⟨Z1038,Z2011,Z3291,Z4048⟩⟩,⟨⟨(R u65 Z129 65),(R (R Z1311 u28 28) u58 58),(R u112 (R u79 Z2412 79) 112),Z3614⟩,⟨(R u12 Z520 12),Z1553,Z2700,Z3820⟩,⟨Z927,(R u36 Z1822 36),(R u121 Z2944 121),Z3982⟩,⟨(R u21 Z1077 21),(R u121 Z2096 121),Z3325,Z4084⟩⟩,⟨⟨Z286,(R (R Z1366 u28 28) u59 59),(R u112 (R u110 Z2472 110) 112),Z3660⟩,⟨(R u16 (R u12 Z576 12) 16),(R Z1601 u96 96),(R u120 Z2791 120),Z3866⟩,⟨Z962,(R u101 Z1898 101),(R u57 Z3106 57),Z4006⟩,⟨Z1128,Z2188,Z3436,Z4118⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4151,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1182,Z2276,Z3517⟩,⟨Z429,Z1470,(R Z2593 u122 122),Z3719⟩,⟨(R (R u79 Z775 79) u80 80),(R u36 Z1727 36),Z2850,(R Z3902 u8 8)⟩,⟨(R (R Z1015 u28 28) u52 52),(R u37 Z1971 37),Z3211,Z4032⟩⟩,⟨⟨(R u1 Z90 1),(R u57 Z1248 57),(R u112 (R u110 Z2370 110) 112),Z3569⟩,⟨Z491,Z1518,(R Z2646 u123 123),Z3782⟩,⟨Z901,(R u36 Z1774 36),(R u57 Z2923 57),(R Z3947 u14 14)⟩,⟨(R u21 Z1046 21),(R u120 Z2047 120),(R u112 Z3296 112),Z4054⟩⟩,⟨⟨(R u12 Z149 12),Z1328,(R u112 Z2416 112),Z3618⟩,⟨Z532,(R u32 Z1560 32),(R u37 (R u21 Z2720 21) 37),Z3830⟩,⟨Z932,(R (R (R u36 Z1843 36) u44 44) u52 52),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),Z3986⟩,⟨(R u21 Z1083 21),(R u121 Z2109 121),Z3331,Z4092⟩⟩,⟨⟨Z293,Z1375,Z2488,Z3668⟩,⟨(R u79 Z645 79),(R u32 (R u16 Z1620 16) 32),(R u120 Z2795 120),Z3875⟩,⟨Z970,(R u37 Z1908 37),(R u57 Z3118 57),Z4012⟩,⟨(R u21 Z1133 21),(R (R Z2195 u44 44) u59 59),Z3443,Z4123⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
