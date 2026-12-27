import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1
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
private def s2749055 : Store4 := (node (node (node (node (node (lf 57349) (lf 26391030824968) (lf 123159866671256) (lf 3195173)) (node (lf 13758472325) (lf 522450545680990244) (lf 141302345441489) (lf 131953475846196)) (node (lf 10268893331) (lf 17114325175) (lf 140203907735759) (lf 10268893331)) (node (lf 999887088542466190) (lf 8781650092566125265038) (lf 16443416757) (lf 999887088542466190))) (node (node (lf 10000375941) (lf 15906250925) (lf 139103053766869) (lf 3318163)) (node (lf 7674638256168252850316) (lf 34638307581975) (lf 128108474179749) (lf 1736788)) (node (lf 7896026202252887867526) (lf 125908377247941) (lf 132507192074417) (lf 7896026202252887867526)) (node (lf 15100813457) (lf 1080987069898670224) (lf 8389558332) (lf 15100813457))) (node (node (lf 11208351879) (lf 16040452239) (lf 192420978090070) (lf 131951059927056)) (node (lf 46732801155093) (lf 9076653868811560468630) (lf 131407143297191) (lf 139653010145376)) (node (lf 7969822186296669536392) (lf 126457663250566) (lf 2023669) (lf 7969822186296669536392)) (node (lf 125905424130181) (lf 522464291522641940) (lf 141304358985967) (lf 125905424130181))) (node (node (lf 79790579942186610048679940) (lf 1080961228892078224) (lf 14967038159) (lf 100066832859176)) (node (lf 117110136316053) (lf 8389107765) (lf 132507057823949) (lf 117110136316053)) (node (lf 990879889287708812) (lf 15906513101) (lf 2007157) (lf 990879889287708812)) (node (lf 127005875314855) (lf 119311441748119) (lf 141304291786976) (lf 127005875314855)))) (node (node (node (lf 1204359) (lf 128105521160329) (lf 16846151899) (lf 3162407)) (node (lf 96216999387271) (lf 103916265447589) (lf 9445746397716005191840) (lf 117659958689846)) (node (lf 12282175639) (lf 4228259873) (lf 140203773452463) (lf 12282175639)) (node (lf 999903581216882830) (lf 7583965201) (lf 16577781975) (lf 999903581216882830))) (node (node (lf 13221666949) (lf 12684992653) (lf 139103322218709) (lf 3187075)) (node (lf 3422724115) (lf 34088551759894) (lf 8707908163813707907236) (lf 123159664394326)) (node (lf 18143619768329) (lf 116561924366468) (lf 132507057660081) (lf 18143619768329)) (node (lf 123705863905425) (lf 5704933395) (lf 139105067180221) (lf 123705863905425))) (node (node (lf 13356032135) (lf 7583703081) (lf 140202833862875) (lf 98966247473176)) (node (lf 10182981059645083369476) (lf 101716973658265) (lf 9076843046387410583718) (lf 138553766936676)) (node (lf 1532059) (lf 5436399625) (lf 2007219) (lf 1532059)) (node (lf 810742502202318980) (lf 8117540287063797563540) (lf 140203773386943) (lf 810742502202318980))) (node (node (lf 84122371432581) (lf 3691405331) (lf 1843297) (lf 125355600674856)) (node (lf 117110136283269) (lf 12685058221) (lf 132507057627309) (lf 117110136283269)) (node (lf 990895282853150860) (lf 15906611405) (lf 958517) (lf 990895282853150860)) (node (lf 127005338427527) (lf 8191327264458147414166) (lf 3195139) (lf 127005338427527)))) (node (node (node (lf 2483101701) (lf 8560118005452542083208) (lf 9224371956933029675162) (lf 3309875)) (node (lf 11745222791) (lf 6936804533563976614036) (lf 15504023779) (lf 1490998)) (node (lf 118209782161559) (lf 4161142816) (lf 1144046262788145326) (lf 118209782161559)) (node (lf 6509830169) (lf 123709085573265) (lf 16980599003) (lf 6509830169))) (node (node (lf 2617319431) (lf 11879702695) (lf 16980386013) (lf 98965710602256)) (node (lf 14161240211) (lf 101717107859607) (lf 1892455) (lf 131955757547606)) (node (lf 17593863946248) (lf 5839052807) (lf 9445818464107210014896) (lf 17593863946248)) (node (lf 55528894275589) (lf 14295916691) (lf 9445872513900345000124) (lf 55528894275589))) (node (node (lf 22541666164743) (lf 132503030849705) (lf 15101321431) (lf 123155503644696)) (node (lf 12147925139) (lf 12819341499) (lf 128108608659625) (lf 138553901154406)) (node (lf 10403094669) (lf 5369282568) (lf 2023603) (lf 10403094669)) (node (lf 56628540153895) (lf 9003002018649834291348) (lf 9445881521099197104318) (lf 56628540153895))) (node (node (lf 756688309946753158) (lf 12148170899) (lf 53332622934096) (lf 138549740404776)) (node (lf 30238247673863) (lf 1564735) (lf 139104127393965) (lf 30238247673863)) (node (lf 10403111055) (lf 14966989007) (lf 7852564565) (lf 10403111055)) (node (lf 1035927981531652230) (lf 9076798001593970114710) (lf 3350935) (lf 1035927981531652230)))) (node (node (node (lf 4630814725) (lf 1532079) (lf 191323345494100) (lf 3293521)) (node (lf 2951695242168969035784) (lf 9002857884217955877012) (lf 7785455652) (lf 117661971955796)) (node (lf 12282159239) (lf 5704818693) (lf 7583957040) (lf 12282159239)) (node (lf 1319057) (lf 132505178579089) (lf 16846119099) (lf 1319057))) (node (node (lf 4765048839) (lf 11745419407) (lf 16980353229) (lf 123154966773776)) (node (lf 46730922074131) (lf 9076653869361651925158) (lf 6912786470) (lf 126458870415456)) (node (lf 119309428072601) (lf 118211393151111) (lf 9445818463007429755056) (lf 119309428072601)) (node (lf 95119098552453) (lf 1744981) (lf 2089087) (lf 95119098552453))) (node (node (lf 22541666230281) (lf 132503030833297) (lf 140202699612375) (lf 131951596797976)) (node (lf 12147957909) (lf 12550824091) (lf 128108541542568) (lf 2080894)) (node (lf 14832328845) (lf 1794255) (lf 1859795) (lf 14832328845)) (node (lf 1324114369164140550) (lf 51682885648454) (lf 141304359002337) (lf 1324114369164140550))) (node (node (lf 95117487743109) (lf 33538661834789) (lf 123710025179345) (lf 123157382692916)) (node (lf 47832446984199) (lf 140200551866551) (lf 1135037413527748780) (lf 47832446984199)) (node (lf 14966546575) (lf 16040714439) (lf 16980549845) (lf 14966546575)) (node (lf 26940786647049) (lf 123709622493337) (lf 3326229) (lf 26940786647049))))) (node (node (node (node (lf 141838207991812) (lf 101716705222823) (lf 14832853203) (lf 3260709)) (node (lf 13758734477) (lf 522450545680990228) (lf 141302345441441) (lf 138550545711156)) (node (lf 100615582834835) (lf 17114325167) (lf 140203907735727) (lf 100615582834835)) (node (lf 999903581619568790) (lf 1712209) (lf 17114783975) (lf 999903581619568790))) (node (node (lf 11074117765) (lf 12684992677) (lf 14832853205) (lf 3342687)) (node (lf 7674638256168252850312) (lf 34088551858214) (lf 130307497435301) (lf 131955623329876)) (node (lf 1253401) (lf 117111747289221) (lf 141303419363537) (lf 1253401)) (node (lf 10805780625) (lf 1080987069898653840) (lf 68727262117948) (lf 10805780625))) (node (node (lf 13355835527) (lf 8781505959783715618958) (lf 192422991364191) (lf 138548129792016)) (node (lf 46732801122309) (lf 101717107974313) (lf 9076870068535266394310) (lf 126459138850916)) (node (lf 7969822190145161576584) (lf 126458200121478) (lf 2056437) (lf 7969822190145161576584)) (node (lf 99517413499013) (lf 522468140014665748) (lf 141304358756543) (lf 99517413499013))) (node (node (lf 84122371432583) (lf 1466419) (lf 17114587351) (lf 116559507521576)) (node (lf 12147925125) (lf 12685107381) (lf 132507057823917) (lf 12147925125)) (node (lf 990895282853200020) (lf 14832738501) (lf 1024117) (lf 990895282853200020)) (node (lf 127004935774343) (lf 119311441649815) (lf 141304157569248) (lf 127004935774343)))) (node (node (node (lf 9798992004) (lf 6789194545579406164104) (lf 14967070875) (lf 3211559)) (node (lf 113809185431687) (lf 103916265447573) (lf 9445746397716005126304) (lf 123157516910646)) (node (lf 14429659287) (lf 4094042145) (lf 131407143362735) (lf 14429659287)) (node (lf 1318945) (lf 62128917192721) (lf 16577781943) (lf 1318945))) (node (node (lf 13221798021) (lf 15906349229) (lf 15101305045) (lf 3219847)) (node (lf 10134659219) (lf 101717107957927) (lf 9003056068993060733092) (lf 125358687682646)) (node (lf 18143619751945) (lf 125358017388676) (lf 141303419314385) (lf 18143619751945)) (node (lf 1351717) (lf 5839151123) (lf 141304224653501) (lf 1351717))) (node (node (lf 7305658333200028598407) (lf 62125695639569) (lf 15101321435) (lf 100065759117336)) (node (lf 10268876947) (lf 101717040857256) (lf 9076870068535266164902) (lf 139653278580836)) (node (lf 1794203) (lf 5436383241) (lf 2056439) (lf 1794203)) (node (lf 1026915284316102788) (lf 9003002018649834406036) (lf 9445881521099734106334) (lf 1026915284316102788))) (node (node (lf 92918464454789) (lf 1378131176279400466) (lf 53332690051153) (lf 126455112319016)) (node (lf 1237015) (lf 139100905971885) (lf 139104127590605) (lf 1237015)) (node (lf 12819112091) (lf 15906480269) (lf 8389566565) (lf 12819112091)) (node (lf 127005875298439) (lf 9076798002144061571222) (lf 3260675) (lf 127005875298439)))) (node (node (node (lf 4630585349) (lf 8560118009301034123400) (lf 1810525) (lf 3277119)) (node (lf 13892706439) (lf 9002857885867424759972) (lf 15436906723) (lf 131953610063926)) (node (lf 12282159251) (lf 4026925088) (lf 1974385) (lf 12282159251)) (node (lf 6509830161) (lf 132505178595473) (lf 16980598971) (lf 6509830161))) (node (node (lf 4764803079) (lf 12819243183) (lf 139103053717709) (lf 100065222246416)) (node (lf 7748434236364146507923) (lf 105015642742935) (lf 843846) (lf 138552827412566)) (node (lf 17593863929864) (lf 6912794631) (lf 8892402629997261095088) (lf 17593863929864)) (node (lf 1315106069458231300) (lf 14698602707) (lf 9445872513899808129212) (lf 1315106069458231300))) (node (node (lf 1677795335) (lf 132503030849681) (lf 140202833862863) (lf 125354526933016)) (node (lf 14295408787) (lf 16845873339) (lf 132506789404841) (lf 139653412798566)) (node (lf 12684845205) (lf 5369266184) (lf 2056419) (lf 12684845205)) (node (lf 56628540137479) (lf 1761367) (lf 9445881518900173848766) (lf 56628540137479))) (node (node (lf 756688309946753156) (lf 12550856883) (lf 53332622934048) (lf 139649252048936)) (node (lf 47830433718279) (lf 8523341879) (lf 1135039063399366828) (lf 47830433718279)) (node (lf 12819062935) (lf 16040730831) (lf 7852564533) (lf 12819062935)) (node (lf 1384489) (lf 123709622509781) (lf 3211529) (lf 1384489)))) (node (node (node (lf 10000343173) (lf 12483674284) (lf 123709890978005) (lf 3195229)) (node (lf 6493974569610265067656) (lf 9002857885867424645268) (lf 63778452963364) (lf 123159530176596)) (node (lf 14429642887) (lf 6778560517) (lf 7583957040) (lf 14429642887)) (node (lf 1843361) (lf 132506252353681) (lf 1144052860663316666) (lf 1843361))) (node (node (lf 10134560903) (lf 16040452263) (lf 9298167940976811344076) (lf 125353990062096)) (node (lf 46732801122323) (lf 9076653869361651925142) (lf 131407277777095) (lf 1835104)) (node (lf 6789122479188201341064) (lf 127007486173319) (lf 958515) (lf 6789122479188201341064)) (node (lf 125905692598437) (lf 51132995510293) (lf 1040478) (lf 125905692598437))) (node (node (lf 1677860873) (lf 132503030800529) (lf 14967070935) (lf 138548666662936)) (node (lf 14295441557) (lf 16845856923) (lf 131957033582760) (lf 138554572243056)) (node (lf 14832607387) (lf 14631420108) (lf 1859763) (lf 14832607387)) (node (lf 100617059377319) (lf 51682885648406) (lf 141304358904033) (lf 100617059377319))) (node (node (lf 11611021453) (lf 33538661834773) (lf 141302345490649) (lf 125356405981236)) (node (lf 10256632912558071889926) (lf 17114325179) (lf 140203907735783) (lf 10256632912558071889926)) (node (lf 14966841499) (lf 13893165199) (lf 16980549813) (lf 14966841499)) (node (lf 26391030841380) (lf 123159866687700) (lf 3277079) (lf 26391030841380))))) (node (node (node (node (lf 1106053) (lf 128105521160359) (lf 16846135515) (lf 3309861)) (node (lf 918828891648401540) (lf 522446697188851732) (lf 9445746397716005191888) (lf 139650057355316)) (node (lf 118207768879251) (lf 4228358193) (lf 132507191861423) (lf 118207768879251)) (node (lf 999903581619568782) (lf 7584096337) (lf 17114783959) (lf 999903581619568782))) (node (node (lf 13221601413) (lf 11611185293) (lf 16980353243) (lf 3285391)) (node (lf 7674638256168252833928) (lf 34088551858198) (lf 9003074085041039229124) (lf 138552693194836)) (node (lf 18143619768341) (lf 125907840311429) (lf 132507191877809) (lf 18143619768341)) (node (lf 15100813465) (lf 1728595) (lf 141304224768189) (lf 15100813465))) (node (node (lf 11208417415) (lf 1450033) (lf 192422991355990) (lf 139647641436176)) (node (lf 10182836929063844724740) (lf 101717107974297) (lf 9076870068535266394278) (lf 1867876)) (node (lf 7969822190145161560200) (lf 5436399685) (lf 2007267) (lf 7969822190145161560200)) (node (lf 125906229502117) (lf 117112149942421) (lf 140204578824415) (lf 125906229502117))) (node (node (lf 92918464454791) (lf 3691421747) (lf 17114587343) (lf 117659019165736)) (node (lf 14295408773) (lf 139100906021045) (lf 139104396091597) (lf 14295408773)) (node (lf 990895282853200012) (lf 15906480325) (lf 958565) (lf 990895282853200012)) (node (lf 100617059360903) (lf 122609976533143) (lf 3162371) (lf 100617059360903)))) (node (node (node (lf 1089541) (lf 8560118009301034123428) (lf 14698569883) (lf 3309863)) (node (lf 11745239183) (lf 101716973625493) (lf 9445746397715736690848) (lf 125356540198966)) (node (lf 100615582834823) (lf 4161241136) (lf 140203773255855) (lf 100615582834823)) (node (lf 2214797329) (lf 1513271053890756624) (lf 16577650871) (lf 2214797329))) (node (node (lf 7231862348606289805445) (lf 15906218125) (lf 139103322218701) (lf 83572547584016)) (node (lf 14161191059) (lf 105015777091751) (lf 9003074083391570215076) (lf 126458199326806)) (node (lf 17593863946260) (lf 1630279) (lf 141303419314353) (lf 17593863946260)) (node (lf 55528894308389) (lf 14430150867) (lf 9445872513900345131228) (lf 55528894308389))) (node (node (lf 1122313) (lf 7583703057) (lf 123710025162959) (lf 116558433779736)) (node (lf 99516071190675) (lf 101717040758936) (lf 9076870067985174806694) (lf 1884262)) (node (lf 12550627475) (lf 5369282628) (lf 2023651) (lf 12550627475)) (node (lf 1026919682631049348) (lf 9002984002601856041108) (lf 9445881521099734106302) (lf 1026919682631049348))) (node (node (lf 92919001325701) (lf 12282405043) (lf 53332690051105) (lf 1376296)) (node (lf 30238247673875) (lf 16980091061) (lf 139104127590573) (lf 30238247673875)) (node (lf 12819112087) (lf 8707854109071898083468) (lf 8389566549) (lf 12819112087)) (node (lf 819750800968704134) (lf 9076770979996205891734) (lf 3293443) (lf 819750800968704134)))) (node (node (node (lf 2483200005) (lf 8560118009301034107016) (lf 68725987057749) (lf 3350935)) (node (lf 13892968591) (lf 9002857885867424759956) (lf 1876069) (lf 138550679928886)) (node (lf 14429642899) (lf 1613893) (lf 925776) (lf 14429642899)) (node (lf 1297089471455625232) (lf 132506252353741) (lf 17114816731) (lf 1297089471455625232))) (node (node (lf 2617434119) (lf 16040468655) (lf 14832804045) (lf 116557896908816)) (node (lf 1220629) (lf 135802505322663) (lf 843814) (lf 139652339056726)) (node (lf 119307280507017) (lf 56630687883271) (lf 9445818464107209818288) (lf 119307280507017)) (node (lf 1315106070263537668) (lf 14430134419) (lf 9335178535360133824700) (lf 1315106070263537668))) (node (node (lf 22541666164741) (lf 97318390276241) (lf 15101321423) (lf 126454038577176)) (node (lf 117110136283283) (lf 12819325083) (lf 132506789388457) (lf 1966192)) (node (lf 14832328853) (lf 1695949) (lf 2056403) (lf 14832328853)) (node (lf 1324087979945549830) (lf 52232641470487) (lf 9408965512754617893054) (lf 1324087979945549830))) (node (node (lf 1155085) (lf 12282388627) (lf 53332622835744) (lf 100067638165556)) (node (lf 47832447000599) (lf 174830805049398) (lf 1080994217999302828) (lf 47832447000599)) (node (lf 14966546583) (lf 14027448463) (lf 7852433461) (lf 14966546583)) (node (lf 26940786663461) (lf 119311441764505) (lf 3178773) (lf 26940786663461)))) (node (node (node (lf 11074084997) (lf 11879686309) (lf 139103322218715) (lf 3342685)) (node (lf 7674566190327676371080) (lf 1499191) (lf 63778452963364) (lf 125358553464916)) (node (lf 14429905047) (lf 55531042021381) (lf 141303419363565) (lf 14429905047)) (node (lf 10805780625) (lf 1080987069898670284) (lf 2072701) (lf 10805780625))) (node (node (lf 11208302727) (lf 12819226767) (lf 1826911) (lf 126453501706256)) (node (lf 29138736029701) (lf 9076626847213796245654) (lf 131407277777063) (lf 131956428636256)) (node (lf 7969714099905612644488) (lf 127008023044231) (lf 679987) (lf 7969714099905612644488)) (node (lf 99517145063557) (lf 522468140014780484) (lf 1040446) (lf 99517145063557))) (node (node (lf 2751602697) (lf 1080961229026328744) (lf 17114587355) (lf 139648178307096)) (node (lf 99516071190661) (lf 9224227824150620029082) (lf 131957033566376) (lf 139654083887216)) (node (lf 14832607393) (lf 14027432133) (lf 1728691) (lf 14832607393)) (node (lf 127005338443943) (lf 47834259308566) (lf 141304224686305) (lf 127005338443943))) (node (node (lf 13758505101) (lf 29140480991253) (lf 123710025179297) (lf 126455917625396)) (node (lf 10256777027746147745798) (lf 12819292335) (lf 132507192058063) (lf 10256777027746147745798)) (node (lf 12819030159) (lf 16040845519) (lf 16443547861) (lf 12819030159)) (node (lf 22542538801160) (lf 119311374647448) (lf 3244321) (lf 22542538801160))))) (node (node (node (node (lf 1204357) (lf 128105521225897) (lf 14967070931) (lf 3326245)) (node (lf 9731956871) (lf 522450545680875540) (lf 8302034753247350751392) (lf 116560447045686)) (node (lf 10268893319) (lf 4228358177) (lf 140203773452495) (lf 10268893319)) (node (lf 999903581619536014) (lf 6510223377) (lf 17114783927) (lf 999903581619536014))) (node (node (lf 11074183301) (lf 15906218149) (lf 123709890928845) (lf 3252619)) (node (lf 1543675923) (lf 30239925518358) (lf 9003074085041039229092) (lf 139652204838996)) (node (lf 13745439023113) (lf 125908377182341) (lf 132507057856721) (lf 13745439023113)) (node (lf 15100813457) (lf 5839167571) (lf 139105067180253) (lf 15100813457))) (node (node (lf 13355901063) (lf 3288670225) (lf 123710025195735) (lf 92369177608216)) (node (lf 10182981044251920580612) (lf 101717107875993) (lf 8781695141208057757862) (lf 131956697071716)) (node (lf 1269907) (lf 4765294601) (lf 2007251) (lf 1269907)) (node (lf 125906229436549) (lf 9003002018649834406084) (lf 140204578824383) (lf 125906229436549))) (node (node (lf 92919001325703) (lf 3557187603) (lf 9371954918371161194702) (lf 123156577386536)) (node (lf 14295670933) (lf 16980091067) (lf 139104396091565) (lf 14295670933)) (node (lf 990895282450497676) (lf 13758931085) (lf 958549) (lf 990895282450497676)) (node (lf 127005875364007) (lf 9076798002144061571270) (lf 3187075) (lf 127005875364007)))) (node (node (node (lf 1409359877) (lf 8560081976655523119240) (lf 16846119067) (lf 3277107)) (node (lf 13892722831) (lf 103915996881045) (lf 9445746396616225063072) (lf 126456051843126)) (node (lf 118207768879239) (lf 4161241120) (lf 1080995317645164718) (lf 118207768879239)) (node (lf 53328528744465) (lf 132506252353743) (lf 17114833147) (lf 53328528744465))) (node (node (lf 1543577607) (lf 8707709976289488437388) (lf 15101305037) (lf 92368640737296)) (node (lf 14161207443) (lf 105015777091735) (lf 9003074085041038983332) (lf 1753174)) (node (lf 13745371906056) (lf 6912925767) (lf 9445818464107210014928) (lf 13745371906056)) (node (lf 55528088969221) (lf 14698586323) (lf 9445872513900345131196) (lf 55528088969221))) (node (node (lf 1140924423) (lf 97318524493969) (lf 140202833862871) (lf 117657945423896)) (node (lf 117108257235091) (lf 101716906541208) (lf 132506789404901) (lf 131956831289446)) (node (lf 12684894363) (lf 4698177544) (lf 2023635) (lf 12684894363)) (node (lf 1368103) (lf 9003002017000365523092) (lf 9445881521099733975230) (lf 1368103))) (node (node (lf 92919001391241) (lf 12550840499) (lf 53332689952801) (lf 131952670539816)) (node (lf 47830433718291) (lf 16980091053) (lf 130307497500845) (lf 47830433718291)) (node (lf 14966595735) (lf 14027448519) (lf 8389566517) (lf 14966595735)) (node (lf 1035923583082487942) (lf 9076798002144061472918) (lf 3326211) (lf 1035923583082487942)))) (node (node (node (lf 4630683653) (lf 1433773) (lf 191323345518685) (lf 3342661)) (node (lf 927837190414786694) (lf 9002839869819446395028) (lf 7785455684) (lf 139650191573046)) (node (lf 118209782145171) (lf 6778691653) (lf 925744) (lf 118209782145171)) (node (lf 1319065) (lf 123709085556881) (lf 17114816699) (lf 1319065))) (node (node (lf 4764917767) (lf 12819226791) (lf 16980353237) (lf 117657408552976)) (node (lf 29138736029715) (lf 7010591510958326464662) (lf 6912786470) (lf 125359358771296)) (node (lf 119309428007061) (lf 127008023109831) (lf 9445818464106941382832) (lf 119309428007061)) (node (lf 99517413531813) (lf 981902380739747986) (lf 9445872510601273245884) (lf 99517413531813))) (node (node (lf 1677795333) (lf 132503030833321) (lf 17114603743) (lf 1245208)) (node (lf 10268876933) (lf 16845889723) (lf 131957033582820) (lf 2064508)) (node (lf 12684845197) (lf 1794253) (lf 2056371) (lf 12684845197)) (node (lf 1324114368224616454) (lf 52232641372183) (lf 141304359002353) (lf 1324114368224616454))) (node (node (lf 9731940485) (lf 1482805) (lf 53332488618016) (lf 116560312827956)) (node (lf 47832446984211) (lf 12819325111) (lf 1135039063399170220) (lf 47832446984211)) (node (lf 12819062927) (lf 14966972615) (lf 16980549861) (lf 12819062927)) (node (lf 22542605918217) (lf 123709622509721) (lf 3227925) (lf 22542605918217)))) (node (node (node (lf 13221568645) (lf 12685025453) (lf 15101305051) (lf 3211615)) (node (lf 7674638247921714299016) (lf 30239992635415) (lf 130307766132933) (lf 126458065109076)) (node (lf 118209782145159) (lf 1459221260487139332) (lf 132507192107217) (lf 118209782145159)) (node (lf 15100813465) (lf 1080978823360118928) (lf 8389558364) (lf 15100813465))) (node (node (lf 13355786375) (lf 16040583343) (lf 69825498701911) (lf 1179664)) (node (lf 46730922074117) (lf 9076653869361651826838) (lf 128108608413863) (lf 138553498501216)) (node (lf 7969822190145161576596) (lf 117661570228358) (lf 7785300018) (lf 7969822190145161576596)) (node (lf 125906229469349) (lf 522468140014780436) (lf 8523595838) (lf 125906229469349))) (node (node (lf 2751668233) (lf 1080961229026295952) (lf 140202699579599) (lf 98967321215016)) (node (lf 117108257235077) (lf 1548349) (lf 139104396091621) (lf 139654889193596)) (node (lf 846764701211852940) (lf 14832771277) (lf 9224480056518695862450) (lf 846764701211852940)) (node (lf 100616656707719) (lf 51682885550102) (lf 141304291885296) (lf 100616656707719))) (node (node (lf 11610988677) (lf 270245118056103956) (lf 141302345474265) (lf 1474612)) (node (lf 10256777044238822162438) (lf 140200551833775) (lf 132507192058031) (lf 10256777044238822162438)) (node (lf 855771900466610318) (lf 16040714383) (lf 16443547829) (lf 855771900466610318)) (node (lf 26391030841352) (lf 123159866687640) (lf 3178789) (lf 26391030841352))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xafa370c32f07b1 0xa6a15bc2b70aa2 0xba4148c2910a92 0xaea14dc0e30386) (w 0x6f414842bf84da 0xe9c1ed46e381c6 0x16dc2a185b28dcb 0x15d406082828b67)) (q (w 0xcbc1ef45b784ca 0x12a42a284ae8dcf 0x12be12080968953 0x1ba62a8855b0989) (w 0x13d2375c0f50259 0xd9414c81bf036e 0x172a376c55d078a 0xcaa377c54f0aaa))) (q (q (w 0xf1c1e584df0052 0xebc2bc85910b5a 0x1154225835a8de3 0x1bd629e83da8de7) (w 0xf261e885470791 0x16b41e8c5550795 0x99415246f78af2 0x15e42c785ac8df3)) (q (w 0x1bf61d383be8df7 0x42c37fc58507d5 0x51c068815e8e03 0x1c16083800a8e07) (w 0x153c1f747078202 0x3841e543e987d2 0x19a426f86fa87df 0x198c33786730ce2)))) (q (q (q (w 0x19c62c785b08cd3 0x86a384c19f0279 0xc0415b470b8606 0x161c18082ba8e1b) (w 0x1c4613282848e1f 0xf0a389c45107d5 0x163c2d743c38ace 0xfbe2c083ee8e2b)) (q (w 0x19c238bc2f30b7d 0x65c0bf47198bb2 0x1c762a882948e37 0x60238fc5690e21) (w 0xdac2da4721832e 0x1c9617883108e47 0x9fe143853b04fd 0x19da143c4df0b65))) (q (q (w 0x86a29dc57b0af2 0x77c15e47278a06 0x1cae13882948e53 0xaea396c3ad0795) (w 0x77c15b472f8b0e 0xbb42bd85b08e63 0x1c0623187008e67 0x1cd606c80db0ced)) (q (w 0x1cde21b85790795 0x1ce632f82c70ce9 0x1ce416482c50cc1 0x1cee10e821a8e73) (w 0x1cf633682c70d21 0x10e439fc4e50b65 0x1d0e0a3800a8e83 0x9d43a2c1470165))))) (q (q (q (q (w 0xa523a4c0d30e8f 0x76c15b474b85da 0x39c136874a8e9b 0xbe410d474f8af2) (w 0x153c2ae82bc8ea3 0x1d562c884108ea7 0xaf23abc42d0909 0x115c24647598b0e)) (q (w 0x10c4399475b833e 0x1d7e2a485ac8ebb 0x1d8627382570a71 0x1d2a3b1c58d0579) (w 0xa8a3a5c26d0af6 0x934189476585e6 0x102e20584668ecf 0x1da60c3817f06ee))) (q (q (w 0x1c5a2ccc5990abd 0x163c2e5476b887e 0x1dbe02e862c8edb 0x1294255822709ed) (w 0xb94175821a8ee3 0x52c21284108ee7 0x1dde27584a68eeb 0x86a3bcc2650545)) (q (w 0xdb23bdc2e705de 0x17ba3bec4f10052 0x9c405945ef8be2 0xbdc111821a8be3) (w 0x9b415f8297052a 0x1e06139855e8eff 0x7ea395c0d10e55 0x9cc10d4783835a)))) (q (q (q (w 0x1e1e071874a8f0b 0x126a3c4c5910abd 0xe1423b478b835a 0x14dc110852e8f1b) (w 0x1e4629784f90f1f 0x4c23c9c5970435 0x1e5e15d879581d6 0x168a3ccc38308ed)) (q (w 0x5240c1456d8ada 0x16661d985988f37 0x15b23cec05f069d 0x3ac096479f85c2) (w 0x1e8e18b868c8f43 0xaea3d2c3830a65 0xa4a3d3c1e70f0a 0xb5c2af47a984da))) (q (q (w 0x79c10d87a704e6 0x1eb60ee821a8f57 0x1c423d7c2f10b79 0x7143d447118182) (w 0x1ece1c384768f63 0x1ed617482e30435 0x11743dbc14b0821 0x13bc25347b98b2a)) (q (w 0x1ef612487828f77 0x129a3dfc2230529 0xc541e047c189da 0x179c2f280028f87) (w 0x179e07881308bcb 0x17323e2c14b06b5 0x99415347c78b1e 0x1f2e19384aa8f93)))))) (q (q (q (q (q (w 0x167a0a7c14f0311 0xc042ea47cd8ad6 0x1f4605e81328f9f 0x2823e9c14702c5) (w 0x1dc3a147d580f6 0x2823ebc16902c6 0xc9c1e447d984b2 0x199421f86728fb7)) (q (w 0xec413a855e8fbb 0x1f8606987448fbf 0x17523a4c3b10e91 0x1f41ce47e385f6) (w 0x1f960d1809b0146 0x2723f3c263052d 0x1bc05147e980d2 0x1fb621b83ca8fd7))) (q (q (w 0xfaa3f7c14b02c5 0xb642af47f1875a 0x1dc3f442d985b6 0x7b417c85d485b7) (w 0x1f8a17cc2190b2e 0x8e404b47e38b2e 0x1fce07583dc8fd3 0x1faa3fac2470625)) (q (w 0xdec3e247eb84b6 0x1fde37981870306 0xf323fcc3150791 0xd8429847fb875a) (w 0x17c0ff47fd8a6e 0x200604a81848fff 0x5a2401c08d0145 0x142410d480580f6)))) (q (q (q (w 0x202622683e6900f 0x202e1d9844707cd 0x163408b83b507d9 0x203e22b85ce901b) (w 0x204602380490579 0x1312409c3790a21 0x114424648158922 0xe3c226848c902f)) (q (w 0x206e19684cc9033 0x4fa40ec2f10b7d 0x90a40fc1430036 0x79c15c4821811a) (w 0x209619784b69047 0x104c413c5630b45 0x20ae21885b09053 0x1fc2416c14905b9))) (q (q (w 0x74148482f87e6 0x5240b148318036 0x158c2b386a49067 0x20de26f85ae906b) (w 0x1cea41cc32f07b9 0xfc264473b8466 0x20f607083cc9077 0x160c26685530b99)) (q (w 0x16041d6883c907f 0x17be2f78002907b 0xd4a420c44f07d1 0xe2428d484380ba) (w 0x211e01e82bc908b 0x61a424c1eb0579 0xbfc3a8484b811a 0x15fc0e382968ea3))))) (q (q (q (q (w 0x213e11d82b8909b 0x9b415f82370579 0x214e2c582be90a3 0x1bfa3dfc7bf052d) (w 0x91c32046ff889e 0xb4c2af48558492 0xadc11c818690af 0x1d4415f485985fa)) (q (w 0x2176011816890b7 0x216a3bfc8510efd 0x10404d485b8b0e 0x10a41e5485f807a) (w 0x173c281879290c3 0x42438748638ba6 0x1c2c431486584da 0x219e2c184fb0fc6))) (q (q (w 0x21a62d685530959 0x1e4c10d82fb0b9d 0x17442a585d290d7 0x174e18b86c88ba3) (w 0x21b601182250395 0x1fa2257c37f095d 0xb1443247e98082 0x20f61fa883c90cb)) (q (w 0x1dda388c5750e21 0x15dc3e047778aee 0xb6e0d182da8f83 0x1e2a3e5c57d0f95) (w 0x15dc434478b8ae6 0x1e9e2c587a690d3 0x1eaa3fbc19b0fed 0x17b400147ab8b16)))) (q (q (q (w 0x17a62f480028bdb 0x9aa001c5eb0005 0x184413545eb8c1e 0x1826314860884d7) (w 0x186a300c62b0c01 0x18ac2f4460f8c56 0x17de31385f68bd3 0xa301c6250c05)) (q (w 0x188430c40038c4a 0x17b631085ec8c23 0x17e2303c6150c0d 0x1e9c15b45f98c2a) (w 0x18661ab86f08c2b 0x126230dc5470dd9 0x740e54621835a 0x1682312c2970f7e))) (q (q (w 0x15ac2d046278ade 0x18ae2c584c88c53 0x114c1ad46ed83c2 0x8ac2d846f18892) (w 0x1554437c4f50f4f 0x15e41e583c906ca 0x99414146f78dee 0x1cbe3a8872e90e3)) (q (w 0x21ce06780df0015 0x19f2422c24d1089 0xc5c3654875865e 0x21e6126831090ef) (w 0x9b443dc1bd052d 0x77c005487d8af6 0x21bc2d641df8ea6 0x158c2b286c890df))))))) (q (q (q (q (q (q (w 0x22061c7848490ff 0xfbc441c3b10015 0x15942b4867a910b 0xf1c1b2886e910f) (w 0x222e18a84969113 0x92c446c0590401 0x6b42b98280911f 0x224e18a83ce9123)) (q (w 0x163408f885f0579 0x1e360c8878c90bf 0x5a244ac0270525 0xe141a9489790da) (w 0x226e0d5849a9133 0x15c41e180b50522 0x22762c785ce8ae3 0x12d244fc05f0265))) (q (q (w 0x144426648a183a2 0x2296068800a9147 0x3fe00185fb01fd 0x1dd2453c26f1059) (w 0x1dd62c8845b0766 0x9c41da81150165 0xa92454c0d1028e 0x118c44e48ab84d2)) (q (w 0x2272457c585115b 0xe1428d48b18b0a 0x22d629e82a49167 0xa6245bc4630ba9) (w 0x164c2d848b98356 0x22f621b85b49177 0x6ac45fc05f0401 0x10dc07383ca9183)))) (q (q (q (w 0xda42d848c38af6 0x231e07483ca918b 0x2326043807b0135 0x4c2459c2491165) (w 0x168436b48cb80be 0x233e1248516919b 0xd9c468c0250655 0x16040738169079e)) (q (w 0x23562c285d491a7 0x21b414c855d11a5 0x9b416648d782d2 0x7f246cc2910532) (w 0x236e0288131006a 0x23762eb83011161 0x159446fc317092d 0x238e0d581fc91c3))) (q (q (w 0x23962f285f50191 0x1db2410c2fd1041 0x23a627d88e78bae 0x1a4c34786970b12) (w 0x23b6180889c91d7 0x1dca477c0170265 0x12d436688f183ce 0x9b418782f10582)) (q (w 0x236416f86910b1a 0x3ac24c81ab03ea 0x17c0998131016a 0x15ec2b281f30246) (w 0x23d60d5849891e7 0xbcc18782df11b2 0x23cc02f8133016a 0x15ec2b281f30246))))) (q (q (q (q (w 0x23de2eb88b091e7 0x1b5436c88dd0d21 0x23c436948dd887a 0x23e611d877291e3) (w 0x237647988b311b9 0x187c24b831b0bd1 0x4c405380f1088a 0x23cc46e805f0266)) (q (w 0xc6e0c884730aca 0x47c222c1170015 0x1f3418d86d691bb 0x1f3647586948637) (w 0x4ca475c037096d 0x1262479c055017e 0x17c0fe48fb8aca 0x23be02a88ee91fb))) (q (q (w 0x173a475c03511d5 0x163c180858508c6 0x240623186de91ff 0xb02481c4fb0a6d) (w 0x73c47e4905823a 0x241e17688d891fb 0x242614c85570b61 0x29c07f803706a1)) (q (w 0x7e40d781310266 0x1f9a485c46b0322 0xa743b280b5059a 0x7e40fa890b0266) (w 0x7cc09188fb0356 0x16ec2bd81910636 0x15ec48447658dae 0x240427d85d08fcf)))) (q (q (q (w 0x242636d86df0da2 0x2422485c2ed0531 0x1a4a484c6df0602 0x22da486c6970bae) (w 0x9b416088f111f2 0xc3c178890d0b1a 0x15ec46c82df0b4a 0x22de1d683ce8b4b)) (q (w 0x1694352890d8b02 0x23ac3ce83150776 0x7cc09180ff006e 0x29c05a80eb0826) (w 0x4c409981af0356 0x1f322d2c19103f2 0x1f1a3e6c69708c6 0xbc416088f111f2))) (q (q (w 0x9b43f382df061e 0x23ac3e6858d1212 0x104c2d280eb01fe 0x29c05a81af0356) (w 0x6440fc81310266 0x16963b2831b1166 0x1f3617882df061d 0x23ea24ec8ef0939)) (q (w 0x175c45645a58b4a 0x1b5436c88ad8b0a 0xb7c18782f10dae 0x7e409980b50522) (w 0xa7416684990356 0x22cc0f981230b4a 0x16960c887650aca 0x1a5a3b2c05f06a1)))))) (q (q (q (q (q (w 0x243435048b388c6 0x239401b879d062a 0x4c409980b5014e 0x9dc0fc81af0322) (w 0x23920fcc413082a 0xac00548ef814e 0x1274477889e91e3 0x236c2b2841504ee)) (q (w 0x7e40c888cb0322 0xd4a0fcc31b0b4a 0x7e4362431b870e 0x12760f382c083f3) (w 0x179a2d2c0d50015 0x540fe48db80a2 0x175427d85e291f3 0x15410049098b9e))) (q (q (w 0xd44774055835e 0x17c0ff81310266 0x1560fc827700aa 0xf3a0fcc1eb0581) (w 0x2362486c3ad01ce 0x238402a4897912e 0x243e280876c80ab 0xbac488c4e70e29)) (q (w 0x64402a49138af6 0x23c1c980a080ab 0x13f419b8380922b 0x245e230808f0726) (w 0x19c248cc11b0015 0x246e2bd86718bae 0x1b1248ec1cf0581 0x222c1e7405580aa)))) (q (q (q (w 0x241e07389069117 0x247e27f81e70989 0x244a490c2ed1235 0x15435749238bae) (w 0x24962a985d480ab 0x16d2493c3ad07e1 0x8ec10d49298b26 0x154c2c984c90986)) (q (w 0x24ae2d985b109ce 0xcaa496c0770141 0x24be1e583cd06c6 0x21aa498c00701aa) (w 0x244c458876d047e 0x24ce27f84ca9227 0x86c3b984e70b5d 0x24de18a834e926b))) (q (q (w 0x1ed449cc30310c5 0x474387493b85d2 0x24fe0e782bc927b 0xa5a4a0c38708e9) (w 0xcb41f849438aae 0xb7c2d1494581d6 0x21b40af45718ae2 0x94c05045a38532)) (q (w 0x225644a829490db 0x2a4a3c23f0a1d 0x9b449e4949876a 0x1e462808790927b) (w 0x1bea4a5c07d02d1 0x2824a6c4e50866 0x17324a7c253011a 0x208a4a8c5030606))))) (q (q (q (q (w 0x1ed414a482385fa 0x21c04d495381ce 0x255e1b9851092ab 0xa6218dc05b0635) (w 0xd94195495981ce 0x2576026820e92b7 0xf9a2b8c56b0ae1 0xb842d0495f88b2)) (q (w 0x258e20d835a92c3 0x11c1bb83e5067d 0x259605783b687cb 0x3ee00185fb01f5) (w 0x25a4a0c18f1281 0x112c0c18181047a 0x161c3e3496786b2 0x25ae21e83d892d3))) (q (q (w 0x16b24b6c4290791 0xc5c2b8496f89be 0x21262c588488ae3 0xd3a4b8c36f067d) (w 0x42c3894973862e 0xf441d471387ee 0xaf401e81409077 0x25d608883ea8283)) (q (w 0x11d24bbc1e5056d 0x1a40a24979870a 0xfb63a983ec92f7 0x2a1c5c38b0a35) (w 0x41c0a1497d80d2 0x5120a1c063033a 0x20fa4bfc13f0076 0x1ec052483f87ca)))) (q (q (q (w 0x260e27685b49303 0x129a4c2c1cf096d 0x209a4c3c4e3038a 0x12442534989882a) (w 0x213e11f884e9317 0x44c4c6c1190015 0xae40e78824931f 0x264e02281ee9323)) (q (w 0x125a4cac0c1077d 0xfcc396456b8ad6 0x266621485b2932f 0x21323d8c2e90f61) (w 0x38c452499b81c6 0x5bc0ba8160914b 0x5d607a83dc82df 0xf2a313c2e10c4d))) (q (q (w 0x23c24cec3c70052 0x267e148829504e2 0xf3a4d0c1910259 0x140c2e849a3933e) (w 0x269e1208186934b 0xfe41f749a98ba2 0x26ae0df829887df 0x122a4d6c1a1090d)) (q (w 0x26c62ee89af8736 0x172a4d9c095030d 0x1c024dac58309f6 0x1742380c3ad07ea) (w 0x26e628089b788a6 0x26ee2468375030d 0x26ca4dec4a3079d 0x115c2e849b388aa)))))))) (q (q (q (q (q (q (q (w 0x140423285d0937f 0x22f62bc88bc9383 0x21824e1c58f0eb9 0x13ac2da49c58af2) (w 0x27262c78950938f 0x272e0ce806f0275 0xf361e583630799 0xf224e6c2470621)) (q (w 0x11c1f54427884e 0xce41f449cf87ce 0xb842db49d18236 0x275608d83f093a7) (w 0x12224ebc4df094d 0x41c0c349d98336 0x4c24eec19f13b7 0x251c2e749df80b6))) (q (q (w 0x15bc14149478b96 0xce41f8456f84ca 0x15e406d87ec8673 0x27861d683f50fdb) (w 0x2ca4b7c57712dd 0x4140668271076a 0x2796119853493c7 0x12aa4f3c22d09ed)) (q (w 0x115424349e98922 0x27b6223875493d7 0xc3241bc577106d 0xdcc2e849ef85e6) (w 0x1f40b249f186e2 0x10bc0cd848693e7 0x99417982a493eb 0x27e611584f693ef)))) (q (q (q (w 0x14624fdc3b3139d 0xb8414045198492 0xe6403e80a493fb 0x2806176828693ff) (w 0x280e2c782ed106d 0x27262c285d71391 0x1362489c5d71225 0x140429b44d983e6)) (q (w 0x281e1a083e6940b 0x1cb607083f50e59 0x502504c3b307d5 0x69409f4141821a) (w 0x283618082c09417 0xa1a507c5870aba 0x16341604a118bba 0x137c2eb85ac9427))) (q (q (w 0x1f3a50ac5770b1e 0x15e41e347cf8b0e 0x176437d4a178852 0x78415e4a198852) (w 0x3842c082969437 0x1fc62c687f0943b 0x287e136857f052d 0x1832487c453121d)) (q (w 0x28321c6c38d0c22 0x6fc50f46118b0e 0x3043754a0d8586 0xd541c787908dd7) (w 0x1bd415347918bb6 0x1ed417d88a69443 0x94c453c21b0f26 0xcf44a44a2384b2))))) (q (q (q (q (w 0x25262c483e907d6 0x2896217807d02c1 0x14c2513c2350a21 0x16cc3bd84ff04a2) (w 0x28ae2c582b89453 0x1e02516c5830985 0x160c26547818b16 0xac0e44a2f89f6)) (q (w 0x28c624886ec8393 0x24a610d877b1251 0x28ce1d880d50be1 0x27b620e83b313d9) (w 0xbdc3b989830435 0x1764407498385fa 0x25a251ac5550a9e 0x1bd415249698ea2))) (q (q (w 0xb4410d4a3781ea 0x16c42d6822b1473 0x28f608482b69477 0x257e2c283b312bd) (w 0x3ea51fc34508e1 0x9fc13282670032 0x83a133c3bb0506 0x6e603581b904aa)) (q (w 0x290608883f707d1 0x28c2521c4ef0959 0xdfc2874a3189a2 0x3a443d450f8482) (w 0x47c394487b8b02 0x29162278a408e53 0x208a3a7c2c30e9d 0x151c05948238b16)))) (q (q (q (w 0x175421e83da948f 0x20560f388149493 0xa5a37ec5670df9 0x7143e04a4b8aba) (w 0x22be17888ae949b 0x293e27d85830f8d 0xc421c5c24d0715 0xbcc2de4a518316)) (q (w 0x29561b2832894a7 0x295e2ea855507e1 0x16ea52cc43d0b75 0x7744994a5b887e) (w 0x29761bc833e9267 0x19c09d4a5f898a 0x297c3764a61821a 0x13d2531c83b14bf))) (q (q (w 0x16c2532c36b045a 0x29a616f8a67886e 0x299a535c555079d 0x93c4014a678b1e) (w 0x123a537c06f14db 0x162c40a4a7186e2 0x20b6139882c902b 0xca2539c38308e9)) (q (w 0xe5429c4a758056 0xe6c2464a7789ca 0xfcc43041a98352 0x279a430c3ad0af2) (w 0x175c52749e786d6 0x1cb62c0872c949f 0x243243ec2c310f9 0x15fc3d8490d8b02)))))) (q (q (q (q (q (w 0x231e2c088c68f63 0x280a394c58d0e51 0x69c5124a038bae 0x24ce2698932944b) (w 0x1862530c2c714c1 0x160449846198842 0x254e2c089529263 0x18824d1c5811345)) (q (w 0x15ec49a4a798ae6 0x24262c18908926b 0x1ca514c4d31451 0x982038c071000a) (w 0xe82039c25f042e 0x132a12fc3a306aa 0x24c2130c4c70a9a 0x15a443843a18762))) (q (q (w 0x131e2c289128747 0x2802265c1ad0e3d 0x15544de48718862 0x10dc2d885b30fce) (w 0x256a489c0e705da 0x16cc2aa83cf0056 0x39c17687330fce 0x1dba498c579086e)) (q (w 0x29940b4476f80be 0x1db253ec5b314f7 0x176c4d74a7f8bb2 0x16442128732935f) (w 0x2a0e1b285b29503 0x122253ac36314e9 0x161c4764a8587fa 0x2a1e19784b291db)))) (q (q (q (w 0xf641a683a51125 0x2a2607a812e9127 0x157a545c23512ad 0x16ca546c58f0b0e) (w 0xd6a547c4e705d6 0x2a4e20e8a91885a 0x2a5622783f70351 0xfc22d2c0e90b49)) (q (w 0x61a54bc5850766 0x17d40624a99832e 0x3744bd40c58bca 0x288607a8a2092f7) (w 0x175254dc50904c1 0x41c09d4a9d8a12 0x160c40384cc953f 0x29c65388488900f))) (q (q (w 0x3d407b80f90189 0x2a8e21885b49543 0x2a962c2844f07e1 0x2a9e1ca842f0915) (w 0x2002554c3f3142d 0x8a451c48018606 0x1c840b08163047a 0xd407e42298306)) (q (w 0xfa207ec2a50546 0x60211ec03b007e 0xe441ad47218342 0x17644764a39872e) (w 0x15142ac83ce9557 0x2abe069800a955b 0x18362f6860d03ad 0x12440f084d10989))))) (q (q (q (q (w 0x1e9612287a49563 0x10e4559c42506b5 0x2ade0e88824956b 0xa12541c3631505) (w 0x155c3af4ab9835a 0x8b411581688ebf 0x2af63d682609577 0x4f255fc2c510a1)) (q (w 0x1fc211ec10f047a 0xb0c3d447f18222 0x31605380c49583 0xadc39781db0f09) (w 0x374162884c8f0b 0x286e2c58a1a9587 0xf3a43dc2c310f5 0x206a562c58101d2))) (q (q (w 0x3d4152481b839e 0x162c5584ac784ca 0x2b2e01f833e9593 0x130a566c4cf0989) (w 0x2a22567c4c50092 0xcf44ea4a8980be 0x2b4619f84cc93ab 0x7fa569c1d10545)) (q (w 0x9945694ad583a2 0x2b5e060812e95a7 0x264e15c89930575 0x239256cc5830b99) (w 0x14f40ba4adb8756 0x2b7e07a8add854e 0x72625381c90949 0xf6a570c0d70275)))) (q (q (q (w 0x10ac2454ae381ee 0x2b9e071800a95cb 0x5d607a88b502e9 0x267245ac3ad1551) (w 0x2aa62148579075a 0x28f2574c75307d5 0x9b415c4a3d858e 0x2bb6075883895d7)) (q (w 0x1e2a577c10b0275 0x3ac1604af1862e 0xcd619a84b695e7 0xa4a57ac1910621) (w 0xd0257bc5410aa2 0x10543cf4af98092 0x2bee21f89788f3f 0x252257ec1ab04fd))) (q (q (w 0x207e0cf810b103e 0xf0257fc0430681 0x10542b84b01862e 0x2c0e0e784b48ae3) (w 0xc7a582c01711dd 0x1f82583c5ef0c2e 0x1f861d882750226 0x6be0d7831d0935)) (q (w 0xd4a18ec05f025d 0x3cc2f7449b80be 0xb0c15f4b0981de 0x2c36023833e9617) (w 0x26a587c3170ad5 0xc456e4b1182ee 0x20ba589c0f50066 0x174258ac58d023a))))))) (q (q (q (q (q (q (w 0x1fa40c34b178bc6 0x2c6e04281689633 0xf2258ec0e50fb5 0x1b45704b1f8856) (w 0x74e0e9833495c3 0x7ec19ac2631239 0x7d4140491d8502 0x1de6132830d0ef2)) (q (w 0x3f607e80030bf5 0x4ba2fdc1931399 0x21e24e6c05101e6 0xdc0624b21831a) (w 0xe9c37283d9018b 0x2aae22b8aaa9647 0x7ba592c5d91139 0x2c9e0c380410472))) (q (q (w 0x2ca60cd86110602 0x2cae2f6826b0a7d 0x20ae2ee82ed1055 0x12d22f5c5eb0a7d) (w 0x2ca20fac8fb03ea 0xe9c5804b2988ae 0x115c4d74b018ace 0xc042ed85d0965b)) (q (w 0x2cc61808a4e965f 0x7f2599c0f31655 0x14409741d983b2 0x7f259acb090bde) (w 0x1441ee8b378072 0x17744384b3981e6 0x21c636586c10dba 0x1a5a59dc26d0c22)))) (q (q (q (w 0x2cec34686931406 0x3bc07a8b2a9407 0xc6459dc0f31657 0x1b7c1368610967b) (w 0x2cf41e04b3f8d2a 0x1b941d382770ace 0x2d060da81d8967b 0x17b43058605065e)) (q (w 0x2cf405f81270bd2 0x3bc07a88e104ee 0xe9c1ec86e501e6 0xc242de8a02967b) (w 0x2332501c46d0492 0x3ac2b38a030616 0x8040fe80f5039e 0x2cac47980130032))) (q (q (w 0x9dc47083c1139a 0x2cf41d38567077e 0x280e28a86d4939b 0x2cca4e6c9cd0639) (w 0xe9c2b3827701ea 0x2cae4e680b9017e 0x17bc599c1b51671 0x2ccc00145ef8c0e)) (q (w 0x2e42b385eb0c06 0xe9c13b88e1017e 0x294c22145eb939a 0x2fc05c85ef0c46) (w 0xe9c13b88e1139a 0x2d0205cc5eb167a 0x17a42f6860b0c0a 0x2e40c888ca817f))))) (q (q (q (q (w 0x121c35d40b99656 0x17ae0da81fc8887 0x17be1ee8347025d 0xf0205cc0b90cd9) (w 0x1b4a2f7c3a70bde 0x180e15e858b0b0e 0x3bc59a861d082d 0x159c1d386e5077e)) (q (w 0x159c3728b3b12c2 0x2aac3424605874e 0x181e33a86830cf2 0x19e43188b2d0d01) (w 0xc2c2df827f0d0a 0x62c0c682490612 0x4c00c88f30402 0xefc1e084130c0a))) (q (q (w 0x19fa00cc3a70ace 0x2e400c86058182 0xe0c0c584428033 0x17c3b283fd0266) (w 0x10f409183d307ae 0xefc20983b90bde 0x6600c8567074e 0x1812135c5ed04d5)) (q (w 0x1b9200cc0190172 0x110e1d385671676 0x110e221819111e5 0xf041a381910265) (w 0x159c1ec84430182 0x2e433f4443874e 0x98c167870e8bdb 0x4b429f869101d6)))) (q (q (q (w 0xefc23686d90dd6 0x110c21f85ed0182 0x2e41d385670032 0x2e633680198246) (w 0x1f1a221c5d91385 0x17b62c185090606 0xd6a2f7c2c510b5 0xb143a546058892)) (q (w 0x2194345461d81b2 0x19d616287588c47 0x1764375c58f12dd 0x7f414f86908eb3) (w 0xa6414a81ab058a 0x1b5c2d080d905be 0x233c36a85db0dd6 0x104c37285bb0db2))) (q (q (w 0x14fc131857f077e 0x1b141a383a70ace 0x2c0432b86bb0cfe 0xf642b383c10172) (w 0x187434b48f3874e 0x1cce2eb87329387 0x7f24e6c8650d25 0xa6414f81ab068e)) (q (w 0x36417682630d22 0x1b5c29f857b0c3a 0x23cc20a86570cfe 0x1b941df83c107b2) (w 0x23ce05c83a70ace 0xaea580c1eb0991 0x1f9a40ec54b103a 0x3c47c47e79136)))))) (q (q (q (q (q (w 0x3c00a82009137 0x1d762ec875c91f3 0x1a5436f826d0ce9 0xbb42ee87e68ceb) (w 0x1f9e36086dd10e2 0xbb438c891b0d79 0x14fa3f3c57b0fce 0x540fe829f853e)) (q (w 0x125c3624871801e 0x270e4e1865c9657 0x1cce2c787330cb1 0x270c39989211399) (w 0x19d432d47338492 0x1b5a33ac0eb0e66 0x5c06247338b3e 0x159c37283bd07b2))) (q (q (w 0x31647980b9074e 0x2fe00b8317017d 0x12a490c0c301f5 0x124451649c3810e) (w 0x1b2a4e6c4cf09f6 0x2cb634686b71556 0x1bac46682e10dad 0x1b1446786d50bb6)) (q (w 0x104c35d86d914f2 0xe9c2b388f3077e 0x161c16046eb8b76 0x2cd63bd88369667) (w 0x2fe1978347017d 0x248259cc27b0625 0xdc37580a70172 0x248637283a707b2)))) (q (q (q (w 0x76412382490719 0x3c00a88f906a6 0x2e419780bf1646 0xf6401b86eb014e) (w 0x2fe49086e5074e 0xe9c1c6c2650a7d 0x2e459146eb8ace 0x21c405f86eb11e6)) (q (w 0x2fc37286eb11e6 0x14fa05fc3a70ace 0x804238826704f2 0xf6401b8347068a) (w 0x285436a4037874e 0x1b1436b88cf04cf 0xdc1de84130db2 0xde1d386e50ace))) (q (q (w 0x1b6436282670dad 0x28fc1de42678826 0x159c124826704f3 0xe9c1ec8037074e) (w 0xdc20a8278806f 0x2e41d383d90ace 0x1a0201bc0bf0b76 0x1a1433d8683142a)) (q (w 0x99c14f867484cf 0x8040fe8249039e 0x1b94591800f002a 0x16ec05c83a70ace) (w 0x23cc05f84150826 0xdc06240bf806e 0x159c24c4037817e 0x3165788036817f))))) (q (q (q (q (w 0x2e42b381af1645 0xde06288f3006e 0x13b42c387511139 0x163c4b785ad0d26) (w 0x175c35e40c58aee 0x175c47641af8bb2 0x9e634686c704cf 0x14241ad877b138d)) (q (w 0x17540a5837f0a1e 0xc040cb8183030e 0x175c32c86930b0e 0x163c13c8577018a) (w 0x19640848692853f 0x9e414f80c50bae 0x104c21e86d7018b 0xa7e2b383a7077e))) (q (q (w 0xf6616f8afd10d1 0x19d626f8a110bba 0xf6626f83d9050d 0x1aea14fc29f0db1) (w 0x140c59a467b8862 0xd4412283830a6a 0x3ec01a802f03fe 0x3ee26f858f07ae)) (q (w 0x20e419689cd0d99 0xe9c2eb80fb07ba 0x61c1bf85d481f7 0xc040cb835b0d07) (w 0x161c21284390212 0x9e407d86590d26 0x30c21e858f018a 0xdc14f86d70176)))) (q (q (q (w 0x2cda062c6d90172 0xbc0fe40fb8066 0x3ee07d83dd006a 0x3162b386210189) (w 0x1b1436a86750dad 0xf0420983150d76 0x91c48e4279877e 0x25bc178863f0a96)) (q (w 0x9ec084819f1362 0x19ec2de85dd04fa 0x1aec29f86c50d22 0x10fc13c843d0cae) (w 0xe9c05c80c5006e 0x29e436b86d50ace 0x3dc1ee40c5919e 0x9ee27d8ad884f3))) (q (q (w 0xe9c2b3838d0189 0xa7e2b38960818b 0x160c24884fb1599 0x31614f80c4871b) (w 0x195c36b861d0d21 0x2e606280b90cfe 0x3ea14fc6230ca1 0x2a41358a1f0356)) (q (w 0x195c29f86c5058a 0x154c25240a9816a 0x1a2c2ee869281f7 0x18761c686d484d7) (w 0x188e2c1850914fd 0x137c33ac4cf0949 0x233c3ac86d48dd7 0x1d6636c86c50d76))))))))) (q (q (q (q (q (q (q (q (w 0x1d6207bc0f71155 0x159c1df841314a6 0x1b323acc6d7074e 0x187636286d90c3a) (w 0x1b72434c0c50cfd 0x1b2c24885190dd6 0x248c43346eb8da6 0x1ae428c81af0d7a)) (q (w 0xd1441c86eb0886 0x15ec21e83a707ae 0x2a841ee4443862a 0x31401b83a70886) (w 0x21a405c8759002e 0x2d446787e68887 0xe9c2b383bd0826 0x21a405c84430eb2))) (q (q (w 0x110e0e7838c877b 0x2e452983bd0dad 0x19d62488674877b 0xef60f9859d0779) (w 0x1b3436a858311d1 0x10fc21e86d9119e 0x2adc1de81f3006e 0x2e60f9859d0172)) (q (w 0x2a633f80a90d21 0xef607c833107b9 0x1b02375c4150df9 0x1cca14fc679053e) (w 0x1d662b386fd882a 0x26bc58d47e78172 0x7140e381a5154e 0x104c16f82990bb6)))) (q (q (q (w 0x2334131857f0daa 0x1aec46786d90b3e 0x195c33f853f0d8a 0x31400c8567074e) (w 0x7cc05c8037087a 0x23e23f3c7e7016a 0x2a446685bd060a 0x31400c8567074e)) (q (w 0x294c3f381f30172 0x16f436c40a98fce 0x2444ee82f10606 0x7140e3821b0016) (w 0x58c0a481470532 0x15fc16f80d9034a 0x1b1435d88cd04c6 0x104c32b867f0a7e))) (q (q (w 0xe9c05483bf0dd6 0x10f400c80c50ace 0x1b5c0f980b9006e 0x2aec27a40198172) (w 0x5a448d85b506d6 0x2a627f8820806f 0xda05cc1e704a6 0xde176858f0af6)) (q (w 0x662b388df0031 0xd42062c32d0fe5 0xc043c2404f809e 0x155c2e746eb8212) (w 0x161c08483010e1e 0x1f9e18189a48f0b 0x150438e47f38ee6 0x9bc39385d48e3b))))) (q (q (q (q (w 0x13444f447278aae 0x21a6089800a90cf 0x1742438c3031351 0x66c24548ab8606) (w 0x16b4437836111d3 0x1ec03e84f491e7 0x2a7247cc1690b6a 0x2a48ec5830606)) (q (w 0x5240a3821b00fe 0x16ca490c16902c6 0x1dec27387411566 0x6bc35e87510a02) (w 0x1fcc48d49a585fe 0x6fc43347f38bae 0x93c04d49a98afe 0x5840b481710ef6))) (q (q (w 0x43439849b180ee 0x94412b821a8e63 0x24863bd8920938f 0x58c03d81490435) (w 0x2b024eec77b02d2 0x86a4f4c57f037e 0x23e251fc2fd05ee 0xa541488557037e)) (q (w 0x265254ec57b05da 0x2aec2da49958ace 0x2ace11185b29543 0x1c92560c1470451) (w 0x11941ad4725848a 0x176c36d4acd88ba 0x9d450d46db8bb2 0x13ec12b853095b3)))) (q (q (q (w 0x23404e4b1b89a6 0x2cd61368a1a9647 0x20ce3bd88330435 0x6dc04285570e45) (w 0xa440b48295153a 0x28aa042c6e30af6 0xb7410d472383c2 0x2a7e0338a9e953b)) (q (w 0xa62560c1011581 0x177c2454b378f6a 0xf74017834e9677 0x8cc1054b3d8662) (w 0x204c5584b418ee6 0x2482558c58b1462 0x982490c1dd03c6 0xe3c2454b438a3e))) (q (q (w 0x86a5a3c5dd168b 0x2a825a4ca3f0f36 0xb0417e8a3f0ef6 0x2a862a985450ab6) (w 0x131440982fd134d 0x15dc07d49a78dda 0x3ee4b784d509be 0x1c8a5a5c1b30509)) (q (w 0x2a1c2de86cd05e2 0x78425a86cc8e47 0x237c3624b4d839e 0x159c54386cd1462) (w 0x1b125a7c0190cda 0x2a1c36683171352 0x2d4618a80190cda 0x125c362857f1355)))))) (q (q (q (q (q (w 0xf021ddc0b50776 0xb7c1dd89ab96a2 0x19b433f85a10b3e 0xe9c29f82630032) (w 0x126436243bb8ace 0x242a5a8c1ab037e 0x1b5c4d5857b016a 0xe9c29f82630776)) (q (w 0x64336867f16a2 0x31430143bb8ace 0x98c3918a87169e 0x14fc1328691169a) (w 0x19b42b383bb074e 0x2bcc1ee47238032 0x2d3c366832d0b16 0x1a445a68263150e))) (q (q (w 0x159c1d3853f04ca 0xbc400c866d0776 0x1aec55586d90b7a 0x99434889610dae) (w 0x159c1dd83a70a7e 0x258607586109217 0x11b436c89ab825a 0x2d34131890b087e)) (q (w 0x3043368691132a 0x64391873d0cae 0xeec1d3853f04ca 0x184436c446d8ace) (w 0x11b437285bb01d6 0x98c1328691169a 0x19b42b383a70a7e 0x282a00cc3bb0032)))) (q (q (q (w 0x5c44c43a78212 0xa3c5a043bb801e 0x11b62878184851f 0x1f02372c07f02bd) (w 0x13fc26247238376 0x1ece0c987b29217 0x3440a38a470529 0x11545a3499584e2)) (q (w 0x232603288c8948f 0x86a579c5dd12dd 0xd8c1944b4189da 0x12ac52a84a686c7) (w 0x3643da8290969f 0x129c0148a5496a7 0x9544644a558956 0x2d5600281cc9193))) (q (q (w 0x10be20f842f06b5 0x2d5e10482070145 0x17525acc2e90531 0x6344ef4b5b8a1a) (w 0x21ae49c886a96bb 0x24e6283858314fd 0x143e0c3850f0ba9 0x2b825afc8110015)) (q (w 0x8c40f84b61832e 0x2d8e0e782a683e3 0x1e125b2c9e702d1 0xbec3cd478588ae) (w 0x1d9e0c687668f37 0x2ac45b3c2fd0581 0xcb44b54b6983c2 0x2dae08182bc92d7))))) (q (q (q (q (w 0x5825b6c45713b1 0x93c10d4b6f8296 0x180630085f296e3 0x29f25b4c58b16d1) (w 0x1dec38c4b738ef6 0x1fa41604b758862 0x9cc485821a8fd3 0x162c51f82c10ab6)) (q (w 0x1c1c06b89b096ef 0x1dec4954b7980de 0x1dec2d8492b9266 0xddc1b7848a9267) (w 0x210e1c3884286ef 0x163c2e6837d1139 0x2df6120876896f7 0x13124ebc57713ad))) (q (q (w 0x2df42644b7f8a12 0x9cc15586e90436 0x6ce0d987108557 0x2c6a388c4551375) (w 0x1eb45bf49bb89ce 0x86a58dc5830436 0x247c2d98b7d89ce 0x2dfe2d885530b26)) (q (w 0x1dea5c0c2fb0435 0x94c4014b8383ce 0x2e1e08c833e970b 0x79c523826116ee) (w 0x86a5c4c77b0336 0x13941ad482d905a 0xbbc28189689717 0x10942da4b8d8ef6)))) (q (q (q (w 0xbec38544258b22 0x2e3e21887188e17 0x154c2c9891f0435 0xbbc27f8b889723) (w 0x42409e4b898ef6 0x262e267898a9727 0x25a25caca3f0939 0x28fc30a4b978a12)) (q (w 0x28fc2ad82aa8c2b 0x164c5a042ab8c2a 0x13b451f882c9683 0x10e42d6482d8b6a) (w 0xbc44074b9989d6 0x14602881309737 0x16ca437c36110dd 0x2d063bd85b11682))) (q (q (w 0x16ca437c86f0b59 0x2e763bd821b09e2 0x1f025b3c1e716cd 0x2d023e0c4ed1566) (w 0x1f41b64ab38862 0x2d041558b94973f 0x162c24885770f82 0x28fc24e89288557)) (q (w 0x27ac288449d8b16 0x2d9e2c58b6693d7 0x2c6058840d076d 0xb72206c55716cd) (w 0xb7613987810162 0x254048824115a1 0x2a5e22c8a968123 0x1fc243dc26d10f5))))))) (q (q (q (q (q (q (w 0x9b456147f187ea 0x2aa61f98aa89587 0x2cd2398c2c70e61 0x17644874ad18586) (w 0x20062328800921f 0x244a54ac5db1529 0x177453b49138afe 0x2cd62b1859e94ef)) (q (w 0x247a415c57b1055 0x15dc5cc491f8b16 0x131e23184c6972b 0x1baa574c58d15d1) (w 0x175c5c646eb858e 0x2d062bb8b40971b 0x207a559c5771565 0x1544393481f88a2))) (q (q (w 0x24611c80908e4f 0x8a24c1c5771305 0x155c40e4229832e 0xa2e145828e903b) (w 0x2de2042c2ed0109 0x15dc416428f8332 0x2a862a68aa0905b 0x1caa495c4d31255)) (q (w 0x256a395c57b05da 0xf3c25189a3000a 0xa542ab85b50aba 0x39c148857b086e) (w 0x244c49849a385da 0x23260cc88c89227 0x2b0240fc3f7103d 0x1dec41640cb8196)))) (q (q (q (w 0x24c60cc89b0905b 0x26c644e86231475 0x2df2560c2fb1269 0x1dec2d885b30b26) (w 0x164c391821a96f3 0x2b1a5bec82d0aa6 0x2a4c50a4b9985e6 0x16c0994ba1921e)) (q (w 0x269a5d2c18d1747 0xb024d3c1e10b16 0x24425d3c54b0aae 0x1e6c438821b0ef6) (w 0x212c5a448718bae 0x2b04527484b947e 0x2ea62eb858f0bda 0x60a462c8c50e29))) (q (q (w 0xc0c5ad4bab8296 0xe442454b5b88ca 0x2ebe285833e975b 0x2ec64918751149d) (w 0x12444c582230391 0x293c4dd87508393 0x10c451442238bae 0x14e24ddc5dd09be)) (q (w 0x1e6618982450f32 0x86a5d9cb8d0da5 0x22ee2bd87731176 0x2ed62a985450b61) (w 0x2dfa5dbc23f1561 0x2e45bc4bb99712 0x1d125ddc639086e 0x72450847458762))))) (q (q (q (q (w 0x13225dec4cf09be 0x20542858615170e 0x124455987c103ce 0xe4424347c18b16) (w 0x34c1d88736977f 0x2f0e01383c89783 0x2f163518b310d4d 0x15e42c787a70df5)) (q (w 0x1e9e075831c8df7 0x7ac00583ff1339 0xaec15b855d04ea 0x2f1e2bc82cf0b16) (w 0x18543bd84e70b69 0x1a0453c86c69793 0x2f3644f866c9797 0x79c10d4bcf8322))) (q (q (w 0x2f3e5e7865697a3 0x18bc0d0839115c9 0xaec21e82f11642 0x164440e866f06b6) (w 0x16c427384f10aae 0x19cc21485791332 0x175c3604bd39556 0x29e434e4bd58bba)) (q (w 0x185410b84311682 0x10dc37d4bd78d36 0x1b2a5ecc6c10c2a 0x1c6430a8a7909da) (w 0x1c6621485791332 0x180c59681e71681 0xa0c13f8263035a 0x2f64214871905be)))) (q (q (q (w 0x1ada38cc5690962 0x85c53c8bd99682 0x2f2a5edc615086e 0x139c27683830a32) (w 0xaf421e87ab0916 0x16c42aa8557103a 0x15e42c58999176a 0x2e0c15e47ab8852)) (q (w 0x1eac16f828304c6 0x162c0c5871917b6 0x1c661678bd70ad2 0x207615e85571059) (w 0x7fc0d681cf0d3a 0x85c12484310402 0x1a6c2ee86150d46 0x14ac41d49998b16))) (q (q (w 0x2c04d80a10aa6 0x3940bb8bc904b2 0xc040b481650bc2 0x1d2403d82ef042e) (w 0x18e430a8437178e 0x14ae2bc858b059e 0x6b40e7881d1659 0x92410b820103fe)) (q (w 0x20762c586dd0c2a 0xa1441681ad0d8d 0x7ac15e82630aae 0x1ec0b480e50016) (w 0x162c30a82170c82 0xbbc2b488cf0e92 0x14ac21485dd0c2a 0x2664167818b031a)))))) (q (q (q (q (q (w 0x645e783d30e32 0xb3c0758bcd0252 0x137441d809a8253 0x156c2da882d0442) (w 0x21c15e852b8aae 0x1774072800b03d6 0xbbc03d87ab02d2 0x185431882170e92)) (q (w 0x19e4303818d0852 0x3ac09486770a76 0xb3c00c8bcf0b3a 0x4a62c58bcd0316) (w 0x5a2303c8230ef5 0xc72363c07701ca 0x177429541298252 0x7ac0438bd3057a))) (q (q (w 0x1ec0b480e50016 0x18543a4821705de 0x14ae21485790b16 0x52c0b88a390139) (w 0x1343d5c1610e33 0x263c097807701ca 0x10a4317852b01d6 0x4a43318667031a)) (q (w 0x62c1678019179e 0x61a094c691179a 0x266622a852b811e 0x2e0e3a486c70015) (w 0x23c0c383710145 0x13ac19084ac978f 0x4a432b4bcb8af2 0x289e513820e8253)))) (q (q (q (w 0x204a119c2330435 0x155c26286ed16ce 0x7842c585b1176a 0x7842c58a5e979b) (w 0x2f4e4ab84c494bf 0x5a42da802514d5 0x10a40cd80e514f6 0x2f6e072893097af)) (q (w 0x2dfa5eec0190d41 0x2f7e5ee858b086e 0xc4c099824512b9 0x6440c68bba92bb) (w 0x78413f81ab12ba 0x1d843d08b7697c3 0x64421f84750706 0x7845f086790d0a))) (q (q (w 0x2f745ef82df0446 0xc1c2de86c08ec3 0x2e9c075812d0322 0x13143768813047e) (w 0x162c21b85b1176a 0x299e5ee8a6703c2 0x163c37680c51799 0x14f421b85b1176a)) (q (w 0x15a45ee8a670506 0x83c035898e818b 0x18e43bd824f16ce 0x6ac4ae8191031a) (w 0xb7c141827f04c6 0x3160f08569018a 0x26aa533c19115f5 0x10cc37d821b04e6))))) (q (q (q (q (w 0x17b4232845d06b6 0x644533868511da 0x2f7406286790d02 0x1b2a062c76103c2) (w 0x95c5be820f11ea 0x15a40f08b77042e 0x4b40758bdd086e 0x64452d8133009a)) (q (w 0x23d657e895c8ec3 0x139c2da87af174d 0x24c431c49ab96ee 0x4bc072818d009a) (w 0x26ac075898f025a 0x1d840f08bdd086e 0x1d862eb876117aa 0x18e43bd825b0151))) (q (q (w 0x6ac4ae8191031a 0x7843b082df04fe 0xe2c31a40a98cfe 0x2c6c0d5820f04aa) (w 0x98c2ad8273050a 0x16e40f08bc50c22 0x88445e47618ad2 0xa1458d81ab041e)) (q (w 0x784131855b04e6 0x25760f086110b1e 0x1d844ae82df11e9 0x4b409980eb009a) (w 0x1d860f085690322 0x4cc075804d12b9 0x156c41d4a67825a 0x162c308895d1706)))) (q (q (q (w 0x24c24aec43703c2 0x25744c780e500d6 0x299c0c5818d0c72 0x14f44b5495d886e) (w 0x1dec141891d1536 0x1d8434d895d05be 0x163c0f080190ad2 0x12440e087ca8ec3)) (q (w 0x6e4464800a92bb 0x9d458d838b0c62 0x1e84308855b04e6 0x1d8433c86810322) (w 0x3140f080a90bc2 0x258435340a98252 0x1a6c0c88a5b025a 0x6405485490af2))) (q (q (w 0xd6a054c12903c2 0x16c452380c58b22 0x204c218819b0e82 0x2e9c26286ed047e) (w 0x7842c585b1176a 0x154c4d342738862 0x89c0b285b502f6 0x91410781cd044a)) (q (w 0x2da41788bd70622 0x66c0f0858b0582 0x6ac1bc8a2682f7 0x156c37482850dda) (w 0x1a820e6c1e104c6 0x1340e6843102f6 0xb7c13985dd0ad2 0x4b409980eb11ea)))))))) (q (q (q (q (q (q (q (w 0x297a0bdc1e10032 0x9cc5da86ed008e 0x2a12139c43107a6 0x28ea142c35b0896) (w 0x9141078a630aa6 0xb045b382f1061a 0x2a2a3b0c1e10b16 0x83c24582610a4a)) (q (w 0xf74026843d065a 0x149629e812f0dea 0x6ac29280eb0ec1 0xb7c141827f04c6) (w 0x78421883d304e6 0x2942a98bd284e7 0x83c11382250b6a 0x149612a81e10b16))) (q (q (w 0x149403287490015 0x18fc51f81e10372 0x6435082c116ce 0x149621881e10b16) (w 0x156c0e6883b14bd 0x1dec29241cd8b16 0xf4c2b481cd16ce 0x83c0a48b70839b)) (q (w 0x24c403b802702ca 0x9e31a800b0372 0x464005895d17ad 0x10c40f080270226) (w 0x1dea013c1130232 0x83c1968261046a 0x9fc29e81ab07ba 0x13401382df0506)))) (q (q (q (w 0x640e680eb025e 0x2b22013c56903c2 0x177401341b9976e 0x5ec0c5818d04e6) (w 0x2ee2013caab0ad2 0x5ee214858b0bba 0x5fc1b28153079d 0x1d7c37682410fee)) (q (w 0x2d9c2ad855d0dd2 0x66c177877b147e 0x2f340e6c42903c2 0x18c2139caab0852) (w 0x634005804d17b6 0x1e8408c8113025e 0x2324318427f81d6 0x28fc5eb8b210016))) (q (q (w 0x162c1608b6905e2 0x1d243408aab03c2 0x1bcc1b28a168a4b 0x15742da89a708f6) (w 0x10a429285570ab6 0x2712292c19b1556 0x90423d817f02a6 0x156c2ae86e9134e)) (q (w 0xbbc3bd8a3f093a 0x7840cd85250b56 0x9fc1398aab0852 0x19dc1e9842902f6) (w 0xb02013c019004e 0x1bec5cb41538f5e 0x5ee21485d916ea 0x9e05480270251))))) (q (q (q (q (w 0x177451484e50509 0x2d9a139c19b1526 0x2aac1398813170e 0x15e426286ed06f2) (w 0x2a401385450a92 0x4a40f0858b07a6 0x26745ce832a804f 0xbdc51d8555078e)) (q (w 0x2a62c582c116ce 0x155c2ae88890ebd 0x2a621b85e10152 0xf1c4ce895b0b69) (w 0x157414182df086e 0x2a42c7861104c6 0x10dc5ed40a9910e 0x634026800b0c72))) (q (q (w 0x44c096812f0322 0x78405480eb0232 0xffc350867f0af2 0x592054c01907a6) (w 0x8243bd807b1622 0xaf45b38a3f040e 0x9ce0f0858b0582 0x9fe03b819b0e31)) (q (w 0x10c40cd82730c7d 0x28431f4285974a 0x59450b81770902 0x884278822d0656) (w 0x12760cd855d147e 0x24c02180911145 0xf4c24e81870016 0x2aac26981e10b16)))) (q (q (q (w 0x11ec0cd82750ab6 0x1574268895b142e 0x16d42d88bd7174a 0x98c2ab828305be) (w 0x10c426884d3050a 0x394498863e850b 0x63408981190016 0x3ac096812f009a)) (q (w 0x221c21886a1050a 0xa1600c812909a2 0x232450b847b1095 0x2a8c2d8800b12b6) (w 0x1d240d0842917ae 0x8240ab809a893b 0x1d34127808d02fe 0x157424e877b05fa))) (q (q (w 0x134426982730aae 0x2f6a139c1a10852 0x44c097800b009a 0x10a413980eb0232) (w 0xa1433b8ba50c62 0x1a82139c1290032 0x6405482730af2 0x9c09484d109a6)) (q (w 0x2a61ae832a804f 0x26c2094c4331599 0x163c2c185d908ae 0x195c013869084e7) (w 0xa16185851a804f 0xa9409683070745 0x9ca24ec0f504ca 0x268433c84f18862)))))) (q (q (q (q (q (w 0x1a1400c853b01ea 0x9e0138a53093a 0x2ae2069c0d30fa5 0x9c32b449d8ae6) (w 0xa9c01c83de804f 0x10dc499403981f2 0x28e41cf40f98af2 0x2de2292c35d06de)) (q (w 0x2b2c13045ab83ba 0x2d1c294851f041e 0x29da294c4d30916 0x131427e835b138e) (w 0x152c2a985930b22 0xdcc26646f389a6 0xd7429287ad06b6 0x149653e848b05de))) (q (q (w 0x164c2c883cf0336 0x15e42a585530aaa 0x125405a8429087a 0x10a421e857911e6) (w 0x2d5419f4719892a 0x122c5a18b470a52 0x16b4115819b09a6 0x1c642d586f30b62)) (q (w 0x10a421e857907a6 0x14941e74529892a 0xb9c2a985550b22 0x122c2bc8a7d10de) (w 0x162c0cd82e78852 0x11c4d345258d1a 0x13442488a3114be 0xe0c28a86930b57)))) (q (q (q (w 0x1bce21485b90916 0x1324262837906b5 0x16441e787ad0642 0x15e42a585550b26) (w 0x1bca38cc4d10922 0x2ee2292c5250336 0x26ec379c68d0b16 0x2d41e9852509a6)) (q (w 0x10a421e8579004e 0x1bda292c0270a52 0xf4c1ff8529886e 0x14dc08c89708def) (w 0xbbc12884ff16ee 0x134c5bf892b16f2 0x10dc0f0858b0af2 0x2f340a782aa89ff))) (q (q (w 0x2ac40dc898f0482 0x1bdc268895d1592 0x1494345843709fe 0x16e405a83d3087a) (w 0x1c620a7c579004e 0xebc4de41b98852 0x8d441d835b041e 0x2b245588a5f06f2)) (q (w 0x1344248858b1462 0x53e0a785ba8557 0x13fe214819b14f9 0x13fc3c586070cc1) (w 0x208c0cd8b7289ff 0xf3c18a84ff0d1a 0x15e447985550aae 0x208c55944ff8852))))) (q (q (q (q (w 0x181e24d85258cc2 0xc540cd848b0706 0x15e42aa8557079e 0xcc458346f78852) (w 0x157429286070eca 0x125405b80bd0032 0x126c3e086608a4b 0x14941e78315093e)) (q (w 0x2d437b85ad07a6 0x66c24583830af2 0x2d427f8429087a 0x2e24330449f887a) (w 0x16b429386f30c42 0x291c24580c50b62 0x10a42bc819b154e 0x10a42bc8bbd0ad2))) (q (q (w 0x9c1e9843d093e 0xc841ad40c5859e 0x15545ca835a893f 0x1154225849f079e) (w 0x1e2a292c4290af2 0x3142dd4527862a 0x73c4c78752818b 0x1ffc39b8529163a)) (q (w 0x1af4124843707fe 0x1852303c667016a 0x85c02c818d0f2a 0x10dc3038b791776) (w 0xb3c062868b0cce 0x15e401383d3029e 0x16652d80190d42 0xe0c24087f906a5)))) (q (q (q (w 0xcb455686ec818b 0x53e1a98351062a 0x29aa303c3151559 0x20c55186ed8656) (w 0x20cc5eb8a7b02d2 0x1bce0cd85790ef6 0x1bde28b83090b79 0x212c496806510d1)) (q (w 0x85c046824f14da 0x31437b86410de6 0x10c405a812b031a 0x16e40cd843d0b56) (w 0xd2c28a40c587a6 0xd2e2b486c5092e 0x14fc362827d0931 0x15a41a5813107aa))) (q (q (w 0x44c498800a84fb 0x16c320884b0232 0x2440c3434b809a 0xd2c09880eb1542) (w 0x9f4379821705fa 0x162c21880b5018a 0x66c21e85ab03c2 0x2712062c3d30b72)) (q (w 0x2442ae818708f6 0x3142dd427d96ce 0x1642dc85e10d22 0x2ebc26440c5804e) (w 0x21642ad86e90232 0xd2e2c581e71046 0x24c0f581190095 0x127c00580710676))))))) (q (q (q (q (q (q (w 0x34c1e7807f00f6 0x20cc2aa859102d2 0x12e2bc882d0ef6 0x4641e783270015) (w 0x208c42c855d04ea 0x1bca025c5790096 0x66c02584dd0696 0x127c41186f28097)) (q (w 0x112c39b83c90aba 0x24e025847b08aa 0x178421880b507a6 0x1a4416780270b72) (w 0x6435080c500b2 0x1dec08c89aa818b 0x1cdc2ac890b14be 0x10dc2bc858b07fe))) (q (q (w 0x2dda1a5c1e109a6 0x78426989ab05de 0x1a6c1e9834a87ab 0x6b40ec434b8032) (w 0x17a4416860b0d6e 0x15741d28b3d1046 0xf2439b83150aaa 0x12c41e983ff00be)) (q (w 0x199c00c869b086e 0x9ac1a582cf03b3 0x2d406285130bba 0x16401380b7017a) (w 0x1dec28e85b480b3 0x15542ac890b098a 0x18cc0cc8920818b 0x1cdc4a0854f018a)))) (q (q (q (w 0x15e4269846907fe 0x296c02c40c5886e 0x22641ff87f880b3 0x16ac173426b80be) (w 0x1ffa1a5c19b0b16 0x3cc02845ab839e 0x16602c867e80a3 0x10dc2c883af0f6d)) (q (w 0x1645cc867e81e7 0xf6c1d2888a80b3 0x15cc1ff82e7087a 0xf4c2688b2d0a52) (w 0x2caa173c4370af2 0xf7c19683451462 0x53c1c18ae5087a 0x27720a7c4370ad2))) (q (q (w 0x53c36086390bda 0x53e21b858b05ce 0x27741d285091491 0x18e42c783010e6e) (w 0x1b62173c5e107fe 0x53c17386f78bb2 0x53e21b858b07a6 0x10dc1e985250095)) (q (w 0x1b042f68b408097 0x19b2025c4370096 0x10f437a8281035a 0x15cc1ff82df09fe) (w 0x12c596852914fa 0x10dc01380b507a6 0x10dc049404b859e 0x53c167804b03b2))))) (q (q (q (q (w 0xf4c0c5812b031a 0x2dc05e8059016a 0x184c17a404b804e 0x29f416f830f0006) (w 0x24e2688003886e 0x191444e87cd171d 0x24c095c1a708fa 0x162c2bc84d10a52)) (q (w 0x16b40bd82aa8127 0x124439181b9172a 0x53e0f084370af2 0x53c294812b0005) (w 0xf4c02d80530126 0x19ca001c58b0af2 0x4c402f800302f6 0xebc24f40038af2))) (q (q (w 0x2dec39b83c90a52 0x1b041ff86fb0ea2 0x10dc2c583d30006 0xec4044800a8007) (w 0xcac27a83cf1252 0x29403e807b00ee 0x10dc2bc820716ae 0x23e403e86ec8127)) (q (w 0x10dc2bc81690d8e 0x4c41a485148257 0xffc39b83a507ba 0xf4c02580030dee) (w 0x2dc05e8059016a 0x10dc1394003804e 0xc34b868b0097 0x1a4a001c57900b2)))) (q (q (q (w 0x15e436e86bd02f6 0x18fc1048092829f 0x7341898615049a 0x29f423c82df05de) (w 0x66c21b85790a52 0x1c8c0dc8b948127 0x112c1ad809309a2 0x7841a58aa108aa)) (q (w 0x19ca049c19b086e 0x9f20bdc2cf103a 0x1bca0dcc58b05fa 0x24c55081b91562) (w 0x53c0cd817b03c2 0x2d41e98aab086e 0x7841674093804e 0xc042ae82bb0c22))) (q (q (w 0x24c36083ff0e6e 0x9c05a83d30b16 0x1a5c139868a8127 0x49c09284370126) (w 0x1640a7800301d6 0x2b1a001c579004e 0x160c2c785d91736 0x17c30640938db2)) (q (w 0x4961de82a70262 0xc02c80930d75 0x17642188b6c8007 0xc353869b07fa) (w 0xe02c801907a6 0x24e2c785ed01f1 0x10dc37d8b9701f1 0x16436c414f8b1e)))))) (q (q (q (q (q (w 0x243c272860482f7 0x163c2c18a19136a 0x1640018bd502f6 0x6e404986c08373) (w 0x6e602c800317aa 0x1a1c0e6cb8d0e81 0x10f42248a3706b6 0x293c4da890f05e2)) (q (w 0x1a9c34d858f0b06 0x640018bd50372 0xe1428a400380b2 0xc02c86dd0373) (w 0x16c498864083b3 0x464098800b009a 0x81e0f0861101d6 0x19bc167805f0f2d))) (q (q (w 0x6442c18301040e 0x15745e084370372 0x11a41e983ff0e6e 0x9c00181d9016a) (w 0x3d4132812483b3 0x2f40dc86930322 0xffc39b83a5016e 0x4961e980b508d2)) (q (w 0x93c04683030485 0x6644ee850903ba 0x12c40ec8124840f 0x6435080270006) (w 0x5ec2eb80928007 0x2f1434341258006 0x26d4178843d146e 0x1a9c2c785d7149e)))) (q (q (q (w 0x640018513024a 0x10cc1ad400380b2 0x25440948a3a824b 0x163c2eb8a4f136a) (w 0x81c31841298b06 0x19e4135838b0cbe 0x10dc09486810096 0x19dc01380b507a6)) (q (w 0x16434280190a76 0x108409240038006 0x9400f809c804f 0x814261404b8656) (w 0xe240274059899a 0x17942fe8331032a 0x13e06385f50bee 0x31a092c0030cad))) (q (q (w 0xa02063c5e50bea 0x2b8a0bdc0c7002a 0x6644ee41958756 0x81629e828083b3) (w 0x492104c437040d 0xb1c1d3426b81b6 0x127c1be848684e7 0xd4c26e84cd0706)) (q (w 0x4f4026883b007e 0xc542c5810d03d6 0x2e4a13ec3f90792 0x9f444142ab803e) (w 0x69415582730ab2 0xf242bc83cb075e 0x2b62139c42907f2 0x18e2155c2c70206))))) (q (q (q (q (w 0x62c0d182f110f2 0x2a173ca610e62 0xb1c15582e716c2 0xbf45d342e78d7a) (w 0xbd653e85b11682 0x13340a5837d08cd 0x2443b4871b030e 0xbd4177877b147e)) (q (w 0x2f62048c58b1542 0x2440e781e70f7a 0x10dc1738667032e 0x42435e857907a6) (w 0x9ac09282730bc2 0x9ce00f87088123 0xb9e09280190e69 0x27141d882730015))) (q (q (w 0x9ce09283f912da 0x924188818b04f9 0xb0439c82c705e2 0xebc13981eb0282) (w 0xb9c4e2855d0ab2 0x10a4340858b053a 0x24433c812507f2 0x272048c1250212)) (q (w 0x1b43844141810e 0x19c384427387f2 0x27141d882730016 0xb2c135812507f2) (w 0x36c505426b8122 0x9ae09283f904d6 0x5141b980590595 0xd74005801f06b6)))) (q (q (q (w 0xf7421e832d090e 0x3ac214819f07b6 0x15641d2854f12da 0x36c4e283af0762) (w 0xd6a02cc12507f2 0x121a139c35d06e6 0x9cc1ed843d033e 0x1640238045099a)) (q (w 0x153c1d28559075e 0x24406d89c512da 0x3ac09283f90852 0x294c360405984d6) (w 0x16604880590d16 0x1864048c39506b5 0xfe4214848f14e2 0x164135c19f0bba))) (q (q (w 0x10345bc4059824a 0x78451e42738b62 0x5ee0bd83a284fb 0x1e0a173c0590d75) (w 0x1a82177c891066a 0x262a17ac01905ce 0x99444843358aee 0x33e067800a8697)) (q (w 0x72626f84cf0391 0x61a1a9c93f0969 0x2345e3817f0816 0x102e17d89c0874f) (w 0x14d2206c3af0abd 0x119e1b884e7043e 0x11f62c783031475 0x25bc07d8591093d)))))))))) (q (q (w 0x13765b184c881f7 0xf3a27ac42106b5 0x13fe2d885550a4e 0x15e41e780b507b1) (w 0x25a4233876c87b3 0x26d2233c5010b0e 0x11943f345258892 0x14a654386548a4f)) (q (w 0x14ee1e788d102c1 0x15ce1fc83af0fd9 0x17b60e8832f15bd 0x17d61fc81a514e1) (w 0x142c0f4833b0999 0x21bc1fc875a8bef 0x17f621485790b1e 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,9335092931777203462169),(12,712789),(19,139103053717710),(27,77078356079875580388180116),(28,423386197420032007),(37,68916446482411162749247630),(39,2292149995997417329173371033894916),(40,391835709717291015),(42,8412530502476195242009),(44,628950013038472994024095219799),(56,92369178460297),(57,131953274978448),(66,626470203544975451130223132820),(72,1085491219885859022),(73,1153061709319823573),(84,125358352932996),(88,117661972979867),(92,1085494516071653521),(95,6778691620),(98,192333344128744077382452287643185351286111310579154969),(99,3099161102320341663748),(101,999920074293977235),(103,959350843269759108),(105,990909028627644563),(121,139103120875733),(123,47832917008403),(124,1153060609606721710),(125,633901773564567414846898421929),(126,212944427136656475319624056836),(127,3173083187703512612868),(146,1139537711398584407),(148,9408979022454189777109),(149,626470203840253964546456322193),(160,7674566190327542120583),(161,972878684850626695),(167,9445881522747994710199),(169,9076622340864584368255),(183,1004423673317326988),(186,391851654649405465),(189,2352967506086110387849879525408774),(202,51682885427219),(212,77380144799411771630887057),(215,1157565308946219104),(217,722987209224346665920328048644),(220,925793),(228,626471413245770012427306827944),(230,9445881522748665733303),(233,56630687752199),(236,1139531663681945745),(239,63777626210742464689619076),(248,1035927981732978822),(250,56631627227177),(252,74357461157846294518218887),(258,522463190534496292),(259,77078356093386378464886929),(260,77078356093382530174189713),(273,9408979020804250853545),(276,8191345245317726650516),(281,105015844151468),(286,67103352950413652806238343),(303,131956429430928),(304,1071984270166769830),(307,1148557009375445175),(309,1139543211977121945),(313,5192923329948073398537975766638742),(316,391858252256043027),(317,9445881521099398504638),(318,1040435979809530009),(319,8301732974134400450693),(322,62127776178209),(323,9445872508951536042172),(325,626455393059973521956687487112),(327,9335043386134056067217),(328,846777897163456660),(333,101167217877125),(335,8264708851355110244376),(341,1040432130579177619),(347,855785096552431766),(351,9076653869361651949718),(364,9076897086833086128283),(365,936832844864536709),(366,41543324348218522390642658449754120375),(371,76776124638478873618284631),(375,4989943235027130094283434362273833),(378,9372085527155850346583),(380,631423777755100320911433457798),(397,53330877554705),(398,22541666271252),(410,9335137998565105508516),(412,74357129229057803783684231),(421,454896551404675113),(425,9076626847213796114535),(433,121510263562372),(443,9445746396615621009568),(453,7584096273),(454,1148550411634647206),(464,1026939476591943827),(465,32989040254996),(467,42207532655818064223487422742362464392),(477,62128916701189),(478,47834259185671),(481,50583239688212),(484,990910679573102740),(486,9002984002601856114836),(488,9261364524272049627284),(490,5132053817309347901268801614954623),(492,5192923329040936262425792141099061),(498,14966907031),(500,999917878962077846),(502,609131789255658050814481842326),(503,8302025742199402438809),(517,1153061708514320571),(518,75566940623001157109457074),(530,1139544861982810300),(531,8302007727800557535380),(535,15101305038),(545,1148550411634647079),(546,968374535333134468),(563,77380661434357069821485239),(566,72544367756494956485935258),(574,9445881522748867182783),(589,43985028849689),(590,454892702778335252),(591,1031444175731146949),(596,1062977070777794724),(599,131401304367238),(611,1148557009375387829),(613,454893802491289620),(620,128108541542441),(622,609136625549358428167443202070),(632,1148557009576845537),(634,1139532216055480524),(639,42540427918928269756043196839781376041),(647,5172633493308612027649046307143830),(652,7583957033),(658,77380661420846272550281435),(659,1153061708514320559),(660,126454038454296),(661,8191286718314249896081),(669,4949472510447701054496570864779412),(693,8389435460),(694,68725651447868),(695,562982942461566996),(696,6789217039383924580437),(697,1139534415481446553),(716,74357940935341591244529842),(721,4949472500775113761823840770670740),(722,117110136283270),(725,91812442480665),(729,1153060608667254972),(731,382838957366747161),(744,1153061708313116862),(745,1135032458745126981),(754,213856219611140),(755,247715573369208839),(756,216055242866692),(757,88255274414892394825711620),(758,463918594066292761),(759,9408663735841026416790),(760,7748447747163028619411),(762,9445746396616023728281),(763,9076838540037728886919),(764,3350805),(765,53330475032593),(766,633902378470248623925267964057),(768,2400521),(769,55617340012335922936791142),(771,1022438075987558469),(772,3186983),(774,3763315956463528099844),(775,3219805),(776,1148518522240155798),(781,594282855571058041966338416809),(782,747666814893080676),(784,63778452840489),(785,9408979015306290380975),(786,604183654732200676539210301577),(787,1024053),(788,8389435452),(789,8560329705973257527462),(820,5192841602931646757680385245216808),(824,9408979022454189686972),(826,9003096605238333579460),(829,16980353120),(833,631424986976067851716553605270),(867,8117526762517664243845),(877,1157565307067269232),(880,56631157776466),(881,846777897163497605),(882,6936754982421592703109),(883,56631157776406),(884,1071984270166614182),(885,1148518521837527193),(887,1153061708313116883),(888,140202833862860),(892,34088551882774),(893,9445881522747256512685),(894,1134975833359523925),(895,9408852906269715611798),(896,140202162692249),(897,846776246486589580),(898,84122774159492),(899,10268893316),(901,17114325164),(902,1148519072331514006),(903,1148519072331612310),(904,77379554463060768196919446),(905,1108009217821393049),(906,9445881522748867313852),(907,8523595831),(908,5132071145447509560596275303620756),(910,1112492474403037332),(911,30240126828564),(912,8302034716959037333646),(913,9335097462319832473769),(914,12819243040),(915,77077913330979720920457388),(916,7932928714643804070023),(917,139100570427539),(918,990910129817165977),(919,9408668240540568223894),(921,16912384092),(922,84122639433780),(925,105015844151461),(926,101715093667880),(927,9445872508950931939516),(928,1153060609002676412),(929,10402971780),(930,959364587232329875),(931,945856537129287827),(933,1139511873076895892),(934,7010591510958125162646),(935,1139527815995498665),(936,140200551833772),(937,950360688727212182),(938,9335052421375286984858),(939,77380587521269540660576461),(940,138546854502485),(942,1148557009979449525),(943,1153060608667254963),(945,7932928714643804045462),(946,43985163067417),(947,62126433706001),(949,69825498636343),(950,9445881522749001547998),(951,83572547723273),(952,623995533130310267332200071364),(953,139100905971886),(954,16980336855),(955,9335097462319832735908),(956,4279923881266553200681),(957,16980091054),(958,626464158473250091408106291333),(959,74357940746170613403664532),(960,75566866777478066511241399),(962,9445881507351677558937),(963,1139511873076895877),(964,76473634987712128990462130),(966,62128917282841),(967,9445818464106941382829),(968,77078319244940828349309135),(969,140204578291884),(970,83015275585544),(972,633898146602654573393074421792),(973,1148539963320828054),(974,38487470710809),(975,68725986992181),(977,1026920776303419446),(978,8892402629997260054577),(979,83015879565332),(980,9002857885867559002276),(981,557139514502138156813596590216),(982,1040433780048076967),(983,1564799),(984,1031425482020004013),(985,6510313489),(986,12685058222),(988,140202498285778),(989,73753035317191154129543332),(990,508962286787174438),(991,9002839869819446468756),(993,887272903971323924),(994,13826097307),(995,9445881522749001547966),(996,30240126844950),(997,8560320698775009263749),(999,1148555359906676919),(1000,238708374114467845),(1002,7674638263316085088398),(1003,8117414157133011886214),(1004,72845455256526777146785932),(1005,8449599696438547349637),(1006,9371909852130196578344),(1007,75566940623001156706558099),(1008,14295687315),(1009,1148553160883421371),(1010,594278926303732227210487120008),(1011,1153061708514443439),(1012,609128766018704253260907282575),(1013,72845455238512379174199438),(1015,990912327162527892),(1016,999917329071923353),(1017,9408979020803647176885),(1018,32988100558865),(1021,9002984003701568995476),(1022,9445818464106941358256),(1023,26391030841369),(1024,1148531716178313370),(1025,7674638264415596716168),(1026,8117414164280642797713),(1027,77077544414117043620905126),(1028,74357239914028594649227462),(1029,9076811514592278274246),(1030,972895730301067411),(1031,9445881521099733999806),(1032,9076694401758298259591),(1033,1144046262788087982),(1034,8781695141208258961583),(1035,9445746394417134698656),(1036,77380144799408473029337248),(1037,9076870067985173766183),(1039,1040455223410622617),(1040,8781474434586324025489),(1042,6912925734),(1043,8389361724),(1044,14832083004),(1045,1139548160853287093),(1047,9076811516241478590614),(1048,846777897163235461),(1049,9335043388884110278804),(1050,16913170549),(1051,9445872513900143747260),(1052,56630687973398),(1053,9076843046387410083975),(1054,968391031027835033),(1055,633902377916805766566206816407),(1056,9408852906269715513494),(1057,53330877685777),(1058,925713),(1059,74355727132375417770549383),(1060,8523224525002509566087),(1061,8191178622027588354193),(1062,8449437547608159715461),(1063,9076874545743393079471),(1064,9076626847213997645974),(1065,8523251547150365401238),(1066,131951059410985),(1067,74357940935336641697374386),(1068,8191183131675536392342),(1069,9408668240540769550486),(1070,8117414159882596286597),(1071,4361173682034490242070852326752391),(1072,1139534415213011092),(1073,77380661402831873436532908),(1074,140200014946457),(1075,9003051565391419875492),(1076,100615448477828),(1077,9445881518900375175340),(1078,72845455265533976401526924),(1080,77078356151944722049663126),(1081,117108257235078),(1082,1035926876180766772),(1083,1144039658134085701),(1085,959367338091946117),(1086,9334876759545986842757),(1087,16913301621),(1088,77380144799411771899838671),(1089,117112149426308),(1090,66498890031610683836121220),(1094,216195324518277137),(1095,508929300297359377),(1096,454896551270432809),(1097,604181237950323938583386914886),(1098,9002857885867424759941),(1099,4949472510446778586668704984137876),(1100,62128917086216),(1101,22542538678277),(1103,22542136057876),(1104,6912663593),(1106,12147925126),(1107,140199880671404),(1108,14429888659),(1109,1153061708313116847),(1110,1148557009375387838),(1111,1153061709319692351),(1112,9445881522747390746814),(1113,1004420926618452022),(1114,1139534415213011140),(1115,9003002018100078477460),(1116,9002857884217955745829),(1117,9445872497403442348204),(1118,1139548160517644476),(1119,26391030824985),(1120,90712930852889),(1121,1139529467276443829),(1122,77380661434362020106969276),(1123,8117540287063797440645),(1125,22542136057878),(1126,16912384060),(1127,925737),(1129,68916889244808477129744544),(1130,9408965508355497582782),(1131,4949472510447700955404735215829140),(1132,73751411787507996986376340),(1133,247720521641435143),(1134,118209782145156),(1135,7785455701),(1136,827477),(1137,90712461066248),(1138,3099287203109908037636),(1139,9408979023553701462238),(1140,1153045214564942032),(1141,6912401415),(1142,1153061709319749815),(1143,3099287204209620992004),(1144,108312969494662),(1147,9408979020803647135934),(1149,827428),(1150,91811972677657),(1151,1153061709319692471),(1152,1135029716073300092),(1153,77380661380308928101482672),(1154,9076766462650871070886),(1155,76473561061099503269216408),(1156,77078319285472674971369662),(1157,74357830281905344559308966),(1158,990910129817288885),(1159,9408979023553701355727),(1160,77380661434358721370620077),(1161,140754468642997),(1162,8892262985418631422092),(1163,1085494518219399313),(1164,118207634620548),(1165,9408979020803512697013),(1166,1148555359436914863),(1167,8892375605650314944687),(1168,76473081477272187075559572),(1169,1148557009375109293),(1170,9408947493957323702462),(1171,9076798001594171441302),(1172,9335151509363248971948),(1174,7674638256168252850309),(1175,73752887684684622807072900),(1178,77380587633869974691815598),(1179,13221019656),(1180,9408979015306290381007),(1181,77380661402831873436524725),(1182,1148536114828992693),(1185,9261364504478491115668),(1186,9076798001593969074199),(1187,633902378359595187678180262094),(1188,8523395679932774531204),(1189,8117490733720645304465),(1190,9445881522748665798861),(1191,8892267488468502978700),(1193,959367887847833774),(1194,6493974569610130817159),(1195,1144046262788169902),(1196,9002970478057132277924),(1198,8560329707623531487365),(1199,1148538315999994054),(1201,1013431426489106636),(1202,981902380739747991),(1203,68010157747887788702957702),(1206,9335065929974743072916),(1207,9445872513900143747292),(1209,55531042029576),(1210,74357129233564152391721113),(1211,7010591510958125006983),(1212,62128917299232),(1213,65288783476248604302254213),(1214,689131017068421254),(1215,7969822190145161560199),(1216,7674638263316085088392),(1217,76473782494107423842164917),(1218,11208024134),(1219,73753367372096930460377261),(1220,68725986992188),(1221,9003096605238333579428),(1222,100615448576132),(1223,12282159236),(1224,74355948497810652570378327),(1225,609136019573626447386241253544),(1226,846777897163341971),(1227,9003024538847128756372),(1228,8301967182756507205777),(1229,1031425481885761669),(1231,73751743860435318383739014),(1232,53327991848980),(1233,139102516609205),(1234,631425893412187144059192475744),(1236,1040457421158785193),(1238,8302034753247350751377),(1239,77077913344508114605703313),(1241,8301967182757513920662),(1242,9445881521099398504670),(1243,9445881514501254799550),(1244,9445881516150522241214),(1247,1153061708313141438),(1248,1153061708514320574),(1249,7305658333200229924999),(1250,9335065929974743187604),(1252,1148557009375387823),(1253,6789163011584847675537),(1254,1148550411634647238),(1255,9076798002144061571207),(1256,999917878962151559),(1257,562996686356914201),(1258,9076838537839242788999),(1259,9335137996365948010660),(1260,1153045214564942040),(1261,8191210140627440353415),(1262,9335043388883304874129),(1263,17593863946257),(1264,139102651064473),(1265,968373436022988947),(1266,77380144857966262831538351),(1267,138554573168781),(1268,1031427681043259561),(1269,5152326322788001017932495130575008),(1270,1139534415481462938),(1271,69823015346224),(1272,1153061706366836926),(1273,8117490733720645353617),(1274,1013431976446263501),(1275,69822679785494),(1276,1135039063399170237),(1277,9076798003793396162695),(1278,563013728652902436),(1279,8892253978219376681096),(1280,9445872508951536042165),(1281,1966160),(1282,77380661380308926557970608),(1283,609136020754362200886062203014),(1284,9076798003793396162710),(1286,1031424932129874068),(1287,1148533915738488982),(1288,9335137994716412084412),(1289,7932955736241568268438),(1290,1148557009375502556),(1292,1148557009039925461),(1293,8523224525002509721750),(1294,7859141737249454194841),(1295,8449437548707872800916),(1296,423386197419933721),(1297,1148550408278778001),(1298,1013422626436186257),(1301,8523251547150365376678),(1302,9408911461862038323398),(1303,9408924972660920205478),(1304,1040457421293019305),(1305,959366236768223379),(1306,1148557008301613246),(1308,123709689569425),(1309,77380587633871626241040558),(1310,855784545857093785),(1311,12819292332),(1312,8302034750497363517593),(1313,73752924623204367514050724),(1314,9408852905718818726041),(1315,9335137992517053178016),(1317,9002961468658854166676),(1318,9335097462319832539309),(1319,1148557009375518910),(1320,10805035056),(1321,1040439),(1322,73753035317191154599231637),(1323,631423777755100336306609701014),(1324,1826943),(1325,8523620439),(1326,131406002446470),(1330,131957302001805),(1332,9445872513900344942653),(1334,7674633757517434462344),(1335,7674633757517434527889),(1337,114905475432480),(1338,121510263562405),(1340,6778429481),(1341,72544293960510362747142292),(1343,9408979023553500029150),(1344,140754468692149),(1345,1153060606586691772),(1346,633893310382813301946463813784),(1347,843863),(1348,391843406902665236),(1350,77078356151936474907336882),(1351,9445872508950931742893),(1352,1139534415615705294),(1353,139103322218702),(1354,9408924968811555397777),(1355,1148538315932745878),(1356,999903581149773966),(1358,75564874335436931207626906),(1359,6789163015433339699335),(1362,9408852905719624155286),(1363,9445818456959444689056),(1364,1139534415213011077),(1365,140204712927415),(1366,1022438075987951764),(1367,117107988676740),(1370,16980353230),(1371,56630687752233),(1373,1067474069577007252),(1374,71939646596761015184359593),(1375,9076622342514455814294),(1376,633902378470293667066085286062),(1377,1031424932129742981),(1378,8117526774614708363397),(1382,17114587340),(1383,9076870068535266394247),(1384,1040432131384615062),(1385,463904850171043881),(1386,463901001410486280),(1387,382835107062530056),(1389,26297236003449925537939460),(1390,3210048751038498021398),(1392,6789163015433339715717),(1394,9445746397715535364256),(1395,99515802730630),(1396,67103352950426848959185046),(1397,9076653869361651949734),(1398,83020040822866),(1399,7932928701997742456968),(1400,55531041890345),(1401,9335178533710396661980),(1402,53330475089945),(1403,1112492474403037348),(1404,126457663250599),(1407,126457663250575),(1408,74357498236005667501957255),(1409,1368167),(1410,3099363781346339233798),(1412,1842020078028251140),(1413,9076653868811761819798),(1414,117661570228375),(1415,8389435477),(1417,391843405828792327),(1418,1013431976379195575),(1419,77078319240440526988361918),(1420,67102983902946036691419280),(1422,1031445275444158597),(1423,1013428677709955220),(1424,62126567923729),(1425,7674633752568625463432),(1426,9408979023552627589310),(1427,69521425837986203972141206),(1428,77077507516117049700319382),(1429,15301771332),(1431,9408924975959052632247),(1432,1148557009375518903),(1433,9408695262138332397718),(1434,1024092),(1435,9002826357371028406420),(1436,238718821018632213),(1437,628949711139059488644061069472),(1439,76169005104756330836492342),(1442,77380144799411771899764896),(1443,76473450434700800018735264),(1444,8191178623127905370262),(1445,722992045481018437799791198212),(1446,12282306727),(1447,73753035317191154599231620),(1448,99517145063540),(1449,828761848916770969),(1452,9002826357370961297556),(1453,1148555360443424943),(1454,1677901841),(1455,74356280539203979342659716),(1458,76171182140351089174904980),(1459,1040432131183337622),(1461,74355727132375418844422291),(1462,1153061707440685272),(1463,990912325283381388),(1468,9445872510601608790190),(1472,140200551760044),(1474,8892267488468502978696),(1477,1139543212782469326),(1480,626473529050466816413817823404),(1482,1153060609606852813),(1486,9445872497405053059246),(1487,8707854109071898083473),(1488,9408979023553701388513),(1489,17593863929873),(1490,1677885457),(1491,1130507972356915350),(1492,1148557009375518901),(1493,999919526551486614),(1494,77379554490089513927573649),(1496,9408979020804250853557),(1497,76473450457200653730037862),(1503,68010268698602297288294545),(1505,8117540287062857785477),(1508,42041906573286462873472895791922528406),(1509,9335083949870810767524),(1511,92369178075156),(1512,1040433780786299047),(1514,1157564208629399648),(1518,1736791)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2749055,get4 s2749055 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2749055 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x181642a876f0401 0x22ea309c4531271 0x244c33c4615951e 0x27042938b808c33) (w 0x19ac53488908cbf 0x19de2c780930af2 0x19dc3618acd1369 0x19de4a6858f04ca)) (q (w 0x1bb62b486210cd5 0x1bb453c8b310cc1 0x1a32376ca870cee 0x19dc37686c3029e) (w 0x102c1ad414f950e 0x1fcc3f38421126a 0x25342c7867d159a 0x15e454381298252))) (q (q (w 0x13fa0a7c14f0817 0x224405a82df086e 0x9942bc86730996 0x98c44844ff94b6) (w 0x4241398b6705be 0x1a5c092843716f2 0x9dc2bc86730da6 0x53c27f8a5b150e)) (q (w 0x53c53c8666829f 0x1dac342414f8d8a 0x13fe489867e84e7 0x39c324414f829e) (w 0x27042938ac08cef 0x73c5d345278b1e 0x2094178866101d6 0x19ac2df87170dce)))) (q (q (q (w 0x19a61e986690fba 0x209437081f70409 0x23c12280a283ef 0x7dc2378313033a) (w 0xe0c026805f0cba 0x210c1a6834f0c8a 0x296c2b486d3065e 0xf6418a849f0cd2)) (q (w 0x642ce82770392 0x285424a85130af2 0xb7c4b785910aaa 0x280434241f7850e) (w 0x10dc0fb8a5b142a 0x94c10d41f7829e 0x674051821f040b 0x1743288639011e))) (q (q (w 0xd3c1c1804d00be 0xc5424f832f069a 0x9dc0e486b907b2 0x15540fb86670af2) (w 0x53c4b785910b26 0x72621b81f70c32 0x53c0e48437050d 0x7260f58a2a829f)) (q (w 0x1b520fbc50d1155 0x1af2143c1b9029e 0xa1c333814f119e 0x10dc0738036829f) (w 0x3de17880f6806f 0xa1e21b8a7b1179 0x12c0318883079d 0x23403e80770146))))) (q (q (q (q (w 0x36c4ee8253129e 0x12e2bc8645086e 0x94e176843711ad 0xe641ecc39306b5) (w 0x62c0c986450096 0x68c025466988ea 0x19ae1c183870c8a 0x175c370c5bb0db1)) (q (w 0x14ea373c469029e 0x62c1ab83af0296 0x10dc2bc84750cd2 0x233c36a453b81b6) (w 0x1b9e33686e70cd3 0x1b62376c6690cd9 0x1b9c334843f0bae 0x1b9e3368469029e))) (q (q (w 0x225a379c2471119 0x10dc2bc80e705da 0x1bde21f86d88deb 0x262a125c24b0a35) (w 0x1c140c3451b8356 0x764181808d05b6 0x32c1c183870c82 0x13ac5cf4705832e)) (q (w 0x119422e849f06b6 0x36c21b83830e0a 0x1c6e162877e8e13 0x5ee2d882df02f5) (w 0xe40cb804b0b1e 0x15e400c856904ca 0x104c1c181950246 0x1cc623a838708e6)))) (q (q (q (w 0x29b2094c5790251 0x191430a806f033a 0x2a1c39881290d0a 0x11d41c186e7070e) (w 0x11d2094c4730826 0x4a609485d70cd6 0x15a42bc801902f5 0x48c21b858f04ca)) (q (w 0x5ee1328039032a 0x64c29d83830095 0x175c0bd453b8316 0x14ea0bdc1290a76) (w 0x5ee0bd81290816 0x4a40bd85d70a75 0x36c53789dc8253 0x4a638b812882f7))) (q (q (w 0xbc45278bb30d1d 0x163c2d882df061e 0x15e40cb8a870096 0x11d41c383830252) (w 0x21ca025c4730826 0x6743f589cb010e 0x1a5c32282c70212 0xe0c1c3804b0bae)) (q (w 0x12e09486e708ea 0x18cc566828f10e1 0x253421b86fb0dd6 0x62c0c9853b0bae) (w 0x4a437385790096 0x293c366404b8b76 0x36c0ec41298db2 0x1904037819d14da)))))) (q (q (q (q (q (w 0x12c3738979070e 0x11cc20984750706 0x14ee4bc86d48817 0x32c00581070451) (w 0x26c1b8807702ae 0x29b4046824f0fca 0x190403781d90256 0x11a40c9843701b6)) (q (w 0xeec06340cb8316 0x8a614283a28257 0x21d410387170d09 0xb2404242858c62) (w 0x4ac1148285010b 0x48c00c88930662 0x11c420981950316 0x12c2bc80cb070a))) (q (q (w 0x36c20581930dce 0x81c52d8696850b 0x1b9c16386330d1e 0xdc614789ca8663) (w 0x4241558ae10015 0x2a7c1b886330c7a 0xe1423884130316 0x224c19783310326)) (q (w 0x11c420986e70af2 0x32c06d8193070a 0x102c02586e7050a 0xa1650a86e08097) (w 0xaae23984130096 0x65c155817b0c81 0x25e41c183870826 0x5ee373847508e6)))) (q (q (q (w 0xcbc2918abd0da5 0xe4c44980fb065a 0x85c10c8a6d0706 0x191406d806f03b2) (w 0x10dc26a8579142a 0x1b9c0c9871701f7 0xaae0bd818b0096 0x81c449832f0d9d)) (q (w 0x190421b80db0e12 0x8a2198c5790dba 0xe419883850256 0x48c00c82650b76) (w 0x1b9c02582ab032a 0x21201cc17b0326 0x9ca095c681086e 0x2143188875040e))) (q (q (w 0xe1423884131126 0x64c01c87350256 0x640bd818b0556 0xa1201cc6e70af2) (w 0x18f2095c4730826 0x16ec07d417b86e2 0x1b9c095818b0326 0x36c1b840fb8096)) (q (w 0x1904163812b886e 0x8fc1d342298d26 0x7641478261049e 0x1344490820900de) (w 0x9ce06d868f0c66 0x9cc1638a3102f5 0x36c449832d065e 0x8a41c284710826))))) (q (q (q (q (w 0x3ec29d818b0326 0x11a42bc83d30072 0xd6a01cc04b0dce 0xc3c17889c101e6) (w 0x175c4a6867105be 0xe421e86f70af2 0x3ee54386cc8097 0x280c025c4370095)) (q (w 0x36c21b870482f7 0xe421e817b070a 0xe421f86d90096 0x104c16f87988097) (w 0x1f9c07c417b906e 0x8a62c780f98bae 0x28f40f08a870d9d 0x8a40dc86930602))) (q (q (w 0x6e601c843d0dce 0x163c01c843d01f1 0x1b9c28a80ca81f3 0x3e401c804b08de) (w 0x3e61d582788197 0x9ce19781d3018e 0x17a203ac07502d1 0x3e603085f301f2)) (q (w 0x9e619683d709b9 0x9cc03086011695 0x74c1a683510026 0x822030c265065e) (w 0x145438f8641016a 0xd3418a88670356 0x1244268858304f2 0x64c03082290d9a)))) (q (q (q (w 0x15e400c856904ca 0x10f409186e703e6 0x125401c804b08de 0x4c07c40618196) (w 0xcbc0e9834d06a2 0x18c4103867c8027 0x4c1148437010a 0x6403081930e6a)) (q (w 0x10f409186e703e6 0xe4025846f0316 0x4e01c843f0db2 0x6e2030c30104f9) (w 0x4ac32240858026 0x21434b82c70326 0x12c01c843f0dce 0x186c1e440138026))) (q (q (w 0xffc07384371186 0x9dc09285288073 0x4c32b404b8026 0x2c4c543860c810b) (w 0x4c415380bd016e 0x7cc02580f51342 0x14a2025c2650dce 0x9dc092804b0322)) (q (w 0x2ea432a404b8026 0x19244bc8a870cb2 0x13d205bc04b0026 0x175c4a687f30a4e) (w 0x3e601c88bc8197 0x10f4065812b85da 0x11a41e98649016e 0x12c009858f0dce))))))) (q (q (q (q (q (q (w 0x3c0ca88e4816f 0x8a409586808197 0x10f42c7846907a6 0x26840988b130196) (w 0x4c02580b701ea 0x21d2065c0190dce 0xeac09583dd024a 0x3c065851311ca)) (q (w 0x3d44d081311626 0x11a400c83d3016e 0x12c009858f0dce 0xbb450a80f8816f) (w 0x6443248037086e 0x163c02580b70316 0x4c373846907a6 0x12c3b586d88097))) (q (q (w 0x3c0198ada8097 0x4c409683db07be 0x4c09280fa816f 0x1a4413386d48197) (w 0x32c2eb891281f3 0xc042c38b0a8257 0x2dc075812b0d26 0x12c06582770032)) (q (w 0x2de4bc80850dce 0x1a4c48980e70189 0x32c00986e707a6 0x2140258a870d1e) (w 0x144c2f089128027 0x32c23480b70026 0x10dc07381d88027 0x2474349838b0c66)))) (q (q (q (w 0x10fc34b8ba90b1e 0x12c3478013087a 0x32c3a78a870196 0x4e04281910dce) (w 0x163c26f817b1429 0x1084233835a8097 0x175c50a8715129a 0x5d2042c4df0af2)) (q (w 0x244a05bc32f05e6 0xcbc3ce40c58bba 0x4ae00986ba8197 0x5ee2fa857306b5) (w 0x241a0dccb090c2d 0x11f451a42078af2 0xebc3dc42298bb2 0x9ce08c82c084cf))) (q (q (w 0x5ea13cc017069d 0x286427584290bb2 0x9f62ec85fc82f7 0x66c143855511a5) (w 0xb7c0cb8286850b 0x6b413280db0502 0xa3e00986b70aca 0xa3c33c8197006d)) (q (w 0x53c5ea86c10b1e 0xa1a147c0130cce 0xb7c24e8197016a 0x42416082ef04c6) (w 0x1adc3de81cf0602 0xa7c34582490b1e 0x160c5ea8651051e 0x53c36081af01f6))))) (q (q (q (q (w 0x268a147c0130cce 0xc14fc29d059a 0xda155c0fb0246 0x199c44786390332) (w 0x2c0f58610806f 0x236406a80e9131e 0x1a2c13680370356 0x48c00182ed0556)) (q (w 0x15e436081af051e 0xe009814f01f6 0x16e400982f501f5 0x15e40cb8252806f) (w 0xe001803701c2 0x18e201bc5b905e9 0x81c0cc81ab0de6 0xc32881250dea))) (q (q (w 0xe00980fb0cce 0x13a030c0610d15 0x24740d8843d032a 0x1dec18983a30502) (w 0x18e4143824d05be 0x24c1048bd5035e 0xc00c8265032e 0x48c33c86b70aca)) (q (w 0x4c06d86c10b1e 0x1b0403080fb024a 0x3ec09280130006 0xde00980fb006e) (w 0x2f542c780390b69 0x10dc2bc83d30d82 0x268c164891305da 0x294c0098003006e)))) (q (q (q (w 0x4c01b874f0d16 0x9f402c40038006 0x3ec092801304d6 0x31400140378006) (w 0x263c5b34039806e 0x1660f58272809f 0xc17684290509 0x2baa001c039006e)) (q (w 0xe60f082c30b16 0xe01b80e70005 0xde2da84a30531 0xb9a030c3270959) (w 0x3ec009812502f6 0x17dc3b940138006 0xc9c24f80370016 0x15542ae83b1075e))) (q (q (w 0x3841f7896d0a9e 0x10a4248857907f2 0x3ec001829f0127 0x182062c12b0026) (w 0x9b40274061838e 0xbb4009404f8cc2 0x7e400541258256 0x164c17b898f0fbe)) (q (w 0x13c2c5826d0436 0xc24885790cc2 0x233c32c404f81f6 0x71c02784291422) (w 0x53e0098003038a 0x68416080d31319 0x1a4c2c5826d147e 0x8040fe8249039e)))))) (q (q (q (q (q (w 0x13c302814f00be 0x23640d581c5038e 0x15e406281251422 0x4ac00980930852) (w 0x4c07380fb0006 0x4c095404f8256 0x1ba411a820e8027 0x24e3d6821b1076)) (q (w 0x2a01bc2ed006d 0x1544138826f0126 0x10a438c80368127 0x26a4049812b0af2) (w 0x25743918013037e 0xc248804f09a2 0xe00980e701f6 0x7f2009c0b903b1))) (q (q (w 0x6ac02f80550886 0x39c33688d90cae 0x1a8401c872d0b02 0xb7c20984150cfe) (w 0x1b5c46687330c4e 0x1b3436c86af0252 0xc5c48686a0806f 0x1ec2027c497062a)) (q (w 0x13c362861d055a 0x189c2cf867f0826 0x29fc2e886d70ea2 0x163428984fb0bb6) (w 0x24e36c844f0d9a 0x2e65a882c30419 0x176439187511161 0x2e433f86270dae)))) (q (q (q (w 0x784227849109a2 0x24e04986688173 0x1aec3348301006d 0x2b4433680378126) (w 0x24e35786d90d9a 0x1a4435780370db1 0x1b541c28a02806f 0x3ee2b386a0818b)) (q (w 0x496357893d0db1 0x2f3a094c191113d 0x2d409282c50586 0x24c2b186d6824b) (w 0x4c433480eb1762 0xb1432b819100be 0x1112095c6d90d9a 0x21343a8885b0392))) (q (q (w 0x2834336812b0f7e 0x1abc36c86cd024a 0x3ea092c57f04da 0x113c2c68093105e) (w 0x1abc08e86af0db2 0x3ec09286ba81f7 0x2e435d40fb8d8a 0x145428b8385048a)) (q (w 0xdc33681e10c3a 0x1b1407d867f0ad2 0x1a4435786d90d9a 0x22d418b86a08173) (w 0x125c18a86270dae 0x88c06240fb8aca 0x3ec35d86270dae 0x1abc36c80370cda))))) (q (q (q (q (w 0x1b3405c85650d22 0x19fc08e8092806f 0x1a4405c8565006e 0x261457440378d5e) (w 0x113c5228093865a 0x3ee1f087528173 0x1abc092c11d0d21 0x53e3d8885a8257)) (q (w 0x16ba0bdc6270dad 0xbfc2e184ed0ef6 0x3ec15b83f10ea2 0x12cc25a832d039e) (w 0x19fc0bd858f0aee 0x3ee36c858d029e 0x6b43368b4d0e19 0xd4a0a7c69111f6))) (q (q (w 0x1b140a7867f04da 0x1a442c6812b01f6 0x3ee35786d9006e 0x12d419681cf07d9) (w 0x3ec08e858d0966 0x3ee01b86af0d22 0x2434095c6270cfd 0x53e2b18497062a)) (q (w 0x1d4409880eb1425 0x19b40e2805f0322 0x9b416180e70532 0x12d40e7817b0cfe) (w 0x1a840a786c50afa 0x1684209841505be 0x3ec36b85630e66 0xdc34886af0db2)))) (q (q (q (w 0xb0c48d86ec829f 0x17a41d483c0832b 0x3040998057068e 0x754305860f0832) (w 0x65433f82cf03e6 0x167432b86910826 0x20dc362405785be 0x1b541a285d7092e)) (q (w 0x195c02b878d08ee 0x12cc19984b50b1e 0x3ec36c814f05be 0x2caa02bc0370cae) (w 0x11d4209834512de 0x175c47b843d08e6 0x15c18782f1018a 0x1b640a7858f0966))) (q (q (w 0x15e32b80370d5e 0x19a20cac45906b5 0x1b14161866d010a 0x15a42b286a10cfe) (w 0x1a4407d80570ace 0x1b6432b814f0322 0x151c5488a3a80af 0x163c2c686ff1412)) (q (w 0x2a92042c44f1162 0x12d419681cf141e 0x3ee35d86910966 0x22c41bc82ff0109) (w 0x113c2c68a7f0bb2 0xfcc1f340859082 0x49407d414f875a 0xdc36c86af00ae)))))))) (q (q (q (q (q (q (q (w 0x1b5c23180f880af 0x1cf433f88cf0c4e 0x3e207dc691058a 0x1b6423180c50a26) (w 0x1aec1fb808481f3 0x1a4408886d901f2 0x4441fb80b8810b 0x44404983e88173)) (q (w 0x1d64350409388c6 0x2e435d809307ea 0x15c07d80850dae 0x1abc34886d9006e) (w 0x15e162812a806f 0x189c33f87af057d 0x1b5c02b81110b1a 0x2f2421c835a80af))) (q (q (w 0x79c19b80c50eea 0xaec15b85490aae 0x2a62042c1110b1a 0x1aec0428af906f6) (w 0x10f41f583f107ee 0xaec2ae82b700ae 0x16e437081110b1a 0x1fa40c340858f5e)) (q (w 0x6a40cf855d0e22 0x16341fb87130bba 0x2ce41df40938222 0xe940c982470a7e) (w 0xcdc48b83f10c7e 0x5a4209843906b6 0x7bc005807f01ae 0x8e4020877b1692)))) (q (q (q (w 0x1a842b481110b1a 0x2e60cb87750fe2 0x18fc16f81930fe9 0x10e4040801302d2) (w 0xdec005834106b6 0xfac1f881370086 0x51c05c8a130aba 0x1dd40cb8183030e)) (q (w 0x10f417880930d76 0x19fc2dd85bd0cd2 0x214162873d058e 0x1a44088858d00ae) (w 0x30443086a08027 0x19ec5a34057816a 0x2662042c4690336 0x2114178863f023a))) (q (q (w 0x68431f40938b7a 0x21436a8093108a 0x21634886af006e 0x47433685ab1425) (w 0xc1433f89e904da 0xb7c46f86c50c4e 0x1b32049c2f10b42 0x53c19683370966)) (q (w 0x16f404986a10173 0x21436b85630b1a 0x1abc01b80130cae 0x17c47140858d22) (w 0x78425f866d0956 0xb040e784b90d9a 0xfac19685470aba 0x7fa049c58d07d2))))) (q (q (q (q (w 0x19b40e7805f060a 0xbc41368b0b0582 0x189c33f811d01f3 0x195c2c685bd0b42) (w 0xdc34886af0026 0xfc207dc6d70ac6 0x45c1da8ad10682 0xb0c13687290b1a)) (q (w 0x76c14582b8824b 0x225443e87730036 0xb0c39481250016 0x4962bd826d0b1a) (w 0x79c33485dd0c29 0x16342de82f10582 0x1ebc509412b84da 0x4ac36684b5039e))) (q (q (w 0x494336811d04da 0x1d7c15d41259526 0x19a416785dd09be 0x19fc0f98a790d8a) (w 0xc6401780fe8257 0xc1c1e1812d0266 0x14fc14183a9082e 0x187c307859d04c6)) (q (w 0x1a8437085bd0882 0x163402b811d105e 0x3ec092867f0ad2 0x4c2dc8657010a) (w 0x11a434886af006e 0xbc5a682c0805f 0x16f4178812b0cda 0x4c2c68125023a)))) (q (q (q (w 0x2a4c34886af006e 0xdc52c808501f6 0xbc408e82ba805f 0x1b3202bc58d0b7a) (w 0x73c25981fd0a36 0x17c1f882c1065a 0xb0c26f866d023a 0x15c062843d05e2)) (q (w 0x1b141d686e10b7a 0x159c2b286d70d42 0x1abc2c685610ac6 0x157a042c26d0b72) (w 0x12442678a4d1722 0x9b425980c50d9a 0x10f437040fb8af6 0xeb407d832d07e2))) (q (q (w 0x24a07dc5b90b1a 0x1564196805f126e 0xb0c1f583e90cda 0x16f402b843d05e2) (w 0x16e42c684010dc2 0x1aec32b80fb04da 0x1e1c46e4057823a 0x2c0c36640938586)) (q (w 0xb0c0498a1b057a 0x163402b80550cda 0x195c35786bb04da 0x16f407c88cc80af) (w 0x2142c68057023a 0x15e32b86af0d76 0x12cc36683d50189 0xcb420086d7086e)))))) (q (q (q (q (q (w 0x15741f883eb0c4e 0x16345a68a130a92 0x47421e85bd05e2 0x21635d85b90dc2) (w 0x1a842bc8437116d 0x227c39980b50182 0xd3c237846b062a 0x16e437085690eca)) (q (w 0xeb4200409380be 0x24c19683e907e2 0x10f408e80850cda 0x195c2dc858d0dc2) (w 0xbc02b867f0d76 0x1a4401b86af0026 0xbe22a8bbe8027 0xd4201bc41d13b1))) (q (q (w 0x2a1202bc131128a 0x3cc20e819b0eea 0xdc1fc86a0810b 0x16f43534085810a) (w 0x3ce543869e8127 0x21207cc0490581 0xde429a40858896 0x3fe228848a81f7)) (q (w 0x4962488bd10999 0x29fa095c5590999 0x111c01b41378b0a 0x6a62118266806f) (w 0x28b20d6c3e30685 0x4b20d7c507066e 0x2c92007c131001e 0xe32096c585089e)))) (q (q (q (w 0x12da024c9cd0092 0x23ac09880310066 0x160407389968067 0x9d408b80b28363) (w 0x6434340b3876a 0xe2412541c98d12 0x64001869a83ab 0x81e2b189fc83f3)) (q (w 0xcd2104c2e10619 0xe5c4fa420d89be 0x4de22781368447 0x20da125c4eb0959) (w 0x3f2129c58f0bae 0x2ee13280bb0186 0x16141bd837f14ad 0x113c41740c3830e))) (q (q (w 0x99e1af848881fb 0x1842135c41b0911 0x10ac0d84273823a 0x9f64ab8b3a8363) (w 0x212a140c377067d 0x118c1f84283823a 0xa2e03d815e850b 0x273a147c3f9163d)) (q (w 0x103c1ad429f888e 0xaae24883370abe 0x236425584cf13f1 0x283419381c700c2) (w 0xec416c42e78922 0x165420642ef9466 0x17942ff81b4861f 0x4c401a801501de))))) (q (q (q (q (w 0x17c3ff82010266 0x10ac5b640ef8492 0x27a0dac5db07f2 0xac5e14201810e) (w 0x2941ba809a8057 0xc6627084a4862f 0x81a198c1151231 0xdf41f4420784ca)) (q (w 0x108c1ad433386f2 0xd0e19684b2866b 0xcd21a2c05f00ad 0xcdc4044335886a) (w 0x14c2f343478b12 0xd4e2ba8496869b 0xf2a1b8c45b093d 0x36c14743758846))) (q (q (w 0xf2c00f8882851f 0x10ac147897f028a 0x176c481428f834a 0xdfe190842686ef) (w 0x252206bc0d70279 0xdec57f413d8662 0xe2e0a581848663 0xe4e24f84e10ce9)) (q (w 0xe9e4af89fb0681 0xea608e858d07e1 0xcfa1ddc58d12e9 0x17521e0c9cd0092) (w 0x14742d843c388da 0x11841ad43d58b6a 0xf6e047835a87af 0x117c1eec58511cd)))) (q (q (q (w 0x18c0a043e18a02 0xa0e0cc828287c7 0x2aba1f3c11b030d 0x108c5b743ed81ca) (w 0x10360c789de8817 0x251a20bc0870141 0xc9c45b44198b2a 0x175c4a644218afa)) (q (w 0x28ec11f876c884f 0x175c21fc58f0b9e 0x46c19c44418af2 0x110e11f85108673) (w 0x17bc06681c5143d 0xd9c1944445858a 0x87c1194025804a 0x4438f421f85a2))) (q (q (w 0x1aca008c7d1017a 0x17c205ec6a50032 0x8ce13682950562 0x205411fc23f0581) (w 0x18aa22dc58b03ce 0xed4004849114ba 0xb44156829488cf 0xa245a742ad84da)) (q (w 0x15fc24882dd10a6 0xed41d88555000e 0x119c26240af815e 0x162c05680af055a) (w 0xcfa057c57f0922 0x13141608379022e 0x157c16b80090c56 0x162c248826d015e))))))) (q (q (q (q (q (q (w 0xa3452a42ad8afe 0x8cc06a80ab10a6 0xb6416982d7055a 0x12442c580af0abe) (w 0xa62057c57f04da 0x714253822b01a2 0x9b424881e70436 0x110a119c0af0afe)) (q (w 0xa342e384a709c6 0xb0415e855f0436 0x9b405580ad08b6 0x18ac1bc80af0afe) (w 0x162c2488233098a 0x129c1158298815b 0x116a119c57f038a 0x2b4119821b0226))) (q (q (w 0x2b61368491015e 0xa6410d83b710ad 0xcfc52a84e306b2 0x15fc00281c7094e) (w 0xf541b184a4815f 0x14443b984df1722 0x1314023833b08b6 0x9b42c581eb0c56)) (q (w 0x2c2488a4d0afe 0x6434d428d815a 0x1a9a156c6af14b6 0xab416ec6b50032) (w 0x142c19f862a855b 0xa643b981e7102a 0xa3400281c714aa 0xa362bf826d0922)))) (q (q (q (w 0xa6427b82e50435 0x129c52a83250466 0x2c0e380af0956 0x1314261881503d6) (w 0x15fc13684910b16 0x1dcc54e40af815a 0x163c28487510162 0x1244526828d151a)) (q (w 0x2c6057857f04da 0x1dc425381c70651 0x157c1db835709ee 0x9b4248858b0f26) (w 0x13ec05880ad0afe 0x2954119428d815e 0x15fc1368491038a 0x147428f84848677))) (q (q (w 0x100c1ab8329094a 0xb5c2af83b7080e 0xb1416083fd055a 0x18ac40880471026) (w 0x9b4248858b03d6 0x2c05780ad0afe 0xcec146821b015a 0x101c201848486c7)) (q (w 0x147428f855f06b6 0xff427b82d309fa 0x29541928299055a 0x2b0c0e384ab094e) (w 0x162c10d828d06c6 0x2bc2bf826d0922 0x18aa058c33b0162 0x79c285845b161a))))) (q (q (q (q (w 0x2bc13684910162 0x2c62bf8986815f 0xebc24f831906b5 0x11c16082d70abe) (w 0x15fc13684c1067e 0x124448f80b10436 0xa3627e858b015e 0x7ac156c1c70015)) (q (w 0xd8e3e5800a8633 0x132418cc1eb0632 0x2bc24880ad051a 0x71c1b1428d8b16) (w 0xc6426243638016 0x162c05780ad0922 0x8cc1e284aa8633 0x171c3a8855f038a))) (q (q (w 0x11c22d82c11026 0x12441b181eb0c56 0x2bc056857f04da 0xc6414683190b16) (w 0x12440568362815f 0x162c19e8b008467 0xb9427e84f6851b 0xc9414c84a706b6)) (q (w 0x1244005802911e2 0xab425540298afe 0xcec10d85990052 0x162c26484c303ce) (w 0x8cc056857f04da 0xa624880af051a 0x79c48585a909ed 0x16641d9821b0abe)))) (q (q (q (w 0x2954192829906b6 0x2c0e384ab094e 0x15fc136858b0676 0x12441468233015a) (w 0xa60578029066e 0x13bc27587510b35 0x1e22056c35705ae 0xc9412540af8766)) (q (w 0x8ce2bf81c706b6 0x12b2125c1c516b1 0xba451f428d93f2 0xa741e980128633) (w 0xb145b58b5e8677 0x166a1dbc26d1586 0x9b43df87510e96 0x2ac57343c585ae))) (q (q (w 0xd644b2855f078a 0x28ac40882bd067e 0x12fc2bf826d0922 0xf1619d858b0052) (w 0x9400f81a10139 0x174425680730bc6 0x1ed42cd89f90486 0x38c14c82d305da)) (q (w 0xf942bf800b038e 0xdbc1bd835906aa 0xa32012c047067e 0xa362bf828905da) (w 0x6433288bf0c9d 0x134400c86650492 0xf56146829886f7 0x2ac194837b0356)))))) (q (q (q (q (q (w 0x25942af8025000e 0x11c19f835506b2 0x15fc1368491055e 0x12fc1db84bb09a2) (w 0xcec2c58029099e 0xf52012c6a1078a 0xd54194857f01a2 0x1e0038009067e)) (q (w 0x260a5844b0e41 0xe0c110822d013d 0x2e9431b8765147e 0xcb400c86650c9e) (w 0xfc05a80250582 0x1c071800b0086 0xedc19d86a1078a 0x9b4268858b097e))) (q (q (w 0x1e01484cf0922 0x64332879d0c9d 0x15fc00384ad062a 0xedc19d86a1065a) (w 0xa4268858b097e 0xc6414c40078922 0x94160857f000e 0x9b42c58029097e)) (q (w 0x1c0d5837a800f 0xa425f83b70d42 0x1ac2003c33b0b16 0xcec00386a30032) (w 0x21a2003c029099e 0x71451f82c1008e 0xa32012c26d038e 0xd54089800b064e)))) (q (q (q (w 0xae41608047067e 0x1c136849105fa 0xa426784bf0b16 0x944ac40438f6a) (w 0xa425f857f04da 0x10e02180070b16 0xd6a012c0250959 0x1084030840506d2)) (q (w 0x2b401240ab8afe 0x28cc50982ab0642 0x157c055800b022e 0xcf419b83ad0b4a) (w 0x162c25f80070086 0xa42bf826d0922 0x10cc231859a800f 0x103c1d68321079e))) (q (q (w 0xbbc1f8840f07ae 0x157c00381171466 0x162c248826d075a 0xda44fc40258afe) (w 0x71c03082990b4e 0x110a021c57f0842 0x1334509837d0b8a 0x162c08f81eb07e2)) (q (w 0x10e07480428157 0x10c00580d50049 0x162c1d6855f0156 0x133c2bf826d0922) (w 0xa62012c0070052 0x10e2bf81c505d6 0x86c09281e7047d 0x2ae003826d0b16))))) (q (q (q (q (w 0x35413682ef0496 0x2b6248858b0afe 0xb4c10d884f0249 0x2b608980ac847f) (w 0x92a146c597100d 0x2632125c57f04da 0x2ac2cd835705ce 0x1244136855f015a)) (q (w 0x2632155c57f0b16 0xa6416082ef838e 0xa3415582d305ae 0x9b42af80ad000e) (w 0xa362bf858b0922 0x49416982ad0531 0x92c14684bd03d6 0x157c05680070052))) (q (q (w 0x15fc2c5849104da 0x10cc1e7424b858a 0x86c285849f06b6 0x16442c98043024a) (w 0x9b42af80070496 0x92e2bf858b0922 0x92c3df823f0529 0x9b4248858b0abe)) (q (w 0x2b9211fc0070afe 0xf241ff816f0336 0x27e44f3843506c2 0x2f2c1ad424b8bbe) (w 0x15fc14484ad0496 0x16d2125c3af093e 0xbbc14c428d8866 0x213c28582c50496)))) (q (q (q (w 0x494055821b0a12 0x15fc13684910b16 0x940038029099e 0x162092c23f015a) (w 0x71452140598b16 0x1d4402c423f8afe 0x7ac266824b8a22 0xa4267826d0b16)) (q (w 0x49410c8355000e 0xaae2488321047e 0x2c0e382e30531 0x15fc13681250556) (w 0x1244190823f015a 0x9b410c824a8557 0x86408c80aa8433 0x3a400581eb099a))) (q (q (w 0xa4267858b0556 0x8fc1aa80ad000e 0x110a10cc4910642 0x1b02125c35b061e) (w 0x177c1c2818b15ca 0x1b74001851901de 0xdcc2de86b50ce6 0xbc4125837d0a0e)) (q (w 0x15fc1368277092a 0x133410c84cf09a2 0x1c248858b03d6 0x9b402c8029004a) (w 0x141c187835a804b 0x16f417880588497 0x133412580250cba 0x15fc10c800703d6))))))))) (q (q (q (q (q (q (q (q (w 0x962c5849104da 0xb1402cc10d1091 0x492012c26d004a 0xb9c14c84ed05ca) (w 0x3a456181c700c2 0x124410c80250016 0x96056857f04da 0x9b408e884915cd)) (q (w 0x2c08f884880c3 0x1861368061109a 0xbc42de86110db9 0x64358826d1426) (w 0xa426780250d46 0x7f40d58b36815b 0x17c13681cf03ce 0x241415780ac821b))) (q (q (w 0x15fc136858b021a 0x9435180190d62 0x134433782c50cb2 0x9f2056c029099e) (w 0xefc26686110826 0xea400583a503d6 0x1af42288b6701c6 0x474099818b0322)) (q (w 0x196402f80ad016a 0x12442c58061058a 0x1ac42b3800704da 0x1a8c268866f0032) (w 0x18601484cf004a 0x166c222844f0801 0x102406880b305b2 0xed4406855f07e2)))) (q (q (q (w 0x643588061022e 0x9b4248858b0d46 0x1c01484cf0afe 0x2a942cd4061804a) (w 0x157c20082d9081e 0x2b61da880d0166 0x2b0c16280590015 0x233c030405984da)) (q (w 0xb8c17480aa8167 0x2b2092c299021b 0x12442c581170e36 0x94003857f04da) (w 0x173422785e2815b 0x284c25e81eb05f2 0x162c05587510b2e 0xa426784d104da))) (q (q (w 0x7ac0a986728433 0x71c0e2800b0432 0x9b42c5810d0532 0x134433280ad0afe) (w 0x199408e80290032 0xa426880190166 0x8d4120892c815b 0xa6408c87b50016)) (q (w 0x73c0d58383099a 0x22fc28c818b0c6a 0x17c09881d50ffe 0x12442c580590c9a) (w 0x924003857f04da 0xa426880250cc6 0x492059c11301d6 0xb1432688bf0356))))) (q (q (q (q (w 0x198c12480b30efe 0x15fc136858b015a 0xa42688061004a 0x2ce1788092815b) (w 0x1f0a066c0cd00b1 0xd6c2af823f074a 0x2a5c10c85070b8e 0xb0417885bd0ce6)) (q (w 0x199445281eb099a 0x233c33185670032 0x15fc13684910b16 0x13440308025000e) (w 0x18605680b50052 0x198c00c811d0cc9 0x193c08f88a4821b 0x49605a80190f4e))) (q (q (w 0x434092831d0c99 0x2d4066806101d6 0x9401484d1015a 0xb14066877e80c3) (w 0x193400c864e815b 0x22fc17688b8819b 0x2d400c86b10492 0xbb421887d6821b)) (q (w 0x64431a869b0232 0x1a6407781d50316 0x1e9c05a810d0d46 0x15fc1368277092a) (w 0x643324125819a 0x49609281538cc6 0x13442678059023a 0x16603080250052)))) (q (q (q (w 0x16408b81030249 0x9401484d1099e 0x27ac266405980c2 0x73c5b386110862) (w 0x1ffc34d81038706 0x9240c581910a32 0x162c351869901de 0x146408186a881df)) (q (w 0x9240c581910ffe 0x6408686b1113e 0x162c1fe80cd01de 0x3360a9826d04ee) (w 0x1642bf858b0159 0xbac541823e815b 0x11ec22680ab06b6 0x157c1f884010b26))) (q (q (w 0x33405783b5101a 0x1c0128059015a 0x125401484cf09a2 0x1244136857f00c2) (w 0x110c16040ab8b16 0x8cc00581eb099a 0x16405680cd015e 0x133c2688007004a)) (q (w 0x15fc03084950052 0x2ac2c5849104da 0x16bc23f85b481df 0x40c2768a3e8207) (w 0x12f428582c10ee6 0x162c1f8855504da 0x334077844d07d2 0x940308059015a)))))) (q (q (q (q (q (w 0x1254248857f099e 0x43601484d1000e 0x45e3b7885503fd 0x27e0478391013d) (w 0x45c3238ba50c5d 0x2d4010801b013e 0x71c276829904ba 0x7ac3b9800b0206)) (q (w 0x43426681cf03ce 0x11341f883e90aaa 0x9402c80ad019a 0xa426784d1000e) (w 0x9b42bf8061092a 0x3bc055858b0922 0x71c45282988043 0x79c0f587730016))) (q (q (w 0x842008333099a 0x16405680cd01de 0x133c2688007004a 0x15fc03084950052) (w 0x2ac2c5849104da 0x13342e482c08043 0x117c119800b03d6 0x16405680cd015e)) (q (w 0x133c2688007004a 0x15fc03084950052 0x2ac2c5849104da 0x1d74200409f8042) (w 0x842c7809f07d2 0x18402c80ad019a 0x133c2688007004a 0x124424a857f0052)))) (q (q (q (w 0x8600c8012800f 0x29d41064025853a 0x26ba014c4df0cea 0x161407e4059834e) (w 0x27e0eb82a680c3 0x10c42bb85d9087d 0x2b602381ac8157 0x2662057c4511629)) (q (w 0x175c48840cd8342 0x3f61d9829e81df 0x2e72081c5790519 0x151c114410d8872) (w 0x30e23280c2822f 0x1f5a092c1991095 0x27bc34441538332 0x112c47441ad8d6a))) (q (q (w 0x165429241d7883e 0x1d4443141eb8bb6 0x8c4262420d8b0e 0x8662c185530f26) (w 0x1aac114c0190d39 0x10c417681688467 0x161422789ce847f 0x114413388168483)) (q (w 0x9761cd886c8497 0x99e00c80030d3d 0x2c4528077047d 0x1ab213ec1a71152) (w 0xc7c1a7426784ce 0x11740cb8baa851b 0x9ae225826a853f 0xaae244835f0919))))) (q (q (q (q (w 0xab60a5841f0821 0xb4e2ca814b0785 0xb5e2ca845d0b9d 0xb661d7841b07dd) (w 0x1d8a172c5431285 0xed437f42e784da 0x2432175c3f7020a 0xdac27c42ef886e)) (q (w 0xd04405422d845a 0xc3e23185ca85f3 0x264a18cc3230791 0x964102431d909e) (w 0xc7e2a185ca840b 0x1f62190c57d1315 0x1e4c3c0433380f6 0x104c2cf433f8436))) (q (q (w 0xfc426085d48683 0xdae2c785e286af 0x9e22083e1004d 0x167a1b9c0b5163d) (w 0x10ac4d6437b882a 0xb2c03680d686fb 0x35e40f810b027a 0x14d2165c3590831)) (q (w 0x14041c785d1043e 0x1074216835b08a6 0x163c57984df106e 0xed62298b44870b) (w 0x232a1dbca4f0d59 0x226c47243bf81ea 0x124426780b08787 0x160c2ca85ce8163)))) (q (q (q (w 0x6140ab894e878b 0x2cba0abc08d0332 0xc11443d589f6 0xf5e2ee87568453) (w 0xf962a3854f0e35 0x1d9c04c82df00e9 0x63402d8133016a 0x11541ad4075849a)) (q (w 0x93621187ee8133 0xeb44e28aa9019d 0x9b41628a1c819f 0xb2e22c82ca8807) (w 0x2822156c44b0559 0x1fea202c58508b2 0x832203c581133e 0xda427c420d889e))) (q (q (w 0xf401d82b686d3 0x103e0fc86a88813 0x1aaa208ca730a69 0x11745d542298452) (w 0xc96192835a882b 0x2a20cc0190d51 0x123a069c6c701a6 0x15433f441b872e)) (q (w 0x107657886aa80ab 0x1dfa210c7b502d1 0x35414c442381ce 0xcd418c40d584e2) (w 0x5ac0b3431986b6 0x59e21a808302d2 0x2ea09ec4630279 0x99415282a3006a))))))) (q (q (q (q (q (q (w 0x2ee087800a806b 0x2522087c507136d 0x101c33f40bb8176 0x2ec082894882d7) (w 0x41601e812a8177 0xf8a095c3af06e9 0xb7c4c442a5833a 0x7a60f4880686eb)) (q (w 0xebe04683030309 0xebc45387b50515 0x229a145c0d1028e 0xf8e1d7815f00f6) (w 0x1ed417482e303d1 0x3a40158a4a83d3 0x69c20d402b918e 0x58403b839e834f))) (q (q (w 0xef4472439f8f8a 0x15ba134c53d04d2 0x73c51743bd85c2 0xf1e24f83c6880f) (w 0x1a0a20dc8950cfd 0xffc1e6443388ca 0x1106232852a8873 0x22dc191840b06b5)) (q (w 0x102e0cc833500ee 0x19fa0d8c1b10cfd 0xe541eb444581ce 0x140c4f285cc87af) (w 0x117e231886a88b7 0xe9a06cc0d90cfd 0x19fa1d3c35908b2 0x88c3e2427184e2)))) (q (q (q (w 0x1082111c0cd0306 0x15f41c940e781ce 0x108618082d68727 0x1b5c233c0030d41) (w 0x1f44a7877a88d7 0x291c0eb835b0e82 0x10c40d0839b0bba 0x229404387d488db)) (q (w 0x75c2ec809288df 0x1764059447185e2 0x21c08d818708e7 0x1dd451c827d0916) (w 0x9f621881a108a2 0x11d623d89db07f9 0xd6c03e82a507f9 0x11d2152ca3908aa))) (q (q (w 0x28e4152848b08e6 0x19fc13e84310342 0x1204238427d810e 0x112c0a58a81030a) (w 0x19fc0d0808704fa 0x54e452815284fb 0x10c433f82ed04fa 0x75c152848a84fb)) (q (w 0x21c21881a108ea 0x11d422883e688eb 0xa921f3c0870342 0x11c4239848b08a2) (w 0xa9621881a107ce 0x45c17a88390d3d 0x1d5434c80eb074a 0x28e40a587750012))))) (q (q (q (q (w 0x11a404382a508f2 0x45e13e82770862 0x21624080851471 0x60c17981090d0d) (w 0x1dd4238809307fa 0x122c2ec86a70296 0x24e04281a10862 0x23c3bd89f306b5)) (q (w 0xd6a0c1c185011a 0x23c0ec821b0efa 0x1a1a0ecc077011a 0x3ac1fe89f7023a) (w 0x2c0ec818705b6 0x11cc0c18149028e 0x176435381170126 0x2140d084310916))) (q (q (w 0x16ec353408584fa 0x214049c43d08ae 0x133405b869e810b 0x11c02284430d0e) (w 0x240c2864d1306 0x1094043873514ca 0xbb40a9816302ca 0x1644017846d0cfe)) (q (w 0x1a6424485d90d4e 0x15642a3854f0eea 0x121c51c814b0eaa 0x24c0d08431010a) (w 0x1a7c5768222816f 0x2dc13b82f50166 0x1dd43aa8699074a 0x122451c85d90296)))) (q (q (q (w 0x10c40428093090e 0x19fa042c1a108d2 0x70c33f409385d2 0x2de0db867e8167) (w 0x19fa08bc2930cfd 0xa6c33f4153852e 0x6de15f867e8307 0x19fa0e1c2950cfd)) (q (w 0xa6433f40e181c2 0x88e148867e83b3 0x19fa13ec7030cfd 0x38c33f42918dc6) (w 0x346068867e81c7 0x19fa06ec0dd0cfd 0x15ec33f40e981d2 0xa562c0867e8527))) (q (q (w 0x19fa14bc57f0cfd 0x6f433f42998592 0xa6e161867e837b 0x19fa152c2c50cfd) (w 0x9bc33f426d84da 0xafe171867e84df 0x19fa0dfc1bf0cfd 0x71c33f41c5838a)) (q (w 0xb0e13b82ce838f 0x19fa144c2890cfd 0x1d2c33f42c585da 0xb3e3d4867e8593) (w 0x19fa16dc7870cfd 0x20c433f42e38f6a 0xbb6432867e85d3 0x19fa179c83d0cfd)))))) (q (q (q (q (q (w 0x1dcc33f42f58f7e 0x110e428867e87cf 0x19fa236c84d0cfd 0x221433f44719152) (w 0x11d6312867e88e7 0x19fa23bc9230cfd 0x243433f4479898e 0x11f646c867e88f7)) (q (w 0x19fa23fc8d30cfd 0x24ec33f43a18742 0x121e4a9867e890b 0x19fa247c5a30cfd) (w 0xfbc33f4497927a 0x12764f1867e87df 0x19fa251c99b0cfd 0x1cb433f44a5943e))) (q (q (w 0x12ce511867e895b 0x19fa25ac97b0cfd 0x21ec33f44b78b4a 0x12ee562867e8973) (w 0x19fa25ecaf70cfd 0x15c433f44c7957e 0x1376585867e8993 0x19fa277c82b0cfd)) (q (w 0x229433f44f5967e 0x142e393867e89f3 0x19fa288c7f30cfd 0x265433f451b914e) (w 0x148e38e867e8a3f 0x19fa292cb530cfd 0x1cac33f45279346 0x14ae5d4867e8a53)))) (q (q (q (w 0x19fa29dcbb10cfd 0x13c33f40398072 0xd8e1b1867e809f 0x19fa021c0430cfd) (w 0xb6433f4007800e 0x8fe11f867e85b3 0x19fa173c2e70cfd 0xbbc33f42e585ca)) (q (w 0x100e201867e85df 0x19fa06bc27701ad 0xf9433f42778846 0x35606a867e87cb) (w 0x19fa058c0b10cfd 0xf8c33f428b8516 0x7a60f4867e87c7 0x19fa015c02b0cfd))) (q (q (w 0x11bc33f40e781ce 0x7fc40d83508847 0x14e41ae84a883ff 0xdac2e8435189c2) (w 0x157a1b5c5830baa 0x146a237c59704de 0x76229cc2e3100a 0xf1a15fc26f057e)) (q (w 0xf1e1f983ad0afa 0x249a147c3f9051d 0xebc171453d8b0a 0x107c02c43af87c6) (w 0x37c3ed43e38892 0x11260cd8aa681bf 0x16142ca84590b95 0x1acc05786948ab3))))) (q (q (q (q (w 0x1522afc6a50d7e 0xecc1564561800e 0xfdc22880d68ad3 0x15042a8815281af) (w 0xa1c2aa847e8aa3 0xa1e1628445086e 0x14c21d8c3b1125d 0x1d12298c7c7043e)) (q (w 0x11c07c457184e2 0x138c0e284a881f3 0x15362a689248ae7 0x11122bac7510b99) (w 0x155c21c870f0586 0x26e221cc5430aaa 0xb7c31445798bb6 0x15fe05981d88af7))) (q (q (w 0x7140ec45818126 0x12cc03b89148b13 0xa9408882768b27 0x252a13bc2950b1a) (w 0xe2403a4599886a 0x15a62ca856880eb 0x166e03b80e302d1 0xeea2cfc5dd0915)) (q (w 0x30401a43bb87ee 0x1686238800a806b 0x272422f877b01dd 0xb142d940ef8b0a) (w 0x10b439f45a38bba 0x169622a8bac885b 0x119a2d3c8e10d89 0x102a233c6af0032)))) (q (q (q (w 0x64326440b81ca 0x79417e8a128b53 0x6c3fd411f823e 0x3b407885e48037) (w 0x2b5c018809e81db 0x17fc30480ed0f92 0x35a018c2650366 0x6431b409f834a)) (q (w 0x16ec35a40d78c6a 0x167c21e85dd070a 0x1644523835b072a 0x66c2ee843112de) (w 0x14e42f181f681e3 0x85433641b38b26 0x15142ad81c283ef 0x6fe0df866c842b))) (q (q (w 0x2e1425989810a35 0x150c2ab81c284cb 0x19e033866c870b 0x1516345834b0d6d) (w 0x14d206dc0db051d 0x844336428f89c6 0xcb40e78adc8423 0x167e07a84c3098a)) (q (w 0xaa4203c32d080d 0x167c2a682f102ea 0xaa62c184fb01ea 0x16ae2e687250ff9) (w 0xc3e2c78585061d 0x9b415c81db05c5 0xbb432a45af8536 0x193414a84748b63)))))))) (q (q (q (q (q (q (w 0x76c11880190136 0x128c03b851b011a 0x44c27c800b0306 0x1c3c15c864f0232) (w 0xc042c3826d092e 0x118c1a183a8892f 0xa5432680190c9e 0x21c0f743438a8e)) (q (w 0x118c1418187042e 0xe642f145b58602 0x8ec11880a10b9a 0x10d421c80e7011a) (w 0x6432680030477 0xd6c03e85b50c9e 0x9b416084150882 0xc6221cc3010b0e))) (q (q (w 0x208428685bb87fe 0xcd40b745c38352 0x7404e45c588ca 0x178c0ad89f103b2) (w 0x5c42dd85930366 0xc0d485c5075e 0x2c00c80770c9a 0x464089864f09f2)) (q (w 0xa6c1a18439023a 0xbb43168301092e 0x9b423481930b62 0xe9425d409d8316) (w 0x6432688390856 0x115c1d7827f003e 0x38c08e864f01d6 0x5c608981190016)))) (q (q (q (w 0xe941a783150975 0x19b43b78839065e 0x2c075842b0972 0x47432781130232) (w 0x193c32a81710b52 0x274328818b023a 0x137459382c082e3 0x9b422b830102e2)) (q (w 0x27432885870316 0x12d4005409d85da 0x6ce27c816882e3 0x1c3a1a1c26d1651) (w 0xd0e13683430536 0x1f400c823b0d35 0x16d41ad86a9081e 0x184420a844109ba))) (q (q (w 0x9b41a186390602 0x63409185870316 0x264211dc09d0322 0x1ae42c3826d0562) (w 0xd0e08e86a90602 0x170c2598235162d 0x15fa11ac30101c6 0x8d41a7c51b05c6)) (q (w 0x6434d82950b8a 0x38c1368343081e 0x474354898f00ee 0xa4400542358c72) (w 0xc042c3829b0b5e 0x112416b835a8523 0x115c2ed857905af 0xd7425d83fc8687))))) (q (q (q (q (w 0xd6c21782ab0916 0xe94286834e874b 0x203c4df85430aaa 0x1ca1a7c0e308ae) (w 0x123c04a824304fe 0x2cc00e81c70a36 0xe02059c0e303b2 0x56c51c802f015a)) (q (w 0x254121880100e6 0x150c2e080b305c6 0x64357402f88ae 0x1cc079869880e7) (w 0xb8c03f81690856 0x38c0178b5b0a36 0x115c1a182d3069e 0x13ca017c18b0246))) (q (q (w 0xc8c556836d06c6 0x20407189f507fa 0xd74038802c815b 0x38c26d80ad072e) (w 0x5a404982890102 0xbc1ad842f0102 0xa44555826d0562 0x2c1a182d301c6)) (q (w 0x161c08e81190226 0x64411d823508ae 0x62c04e8123031a 0x12ec06b402d8602) (w 0x11d4478815b04fe 0x15541728385030a 0x128c3e782390a86 0xb415c831d1326)))) (q (q (q (w 0x44c148800b01c6 0x115c180811d0232 0x8ec11a858704da 0x274091818d0322) (w 0xe4376402d8316 0xb4180845707aa 0xbe0c886ba805b 0xb61768657005a)) (q (w 0x28fc15e854105e9 0xe61368409007a 0x742a884c70a49 0xa940c580dd0276) (w 0x1d1c00540718212 0x36409d83e50072 0x1c4084818b054a 0x23c408c89768073))) (q (q (w 0x1f841e7855105fa 0x9b42158445090e 0x2c8a038c54f0a82 0x18d451c8077003a) (w 0x195c00c818d0016 0x44c08c80390316 0x8c3d580d68103 0x193c005818d003a)) (q (w 0x62c08c81130102 0xc240fd401d8072 0x19b421e81cf0b7e 0x62c3a68859056e) (w 0x204414801c8103 0xb7c17181ab147e 0x148c2a882f5017a 0xab42a0826d0592)))))) (q (q (q (q (q (w 0x1c416e854f0a96 0x50200ec58d005a 0x5fc1ad8151072e 0xab415a803d019a) (w 0x206043854f0a96 0x12f439d8a390845 0xadc51f82f70126 0x195c0c680d70102)) (q (w 0x74071898f09f2 0x153c2c682ad00e2 0x7601c818b0a96 0x2c08c88470281) (w 0x60c049807b04fa 0x9fc0af407184da 0x1de2bd807705d2 0x13e4005846d0d3a))) (q (q (w 0x28fc0db81190226 0x9b404280bd00e2 0x28fc03b81b680e3 0xb6c0c186ab017a) (w 0x1de13680e308da 0x147c005803d0281 0x110c51f82e300f6 0x1dc4c781b7057a)) (q (w 0xf613680710032 0x2c4c780870011 0x12242ef852905b6 0xd6c21783fd0896) (w 0xf41c883970736 0x63400e818b01ae 0x2601680390cae 0x16bc15c88fd0cd9)))) (q (q (q (w 0x54c0e182fd0356 0x2414a8445090e 0x7401c826d0cae 0x217c3b781fc8013) (w 0x19b40d5873b044a 0x151c0ef800b059e 0xb8c0c18b5f0752 0x110c0e78a3f05ee)) (q (w 0x114423882e7036e 0x9b400e8009023a 0x18e2004c0390316 0x194200ec62d0322) (w 0x195a01ec18d0326 0x260048039005e 0x168a017c0390cad 0x19b2038c43109ce))) (q (q (w 0x1de004829b119e 0x20606b80730109 0x1c603880770da9 0x35c16e8a590249) (w 0x2e9c275810280ef 0x20cc4d981e506b6 0xb1403b8445049a 0x1de51f81190862)) (q (w 0x1de03b82870101 0x11f40b180230e85 0xb1414984f9047e 0x47c5a440238862) (w 0x8c08c807708a2 0x16445c5402384da 0x8c27785a3148e 0xe4016818b00e2))))) (q (q (q (w 0xbc0c680090536 0x1ec0b040238862 0x2c4b380e30506 0x11c408e841f0296) (w 0x3440b1407188a2 0x21c0bf4077828e 0x166c0b184f9131e 0x13e40a884168103)) (q (w 0x464066835a810b 0x2140b4807d0016 0x2040a58149040a 0x1de03b859b0736) (w 0x9640b4808502c9 0xe6c03b8a3f00f6 0x112c03e835a80ef 0x55c046825d08aa))) (w 0xe6c04982e3147e 0x61415781808103 0x10b 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,16980287575),(3,127008962437172),(4,101167351103521),(7,17593863946245),(8,247727118711201797),(9,704566),(12,712789),(13,73752444958323253210849413),(14,1008889889078648848),(16,696374),(17,1139534413064208417),(18,1499221),(19,77078356160951921304854741),(20,76473561187227784720392404),(21,73752592536779441709293620),(22,140200013889569),(23,100608803872792),(24,252569994295902161458660843524),(25,56626996518919),(26,3173222820734921252885),(27,9445872500154771898583),(28,100615582023713),(30,123155503128593),(33,9335083923479846879284),(36,1148550411634647175),(37,633902378470253129724186075168),(39,990910123306950708),(40,391835709717291015),(42,8412152194057900466201),(43,609133602644441458769033109512),(44,9408924968812025708689),(48,1148541614467752086),(51,84121834545192),(56,68010157995601711797944372),(57,1753173),(58,990879886535237649),(59,596755109130320785170656010292),(64,72846082517895522699845684),(66,8191187635274157080718),(72,1085491219885859022),(73,12684992564),(76,123710025187532),(79,8523409190179686260789),(84,125358352932996),(85,9408979023552896049374),(87,123709488275639),(88,1085494519158644788),(91,95119098552372),(92,9076811516241478590671),(93,8523395679932774555780),(94,138552828133500),(95,6778691620),(97,9408807865323961450646),(98,1966177),(99,3099161102320341663748),(101,463918594938707993),(102,1013423728363749521),(103,76472860098354195905847430),(105,8117526762517664243846),(106,9002970478055991173172),(108,10268876852),(109,1099002018432221337),(111,8449599696438547390597),(112,117108257234996),(113,10000310324),(115,8117526754821082808372),(116,117107988668468),(118,1751930493294796804),(119,9445881522748867354839),(120,9335137994716412035158),(123,105009199374355),(124,9076694405056833142919),(125,77380144848943670346965168),(126,9076811514592278274183),(127,9445746396616157954208),(130,74357719596926305678991495),(134,1153060606586601646),(135,9445881510652964102334),(139,9002857885867223318580),(148,53329065615380),(149,1098998720098902164),(150,1148557008301646014),(155,1148557009174143191),(158,1148544913069760644),(161,972878684850626695),(167,9076811516241478590662),(169,9002839868169239298100),(179,7859236318339858276500),(181,534855084593248318369779728436),(183,1004423673317326988),(184,534845713462633786302583062580),(186,391851654649405465),(189,2064437),(193,101166680678452),(202,1148540514956067020),(211,9445746396616225038481),(212,17114554581),(214,9371909859826039488560),(215,9408884439714182652111),(216,123709488275508),(217,8117414157132474925108),(218,1148550411231862937),(220,1463717709329129476),(222,92919806599220),(223,125905154768936),(225,9002857885867223187508),(226,125905692565556),(228,117661972742198),(230,9445881522748665733303),(233,56630687752199),(234,7583637521),(235,140752589643984),(236,9002857882567748780084),(244,77077544414117043821928500),(245,1148550411634614491),(248,1035927981732978822),(250,56631627227177),(251,8560118009300698333224),(252,139103254085719),(255,609138438938087785239549386760),(256,7674638247921580048519),(259,68723168157732),(260,68723637919792),(262,77380661380305078736838828),(264,8560118003803140194344),(266,1022420481855356980),(268,77078282337941882249027756),(271,12819341489),(273,846777896022474804),(276,139103523487844),(278,138554371768461),(281,125358688600164),(286,67103352950413652806238343),(288,9408852906269715611783),(293,9445746394417134674080),(294,986405429000274068),(297,1148557009375502524),(303,131956429430928),(304,1071984270166769830),(306,77077913267912831046582324),(307,139103657705574),(308,26297235877349137984954372),(309,9445746396066469290144),(310,12282388532),(311,12550823988),(312,12013690932),(313,1148536114761842854),(315,968391030155190324),(316,38484316323845),(317,9445881521099398504638),(319,8301732974134400450693),(320,77379554481079015601078406),(321,999917327058567313),(322,9408947481311798935702),(325,9408839364679943987252),(326,11953940565910712549380),(327,77380144857962414540718253),(329,16980549684),(330,16443416628),(331,16443547700),(332,101716168220724),(333,101717107875892),(335,1148538314254655638),(338,101717107744820),(340,631422266376505425373113540633),(341,9445746397715736666272),(351,1098981124422664244),(353,101716101103669),(354,16980090932),(357,77380661402831324217827543),(363,633902378211998708843492786366),(364,1013430326977044532),(366,139652339761278),(369,12685000756),(370,1130504672546816052),(373,1148541614467260563),(374,140200014716980),(375,1139528917520515124),(377,968391031027605556),(378,9002839868169843277876),(380,609136020865056176677292982406),(391,1153061709319880919),(395,7637744768020833730696),(396,8043753310768690528389),(397,53330877554705),(399,9445881518900643741918),(400,8892393620049025999012),(402,1031444175261311109),(408,15436669071),(409,8892267487368991350926),(410,14832804046),(412,9076798001593970188423),(413,1761463),(415,631423173033954123608812273836),(416,14832083060),(418,609133602644441458769637146649),(419,8523409190731657134287),(421,454896551404675113),(422,30238717452295),(424,77380144830940816575168676),(425,55531042013237),(427,42374213577181429352227435052864430230),(436,1135037413527888044),(437,77077876509571710413684926),(440,8449613206687674122437),(441,1013428677709955093),(442,103912238227541),(443,77077913376038260135559344),(445,68727262158933),(446,8302034751048126169233),(447,8449622214436684669076),(450,1130506872912248884),(453,999919526551486606),(454,1148550411634647206),(457,72846304058987637320040653),(463,594277717488728213050944028805),(464,1026939476591665204),(465,32989040254996),(467,9408947489558740271319),(468,999917328870719671),(471,77077212075461949636354100),(472,73752887684684618646315140),(474,77380661380305079072579744),(475,77078356138419077612617814),(477,8302034750498168823961),(478,68723168157716),(479,391843406902722585),(480,9408924972111030304974),(481,25389360857959355314749446),(482,9445881510652762874046),(483,69219305198682468769243342),(484,990910679573102740),(486,9002984002601856114836),(488,9261364524272049627284),(491,9335137992517187469517),(492,1085487370991141009),(493,119860458823823),(494,9408979020804720935127),(496,1148557009375387855),(497,1148550411231912081),(499,139100905914420),(500,999917878962077846),(502,14295408774),(503,8302025742199402209332),(513,959367336950964276),(514,1148538315999994006),(515,9408924972660919164967),(517,9002979499001959817349),(518,53327991848977),(519,139103255052384),(520,633898146676459607517467230240),(523,7674638256168252833927),(524,123159664394325),(525,9002857885867223064628),(526,8412679115216517505065),(528,1153061708849963191),(530,1139544861982810300),(531,1148557009375371469),(534,9445872508951267483836),(535,15101305038),(537,77078245480468785201938582),(543,77380661434359821083853020),(544,9408771827179080302737),(546,14295408692),(548,1153054010859307213),(557,633902378359595188228338614447),(559,9445881518900375117996),(563,2072790),(565,8322211924),(567,77078097897519442973646900),(568,14429610036),(569,66498890031595289398247476),(571,1148557009375043636),(572,1148557009375387700),(573,990910129817288756),(574,73751411728959002001965108),(575,68916889244808477129572404),(578,77380661402831873436524596),(579,959367887646474292),(589,43985028849689),(590,968358592548855860),(591,1031444175731146949),(594,8449437548706731819060),(596,1062977070777794724),(598,990910129816936500),(599,131401304367238),(601,1148550408010080308),(603,117107988676660),(612,6788964824610383765556),(613,454893802491289620),(620,128108541542441),(632,1148557009576845537),(634,76168451630363331237691444),(636,10000318516),(639,140754468642868),(645,77077913330979720786182196),(647,5172633493308612027649046307143830),(648,9408979020803647176756),(652,7583957033),(653,140199410892852),(658,828757999954894900),(659,139102516609076),(660,139100570148916),(661,1148557009375518772),(664,5192928284428498146678623201722557),(668,77077138351539348116217908),(669,9408979020804250853428),(670,9408839394920943370390),(674,68917036679086797603905577),(678,1148548762098712766),(680,1112490274037334068),(684,1153061708313092311),(687,9297717512285738139702),(688,69822218027972258880102425),(692,140202833830103),(693,8389435460),(694,68725651447868),(695,562982942461566996),(696,959349193935314996),(697,8892375604548789968948),(698,77380661420849021798768812),(700,1148550411231813822),(704,9002812843821622140980),(708,73752924452052736723288116),(713,77077913263409231419187252),(716,7859236316688711581841),(719,609138438975003871652071530521),(720,118206493655092),(722,9445746396615620690065),(723,1867861),(725,5192928283521803781967651052036128),(729,1153060608667254972),(731,382838957366747161),(744,1153061708313116862),(745,1135032458745126981),(757,88255274414892394825711620),(758,463918594066292761),(763,9076838540037728886919),(764,3350805),(765,53330475032593),(769,55617340012335922936791142),(771,1022438075987558469),(776,1148518522240155798),(777,1148557008704381135),(780,9445872499604612448308),(784,63778452840489),(785,9408979015306290380975),(787,1024053),(788,8389435452),(815,1153061708514320556),(820,1966121),(827,959350293513273368),(877,1157565307067269232),(882,6936754982421592703109),(887,1153061708313116883),(888,140202833862860),(892,34088551882774),(894,1134975833359523925),(895,9408852906269715611798),(896,140202162692249),(899,10268893316),(901,17114325164),(902,1148519072331514006),(919,9408668240540568223894),(921,16912384092),(925,105015844151461),(928,1153060609002676412),(936,140200551833772),(954,16980336855),(955,9335097462319832735908),(956,4279923881266553200681),(957,16980091054),(962,9445881507351677558937),(967,9445818464106941382829),(968,77078319244940828349309135),(969,140204578291884),(970,83015275585544),(973,1148539963320828054),(974,38487470710809),(975,68725986992181),(977,1026920776303419446),(978,8892402629997260054577),(985,6510313489),(989,73753035317191154129543332),(997,8560320698775009263749),(1008,14295687315),(1009,1148553160883421371),(1011,1153061708514443439),(1022,9445818464106941358256),(1023,26391030841369),(1025,7674638264415596716168),(1031,9445881521099733999806),(1036,77380144799408473029337248),(1043,8389361724),(1050,16913170549),(1055,633902377916805766566206816407),(1057,53330877685777),(1058,925713),(1070,8117414159882596286597),(1083,1144039658134085701),(1087,16913301621),(1088,77380144799411771899838671),(1100,62128917086216),(1101,22542538678277),(1103,22542136057876),(1104,6912663593),(1110,1148557009375387838),(1111,1153061709319692351),(1112,9445881522747390746814),(1113,1004420926618452022),(1118,1139548160517644476),(1119,26391030824985),(1120,90712930852889),(1122,77380661434362020106969276),(1125,22542136057878),(1126,16912384060),(1127,925737),(1130,9408965508355497582782),(1133,247720521641435143),(1135,7785455701),(1136,827477),(1137,90712461066248),(1138,3099287203109908037636),(1142,1153061709319749815),(1143,3099287204209620992004),(1147,9408979020803647135934),(1151,1153061709319692471),(1152,1135029716073300092),(1156,77078319285472674971369662),(1157,74357830281905344559308966),(1159,9408979023553701355727),(1166,1148555359436914863),(1172,9335151509363248971948),(1175,73752887684684622807072900),(1194,6493974569610130817159),(1201,1013431426489106636),(1209,55531042029576),(1214,689131017068421254),(1232,53327991848980),(1234,631425893412187144059192475744),(1242,9445881521099398504670),(1248,1153061708514320574),(1249,7305658333200229924999),(1254,1148550411634647238),(1255,9076798002144061571207),(1256,999917878962151559),(1257,562996686356914201),(1258,9076838537839242788999),(1259,9335137996365948010660),(1264,139102651064473),(1267,138554573168781),(1270,1139534415481462938),(1271,69823015346224),(1276,1135039063399170237),(1279,8892253978219376681096),(1282,77380661380308926557970608),(1283,609136020754362200886062203014),(1284,9076798003793396162710),(1290,1148557009375502556),(1296,423386197419933721),(1298,1013422626436186257),(1301,8523251547150365376678),(1302,9408911461862038323398),(1303,9408924972660920205478),(1308,123709689569425),(1311,12819292332),(1312,8302034750497363517593),(1319,1148557009375518910),(1320,10805035056),(1321,1040439),(1322,73753035317191154599231637),(1324,1826943),(1325,8523620439),(1346,633893310382813301946463813784),(1347,843863),(1348,391843406902665236),(1353,139103322218702),(1354,9408924968811555397777),(1362,9408852905719624155286),(1363,9445818456959444689056),(1370,16980353230),(1371,56630687752233),(1373,1067474069577007252),(1383,9076870068535266394247),(1385,463904850171043881),(1386,463901001410486280),(1399,7932928701997742456968),(1400,55531041890345),(1402,53330475089945),(1410,3099363781346339233798),(1415,8389435477),(1420,67102983902946036691419280),(1422,1031445275444158597),(1424,62126567923729),(1433,9408695262138332397718),(1434,1024092),(1454,1677901841),(1458,76171182140351089174904980),(1462,1153061707440685272),(1482,1153060609606852813),(1488,9408979023553701388513),(1489,17593863929873),(1491,1130507972356915350),(1518,1736791)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2749055 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb7441383070b79 0x1dc209842b017a 0xcec0c580230102 0x20c0734077805a) (w 0x18fa040c2fd147e 0x1de017818d00ee 0x20e36f856b0d95 0xf3c24f887f1199)) (q (w 0x28411882c10a9e 0x39c0b7817905be 0x1f451285990102 0x9b424581d706b6) (w 0x10ac2d28445052a 0xb401185df0316 0x21c042408180ee 0xd6c005814b0896))) (q (q (w 0x16940408397073e 0x62c21584450fc2 0x8c00480770bbe 0x21c0384081805a) (w 0x52c2258a85010a 0xe5c07f83fc80e3 0x10bc038835b034e 0x2762e9855e80e3)) (q (w 0x16f435388770105 0x33423e82f1052e 0x28408e8283043a 0x56c0ac815507fa) (w 0x16941c88085091a 0x62c0388455011e 0xb42ef829b0072 0x204004802300ee)))) (q (q (q (w 0xe0c52c848a8073 0x177c0c5842f0a32 0x190414d866d0046 0xe4016864500ee) (w 0x1c6004802f031a 0xe0c24584131669 0x1c422a85190316 0x177c01c86410c86)) (q (w 0x19b4016802300ee 0xbc0c680090536 0x2601781910d76 0x2312011c5dd0859) (w 0xc0e4402d8b1e 0x42c142402f8d12 0x6423540398b0a 0x1de14a80d480e3))) (q (q (w 0x1082040c46113a1 0xf400e40838b0e 0xf62c282ca803b 0xc62042c5db0769) (w 0xd541c9408f81ca 0x2b62c283a68143 0x1692015c2950055 0x15dc01440b38342)) (q (w 0x3362ed820c8053 0x117a067c3f9019d 0x161c2ba40d18b0a 0x34e0cc80d281ab) (w 0xeba06bc58306ad 0x66429c40dd8332 0x39e2eb853081cb 0x19b2079c2550cd9))))) (q (q (q (q (w 0x2dc33640ff84ae 0x40e26a866c816f 0x19b2089c4d10cd9 0x96c336411989a6) (w 0x496128866c823f 0x19b20a0c24f0cd9 0x1bc33641478406 0x1b6036866c80df)) (q (w 0x19b2035c06b0cd9 0x6f4336406580ca 0x546163866c8293 0x19b20aac29b0cd9) (w 0x774336415783b6 0x57e0f1866c82b3 0x19b20b0c1e10cd9 0x70433641638376))) (q (q (w 0x5e614c866c82df 0x19b20bfc20b0cd9 0x83c33641818426 0x69e0f981ec830b) (w 0x72a0dbc1f303dd 0x7cc16641bb83e6 0x7060f982c2837b 0x71e14b81bf0955)) (q (w 0x2c620e5c237034d 0x47430883010186 0x3cc03580a48187 0xa540ec411d80f2) (w 0x61c08e809683b7 0x704240833d0016 0xfac1d4848306f2 0x203c2ea833f0776)))) (q (q (q (w 0x157413a891d1212 0x13d45d385490ab6 0x162c14e870d1666 0x27204bc3010b72) (w 0x1e740e08561000e 0x35c19685570576 0xf4c2c5829d0752 0x196c04b81610602)) (q (w 0x1b6c12487fe813b 0x2742aa8909101e 0x73c180858b0cb6 0x290204ec09702c2) (w 0x162c48485d50982 0x13a41cc85328383 0xdac1ad80c304b2 0x130425f83370272))) (q (q (w 0xeec1f583a90576 0x15542ab85950f26 0x25c0f3809d0382 0x46204bc58b0602) (w 0x154c26184cd034e 0x160204ec9b509f6 0x30e2ab854301c6 0x4e6181850906d5)) (q (w 0x1c2c0b980930dc9 0x86a0b9c0e302da 0x7320d3c0ff024a 0xb7c11141c18bae) (w 0x12440b787ca839b 0xc9c17941dd8226 0x6e00f801a83bf 0xe8413881bf02a5)))))) (q (q (q (q (q (w 0x1afa0f0c29502f2 0x7c410841e383f2 0x3fc0fb41e583ee 0x7b60df84a483cf) (w 0x7be290852d0b99 0x133c0e788e30955 0x1ae20f8c38d0922 0x7ce0e781d1071a)) (q (w 0x3ea0fbc06512a9 0x11e420740fb86de 0xd7c22d41f98d7e 0x139401685ad07ce) (w 0x1a2a016c2930b1e 0xbc435c8ad3134a 0x11642ac88b1136a 0x80e2c7840f0a26))) (q (q (w 0x7045ca82df0a89 0x7e4101835b0e82 0x1afc20783e10b1e 0x109c470869a83f3) (w 0x103c1f0877506b6 0x1dea101c6b70d7e 0x40c07382058a06 0x161410184df04a6)) (q (w 0x39e35f840f03f2 0x80e08c81591215 0x82e34687a306a5 0x12a2106c44d1101) (w 0x281a107c103037e 0x8462c2844f0482 0x83a109c541063d 0x1a9210ec49f09c2)))) (q (q (q (w 0x1e3c10c423195e2 0x1eea10cc4fb06ee 0xd6c284821b02c6 0xf142e885430b2e) (w 0x84211ac4910b9e 0xfcc0a785d106f2 0x258a11bc44f075a 0x8e625b83cb079a)) (q (w 0x15e42e7859506b5 0x8fe2c2844f0477 0x140429b828f09b1 0xe3c1ad424f871e) (w 0x13340228aa484a3 0x13ec3778583013a 0x11622789b50aa6 0x2761ca84e90a69))) (q (q (w 0xd6a07ec0fd05f1 0xfcc125826b1032 0x26613580988497 0x15dc2768163094d) (w 0x956036800a82c7 0x1ec18b425780ce 0x96e178803484b3 0x149212ec0c50d75)) (q (w 0x2384346426b816e 0x1aaa138cab5142a 0x159c1bd427591c2 0xa0e4ff835a84fb) (w 0x12e2eb81030095 0x9f436b42858b4e 0xa261bd86d6850f 0xa162b3825d050a))))) (q (q (q (q (w 0xb7c1d188af0069 0x642d385d704a6 0xa464e0835a851f 0x6412e828f0d5d) (w 0x14a40b842998042 0x11e41fd86370286 0x6412e829902f2 0x50e14281930316)) (q (w 0xdd4111417182f6 0x1bc5774299837e 0x3640bc82990c76 0x1b5c35781790992) (w 0x62c0c9814302e2 0x9c2037c019050a 0x50e1f085d711fe 0x70418080830521))) (q (q (w 0x50e2eb8143005e 0x64446f804b0d55 0x9740a1828f0c9e 0x50e03780190ace) (w 0x2b40b8c02d06b5 0x2b62eb858507c2 0x64402588e10451 0x9740a180ad0c9e)) (q (w 0x12e03780190802 0x1be0c880090c95 0x344385851d11a9 0x71c10785730aa6) (w 0xa1a056c10308c6 0x39a025c6a10096 0x1aea073c6bf0bae 0x2e54378404b8096)))) (q (q (q (w 0x2ae2c785d90156 0x50e2d386d70b0a 0x50c0c9c4670179 0x83e31381438096) (w 0x161434a80ab0415 0x8f412a81448157 0x5e41fb80d9034a 0x12c227820f05d6)) (q (w 0x1f4045835a8417 0x22e51c84170146 0x61c2aa83311549 0x8a62c2844f0a1e) (w 0x28c03d80890435 0xf407e8481082e 0x1614032808b06b2 0x374035827e807b))) (q (q (w 0x11c4227811b0016 0x66c08d82288113 0x1674466408b89f2 0x22411440fd8ace) (w 0x107c51c811c8113 0x22208ec1b30016 0x472044c19b0116 0x3cc01e408b80f6)) (q (w 0x22438582fb0116 0x145a01ec19b08e2 0xf431f4089860a 0x1b5416f80891642) (w 0x12c105865701fa 0x643578143041e 0x2a4c2d9403d8d42 0x2262ed83e109ce))))))) (q (q (q (q (q (q (w 0xd6c10d82d513d9 0xf8401180890a06 0x12ba011c12d026e 0xa7c1c583e3020e) (w 0x176c55385d106b6 0x22622b8579034a 0x1b5a045c1510f09 0x3f6107803d08f2)) (q (w 0xd441ad838f1409 0x4762ed8103037e 0x15a41ad83410109 0x176c0cd81438892) (w 0x12c01e8151889e 0x94207ec0fd0ace 0x11245b6848d083e 0xff422b85db0336))) (q (q (w 0x3f607e80728367 0x8a105ca93087d 0x1a92102c137040a 0xf4102883502a2) (w 0x1a1a102c0fd0096 0x31a045c5db0116 0x48c34c808901ee 0xb84103856f002a)) (q (w 0x1a640e984670d4a 0x5e4135851a802b 0x115c3f380150113 0x8140d985db0116) (w 0x12c01e80fd0d3e 0xf60e7817e802b 0xd6a025c3e11525 0x22e0ce829f0882)))) (q (q (q (w 0x5fa063c0b703cd 0xe7207bc2b3043e 0x29418b822f06c2 0x44c2d3407b80f6) (w 0x8d412d83bc814b 0x86c0b185e30d7e 0x42c231879b0272 0xf4c2c18491035e)) (q (w 0x31432885a7032e 0x3f600a80a50d22 0xc2006c00d0279 0x48c200800d11c2) (w 0x3f434880150962 0x3cc03d400d80e6 0x1cc19d800c80f7 0x151c19284aa801b))) (q (q (w 0x5bc08586ff080a 0x113c32b83f70176 0x124408981af001a 0x4341ad40bb802a) (w 0x184c311856905f6 0x2c3c32d85d9025a 0x2ec227809f0ca6 0x2aa04fc00d002a)) (q (w 0xc2c28b40ab8c4e 0x2ac01885b70022 0x169c36a84b1092a 0x1cc0068015013e) (w 0x4614e8012801b 0x2852006c0250019 0x175c18740258052 0x189c00a84fb0dae))))) (q (q (q (q (w 0x237c3554029801a 0x159c00c80bd004a 0x3420c879f002a 0x6bc04840298052) (w 0x113c4da85530432 0x272018c1eb0bb6 0x172c06a86f101fe 0x160c0b084c50aa6)) (q (w 0x2462ed811909f6 0x27342b684130501 0x1aaa04fc5db0092 0x193c0d2809f0c52) (w 0x119c05e82e113a6 0x24434480310032 0x46401480310032 0x95a006c015001a))) (q (q (w 0xa609f81450202 0x175c016855906b5 0x9bc0a9409187c2 0xa5c1018a550436) (w 0x46424880b1037e 0x11bc09c821a813f 0x1ddc1ad84590766 0x12440df8163035e)) (q (w 0x2942d382930b06 0x29636b8015001a 0x85c07240ab84fa 0x104c42284f70c72) (w 0x295459a81c706ca 0x44c0df8297094e 0x167400680150922 0x29605586bd014a)))) (q (q (q (w 0x2ac05288e10d6d 0x2ae04886d6814b 0x247205dc58309f6 0x3562c182030aa6) (w 0x160c27d80910df9 0x29400680bb0ace 0xafc10d40bb802a 0x6fc14b8a550406)) (q (w 0x3408c84910162 0x852058c0150b06 0x28bc516815905c6 0x60207ec11909f6) (w 0x43608c812502b2 0x524005814d0939 0x31c08685250436 0xcb419e8973009a))) (q (q (w 0x4640bc80d901fa 0x282419b835a81fb 0x2424274817307d2 0x3fc03f80c3045e) (w 0x146c09e82e3016e 0x3f4200846301aa 0x13ec04880b10d6e 0x542c1800d014a)) (q (w 0x1a2a03fc0730176 0x29624880070b3e 0x176414986130415 0x270a058c44f0b06) (w 0xcf40af80650236 0xbc407580d68177 0x15740e782a3054e 0x7640c282630aae)))))) (q (q (q (q (q (w 0x8841158329003e 0x12ac52a836509ee 0x44c0df8297094e 0x842d380150922) (w 0x3400a844f0162 0xa4c278401f80fe 0x2c603f800d002a 0x104c0cd8a551575)) (q (w 0x12ac1b284f7166a 0x44c0df8297094e 0x2f400680150922 0x7c13a807f0162) (w 0x243c0b8401f8032 0x51c04f40b18bb6 0x7ac2c1838d023a 0x16ac0c58164813f))) (q (q (w 0x8b416a82d10bb6 0x14bc0d3836904f6 0xe543fe878f0432 0x2c404f879106b6) (w 0x13ec08c81eb0bb6 0x3400a8583003e 0x3cc12c400d80fe 0x3600686a0802b)) (q (w 0xc0c04681410485 0x27e200fc50902b2 0x19a4006407f86ca 0x2c600488b2813f) (w 0x35e071885d03b1 0x15542ca834706b5 0xa5c049858881c7 0x49c2ff85ea8127)))) (q (q (q (w 0x372076c89b01da 0xc4207ec45d0296 0xedc05e40ff8012 0x140c02081b68237) (w 0x15542ae85d504e6 0xcc401c40418b0a 0x65c0c380970082 0x240434a865b0222)) (q (w 0xd6a01cc5b9115a 0x4240cb84330106 0x161c2c785d70382 0xe434480bd0c9e) (w 0xe406081288073 0x20e45686d08083 0x65204bc8ad0dad 0x175c47b83e1005a))) (q (q (w 0x25c04f402d8b0a 0x1cc2b3837b05e2 0x11241ad40978d76 0x161422782d68183) (w 0x1abc04f85790bb6 0x25e04b801905e2 0x27c0738af50071 0x21c4be4039801a)) (q (w 0xa2c0c3808b13fe 0x1bc319810b0966 0x2434585fb0162 0xc340c5803905c2) (w 0x27c00685b90622 0x20a01cc019012e 0x1b5c527802d15a6 0xb60068097013e))))) (q (q (q (q (w 0x20e2b3803906f6 0x7ec05f81f30d6d 0x45c06c81bc810f 0x155c04381ab03b2) (w 0x228435c89090a86 0xb7c14e809f0106 0xc3401682e10b3a 0x118c01c8097001a)) (q (w 0xe6476868c805b 0x27c2eb825315e2 0x25c006830d05be 0x21e18086948107) (w 0x1c2c043808308ed 0x20e0168463013e 0x10ec0bb835f0665 0x3f406e821701ca))) (q (q (w 0x2c4319870b01b2 0x2434585fb00de 0xc44186818b05c2 0x167404f800d0b72) (w 0xb601680970106 0x22843618af108f1 0x175c2c7800d136a 0x27c1298463013e)) (q (w 0xe3402481ca8107 0xb7c04182888093 0x159c0168097061a 0x7e42eb86be805b) (w 0x1abc01686ba8107 0x2944553402d8032 0x113c04f85db047e 0xb7c01180868117)))) (q (q (q (w 0x25c04f808b061a 0x8ea045c193005a 0x2c622785850bb6 0x176c188818b0285) (w 0x22c2b3844f013e 0x72205fc097005a 0x22c10480bf01fe 0x8c36b408b812e)) (q (w 0x27c04b830d05be 0x2a9c0584023805a 0x38a058c44f0bb6 0xd6a05fc44f0556) (w 0x274113804501f6 0x45c39d81bb042e 0x2fc1fb81bd0836 0x26d410985570b2e))) (q (q (w 0x176c27d81eb0092 0x82405886cd089e 0xa7404f88a10046 0xc3416f83110316) (w 0x25c006802d0116 0x14ec344402380e6 0x32016c019017a 0x15dc07740459142)) (q (w 0x27c02286d10bae 0x1b140fa86cc808b 0x114045c00d0046 0x8600c80210d5e) (w 0x86010827d0d75 0x1a5400380870081 0x64010809f004a 0x2bc431d4025801a)))))))) (q (q (q (q (q (q (q (w 0xd6c27285350732 0x342eb83e10ab2 0x27c27d8023048a 0x10431086c88083) (w 0x159c0128021048e 0x160c0558023001a 0x10604f802109f6 0x94020841d0059)) (q (w 0x6404f8021001a 0x9604f800d0106 0x1de4272830b0821 0x1564178843d06b6) (w 0xf84527809107ba 0x13ec2c182450bae 0x132c1828034805b 0xb436b40358696))) (q (q (w 0x159c0108023013e 0x14aa016c00d004a 0x2f40248233006a 0x8c04f802d0236) (w 0xa7400c80210962 0x34041800d004a 0x8635d827d013e 0x9634a8ba10d19)) (q (w 0x113c50a80590c85 0x176c122824f085e 0x334011800d048e 0x1b22016c021013e) (w 0x113c2ed802d0072 0x27c0108585004a 0x4dc26786c8804b 0x27c01284fb0062)))) (q (q (q (w 0x3c405e40258042 0x6404f80250d56 0x22a012c8e10042 0x8404f804b142a) (w 0x89c08b402d8dae 0x6f429a80d1090a 0x1b241188a950736 0x84c26785570c86)) (q (w 0x13ec01889b5026e 0xa742ed8245005a 0x91c2278585004a 0x27c0108023001a) (w 0x159c0a8400d8326 0x1cc010800d013e 0x1a4141400d8d42 0x1c0400640218b26))) (q (q (w 0xd243ca853c8047 0x1ac0054025865a 0x1614013402d80ca 0x97401ac17b004f) (w 0x6c0a24039801a 0x7840b5800b02ba 0x12b40708179139e 0xa541d6858507ea)) (q (w 0x2c03e81f68037 0x195a020c40b06b6 0x6e00680390036 0x3201ac0350019) (w 0x6641324045804e 0x16619380ac8097 0x19612e80450dad 0x15c477802504f1))))) (q (q (q (q (w 0x16141dc81310266 0x18ca02bc00d075a 0xc6c005804d0402 0xd9c19181a700ae) (w 0x11bc019831506ba 0x87421a849308f6 0xa541d6858506b6 0x11c400681a90d1e)) (q (w 0x1a60cc8592809b 0xcc02b805b0c66 0x11c402683390016 0x341d685850d1e) (w 0x47c0cc80408067 0xd6c10e863b009b 0x1ce14a81a908e2 0x158c3998413009d))) (q (q (w 0x164034863a809f 0x1cc19c84710016 0xd3402b805b009e 0x11400683ad0b0a) (w 0x97403281910066 0x18e2019c0390036 0x11c402b805b009a 0xd3400682950352)) (q (w 0x47c02040458d16 0x62c00e828b0352 0x3414a8123008a 0x16c03486388083) (w 0xce423880570016 0xd342c2800d075a 0xa2c2c9800a808b 0xce4022818b003a)))) (q (q (q (w 0x1614019868b0082 0xe4091800d075a 0x196a00dc25d0036 0x161405c401d8e02) (w 0x9741f983ad0422 0x63c5d14033801a 0x18e405d80d28083 0x10dc48e877b108a)) (q (w 0xcc2c780c50d7a 0x23a022c17b001a 0xd1c006813d0352 0x11401983ad07e6) (w 0xc8c1ad4045801a 0x6a419a847b0016 0xeb42c289d508e2 0x13600680450066))) (q (q (w 0x1ac03c80f30135 0x4541c0800b04be 0xce40b6817d0e16 0x161419b83f10a0e) (w 0xeb4026850706d6 0x8e2026c00d0066 0xeb41f98241068e 0xcc022804d052a)) (q (w 0xd601a8033801a 0x24240d7816706b5 0x2c0ed80c30ab6 0x275423881a905c6) (w 0x2dc2228585075a 0x46406a87e30436 0x161401a801b09f6 0x440068033004e)))))) (q (q (q (q (q (w 0x5b411b401187a6 0x6c08c80308037 0x442ed80610496 0x4600685850066) (w 0x149a00dc0230cad 0x236c02b4023837a 0x9e008805f0322 0xa3406485f90c2d)) (q (w 0x15c05380250002 0x1bc44f83451196 0x341d683b90b0a 0x15424a805f0246) (w 0x6c013801107a6 0x192a000c6bb0072 0xeb41208695019e 0x4b400e401b87e6))) (q (q (w 0x3ac00d86f905e2 0x189c006800100c2 0xc541b9812e8037 0x4400d879d00be) (w 0xcb403080eb07e6 0x342c28001029e 0x2bc000800d0362 0x62318001001a)) (q (w 0x1b62008c1a313fd 0xf6c051401b8002 0x27fc1ec819913fe 0x294c009401d823e) (w 0x760cc801c804b 0xdc2013c113094d 0x176c060403188c2 0xd6a019c19b010a)))) (q (q (q (w 0x17741eb8037041a 0x111c22683c6806b 0xd61f98429006a 0x123201bc0810015) (w 0x150c1e840399472 0x12442be8026808b 0x10ac0d48032804f 0x13612b813a8067)) (q (w 0x15e4280878f0ea1 0x1561d8800a809f 0x1b6202bc2670da1 0xae202cc01314a6) (w 0x4357405b82ae 0x1c4032c05900c3 0x6e414640698c4e 0x14541c4863e80d7))) (q (q (w 0x1ae093806a80df 0x1972032ca8700c9 0x1ce327800114a6 0x1e636980010d59) (w 0x2cc0eb80a106b5 0x1b0203ec39b0856 0xca040c6a90002 0x6c357403388ae)) (q (w 0xbe01786948037 0xe3c087804f0091 0x1262ed83c1099e 0x13e35880010db9) (w 0x1ac2041c1411005 0x34353408581e2 0xd6a045c033010f 0x127a048c24d0b32))))) (q (q (q (q (w 0x1b4a04bc57d0256 0x1b5a04dc6cb0642 0xc357409d93c2 0x13fa04ec09d0dae) (w 0xb1445e409f8bc2 0x5c03540a180d2 0x32c44f832f0262 0x24c28d401780be)) (q (w 0x275c2a980a080d7 0x1a40df84df0206 0x1ce00180728127 0x27e0348469013d) (w 0x6c403485e10c31 0x1a4000809f0147 0x1b5c23386d70126 0x27e14e80228127))) (q (q (w 0x3e42d040ab80d2 0xeb419380310752 0x1a41368a3f0b1a 0xc6136804305de) (w 0x1cc325867700d2 0x1ce04e86d700d2 0x2d401880690045 0x24c0398191113e)) (q (w 0x8e034809d0dae 0x128424d87a5117d 0xc5424f85050356 0xbbc212892903b6) (w 0x137c14b8437058a 0x227c05a80690086 0x1a2c034826d0012 0x8c04e80350156)))) (q (q (q (w 0xc636b809300e6 0x1b5c03480010145 0x282011c0310046 0x227c05a8437008a) (w 0xc32780930322 0x8c1ff86d709be 0xf22018c469013a 0x226418a8437088a)) (q (w 0x1ac423483ff00be 0x8c32780930062 0x1a404e86d70006 0x1b5c04e809e8063) (w 0x76a01ac0690126 0x1a422282c51182 0x92401a802f04da 0x193c01886a9010a))) (q (q (w 0xc04e80930046 0x1ae2011c0690dae 0x1a42b8402f8362 0x11cc2a78ace8063) (w 0xfe42158b1d07de 0x12aa01ac0690922 0xa5c089802700fe 0x1a40df80230b3a)) (q (w 0xb7c2b188cc8087 0x6fc11180230b3a 0x1ce034817901c2 0x46132801107b1) (w 0x4203fca3906f9 0x1c1c018800b00c6 0x65c07084b30042 0x7c2008c0690352))))))) (q (q (q (q (q (q (w 0x17442186d9062a 0x18fa010c069052e 0x1b3401086d90022 0x1cc062801b156e) (w 0x17dc035402194a6 0xfbc06f84730aba 0xfe41bf835b0856 0x160c24882d901c2)) (q (w 0x13f401a406380d2 0xdfc1ad86d3099e 0x1a416c80e107f2 0x18f201acab7036a) (w 0x1b3c22981d500fe 0xe4322406b8da6 0x177c0ea819f0132 0xb64011859d0dba))) (q (q (w 0x1a407083f906fe 0xe403186ba8073 0xdfc1ad8ab700d6 0xd416c80e107f2) (w 0x1cc00d80210d76 0x8632b806914a6 0xa2c072802d0105 0x68422b84450856)) (q (w 0x11c0f4403580d2 0x24740c383850242 0xa2c0728303011a 0x68422b84450856) (w 0x2c14020403980d2 0x106034831b081a 0x14fa00dca530035 0x14c13488e50756)))) (q (q (q (w 0x6444d08131001e 0x3e03480f50ac6 0x8400d83b90046 0xcc35a401b8d76) (w 0x294c023c0690362 0x18e0fb800a80a7 0x1a402981b10d61 0xbc40ba40538036)) (q (w 0x2341308243065a 0x138c28e821b02b2 0x191404d86d300fa 0x111415f8033034e) (w 0x40c0df8297092a 0x2a1c07a8b5d00d2 0x884031406b94a6 0xd944f384f700ee))) (q (q (w 0x9c0ee8043038e 0x68436784910226 0x16745ae8641150e 0x1ac01180f5037e) (w 0x6c010805300d2 0xd651c803480a7 0x1ad403a81a90c6e 0x1a40d8842b0336)) (q (w 0x2d92035c02500c7 0x167424880270086 0x1a422281bf0046 0x18f40d480348047) (w 0x10ac0cd80230da6 0x294c54380f516ba 0x6c029806b0a26 0x16f403c401b8042))))) (q (q (q (q (w 0x4c407681d10542 0x8e034805f113e 0x3b40e7838d0db1 0x294c02f889f0262) (w 0x8e03484950046 0x8e0118a53009d 0x11a013c02f0d59 0xbe0c886bb004a)) (q (w 0xbc35881b10d79 0x8e03480230322 0xb7c22288c10445 0x1a401182490626) (w 0x17c56a8026805f 0x9e03482490042 0x2044f784450399 0xe40d6404380d2))) (q (q (w 0x6c4111863705be 0x6ac0218069088a 0x6440138491117e 0x8c124802f031a) (w 0x48c00d829d037a 0x294c36940238042 0x9e2f686b90066 0x1b042c184fb0149)) (q (w 0x1b62017c069099e 0x9c529802f0092 0x9e1df819107a6 0x124401c8a530db9) (w 0x9c32086bd0d9e 0x6341e98123053a 0x233c2f683bf0322 0x48c14e81bd0046)))) (q (q (q (w 0xf0a00dc01b0042 0x11c401b402180d2 0xbcc0ef83f5012e 0x1a4357864b01c2) (w 0x195c03482768047 0x8e00d86af0046 0x1cba013c01b0d21 0x71452d86d90212)) (q (w 0x1a41368403054a 0x8c01386bb0cae 0x1a415280da8047 0xa5c01380230cae) (w 0x2114319402380d2 0x55422281ec805f 0x73c010403380d2 0x4e00d80128043))) (q (q (w 0x1a400480170d99 0x4c24a83b9000e 0x1a401180270066 0x2c03681e4800f) (w 0x1c00680588027 0x6e034804a802f 0x54a011c069022d 0x1a40c1402780d2)) (q (w 0xde03481c28067 0x1112021c06903b1 0x1a4074404980d2 0x14e03482948097) (w 0x9ba02cc06904d9 0x1a4171406b80d2 0x1d603482ec80e7 0x11da03bc06905e9)))))) (q (q (q (q (q (w 0x1a423f407d80d2 0x20603483a080ff 0x12ca041c069090d 0x1a4285408580d2) (w 0x24e0348510811b 0xb9204bc0690a35 0x1a4152409980d2 0x27603480d88137)) (q (w 0xaa04fc06901c1 0x1a42c9402b80d2 0x28e03480e48143 0x5e2052c0690aa1) (w 0x1a40a440ab80d2 0x260348008815b 0x2da057c06902a9 0x1a404440b180d2))) (q (q (w 0x2ce03480c68113 0x35a05bc06903b5 0x1ac10d406980d2 0x5c0038bdc80d7) (w 0x12c0568026800f 0xd9c20b401780a6 0x1c002832b0152 0x2cc03580828097)) (q (w 0xc2035c119021a 0x19c02a800b026a 0x19e029806b00da 0x6ea054c1ab016d) (w 0x1574497407780ee 0x2e600386c48167 0xa205dc05301b5 0xa60cf83f9013e)))) (q (q (q (w 0x2a2038c0710049 0x124466849905be 0x2e42ce80590aca 0x1c43508a530d22) (w 0x2ea00cc0250032 0x8940dd40258136 0x14c0b48069016e 0x1fc2ae80070092)) (q (w 0x1c03b802680d3 0x193c000865c80e3 0x24a03bc0190156 0x197c21b835b08ba) (w 0x1f621385d700fa 0x640318047009d 0xa601486ba808f 0x65c04e80310099))) (q (q (w 0x16417f805a8063 0x20a026c587015e 0x13602680af00b2 0x13a02dc0190db1) (w 0x18dc036884500d6 0x224018801f0e0e 0x19403c864f00ee 0x6402d8001001a)) (q (w 0x7bc01e82a680c7 0x264052826309ae 0x1b405680170026 0x41c080830301d6) (w 0x2ac04480310e0e 0x19a009c007013e 0x1c006809f0156 0x56441f8138802f))))) (q (q (q (q (w 0x22401883030a12 0x2ac00980170bc6 0x34031800308d2 0x34055802900b6) (w 0x7c051400380b6 0xe00186568027 0x224349801f005d 0xc347864b002e)) (q (w 0x1ea001c05b00ca 0x7404b80730162 0x18dc0cc802d003e 0x644040834d0082) (w 0x11c0d486a907fe 0x1e4091800d0772 0x64003800100ca 0xc02d80010d12))) (q (q (w 0x1ae401a863c802f 0x15c0d4800f16ba 0x3d400683b90002 0x288420383de801f) (w 0x3d408c82a9087a 0x24400a8096803b 0xb7c0cc802d003e 0x20402486290c72)) (q (w 0xffc0f186b716ba 0x3400b80010246 0x56003800300b6 0x2d74009806f0c81) (w 0x7407a80490856 0x31400a800d001e 0x16c032800f003a 0x1a44001801701ea)))) (q (q (q (w 0x1b4c026800c8007 0xec1f6400f8032 0x2c4011802701ee 0x16c006875100a6) (w 0x3c0b086031456 0xc057805900ca 0x12c00540038032 0x1c040802b0792)) (q (w 0x6c4ff83d88017 0x3e0d48199010a 0x7fa009c0730121 0x91c42184130c0e) (w 0xc02e87b3070e 0x24bc01f8104802b 0x5e003805300aa 0x160c27d80150c7d))) (q (q (w 0x5602486bb0d9a 0x13ec19a80a1002d 0xffc32a800b0b06 0x664042800f037a) (w 0x402480150022 0x16c0308ab70006 0x1a2005c6910006 0x195a007c003000e)) (q (w 0x2e02d800b00ea 0x1c02980b300e1 0x56c0c440118006 0x23404b8037012a) (w 0xcc09084650e16 0x44002802b011e 0x20402980490256 0x41ff81bd000e))))))))) (q (q (q (w 0x2c02d80030246 0x10c16f88cc800b 0x21fc0e781fd0356 0x4c4075807d0c22) (w 0x16c029889f016a 0x2402c800b00be 0x21c0038003000a 0x6402740058032)) (q (w 0x141c2848012800f 0x1600286d48017 0x64002808b00b5 0x11448e80728023) (w 0x1b3c22b842b001e 0x27c1fc819f156e 0x6436e8659000e 0xc0c2a640078006))) (q (q (w 0x10ac01c80a30016 0x19045448457016a 0x1b3c0988b5d0316 0x13c0de85ed01ea) (w 0x17c09186dd0002 0x640018693000e 0x3ac01086108003 0x4cc0988051014e)) (q (w 0x24012865900be 0x1a8c027800100b2 0xc00280110dba 0xee400188cf0032) (w 0x4006805a8003 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1.H3 := by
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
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
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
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
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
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
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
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
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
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
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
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
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h14 h15 h28 h32 h33 h36 h44 h52 h53 h59 h60 h64 h78 h79 h96 h100 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u22 := (R u53 (R u21 Z1048 21) 53)
  have u23 := (R u53 (R u21 Z1052 21) 53)
  have u29 := (R u53 (R u21 Z1057 21) 53)
  have u37 := Z1871
  have u101 := Z1872
  have u38 := (R u53 (R u37 Z1876 37) 53)
  have u39 := (R u53 (R u37 Z1880 37) 53)
  have u45 := (R u53 (R u37 Z1885 37) 53)
  have u117 := (R u53 Z2700 53)
  have u54 := (R u53 (R u37 (R u21 Z2710 21) 37) 53)
  have u55 := (R u53 (R u37 (R u21 Z2716 21) 37) 53)
  have u49 := (R u53 (R u37 (R u21 Z2719 21) 37) 53)
  have u61 := (R u53 (R u37 (R u21 Z2720 21) 37) 53)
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
  have u17 := (R u53 Z4005 53)
  have u81 := (R u53 Z4007 53)
  have u97 := (R u53 Z4093 53)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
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
  have good : Claims4 f s2749055 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R (R Z1015 u28 28) u52 52) u148 148),(R (R Z2275 u100 100) u124 124),Z3489⟩,⟨(R u78 Z291 78),(R (R Z1310 u28 28) u154 154),Z2478,Z4046⟩,⟨(R u79 Z539 79),(R u79 Z1598 79),Z2840,(R u79 Z539 79)⟩,⟨(R u79 Z772 79),Z2009,(R u121 Z2982 121),(R u79 Z772 79)⟩⟩,⟨⟨(R u65 Z66 65),(R u85 Z1106 85),Z2361,Z3756⟩,⟨Z403,Z1358,Z2583,(R u53 Z4118 53)⟩,⟨Z562,Z1755,Z2892,Z562⟩,⟨(R u79 Z812 79),(R Z2062 u100 100),(R (R (R (R Z3180 u54 54) u61 61) u64 64) u190 190),(R u79 Z812 79)⟩⟩,⟨⟨(R u65 Z126 65),(R u85 Z1171 85),(R (R (R Z2404 u15 15) u39 39) u45 45),Z3914⟩,⟨Z475,Z1393,Z2639,Z4140⟩,⟨Z615,(R (R Z1814 u97 97) u100 100),(R u121 Z2930 121),Z615⟩,⟨Z925,(R (R Z2141 u44 44) u170 170),Z3239,Z925⟩⟩,⟨⟨Z162,(R Z1234 u96 96),(R u79 Z2426 79),Z4018⟩,⟨Z501,(R u32 Z1513 32),Z2791,Z501⟩,⟨(R u78 Z719 78),(R u101 Z1934 101),Z2946,(R u78 Z719 78)⟩,⟨Z971,Z2200,(R (R Z3315 u96 96) u124 124),Z971⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1035,(R u101 Z2316 101),Z3498⟩,⟨Z332,Z1325,Z2484,Z4055⟩,⟨(R u79 Z544 79),(R u32 Z1614 32),Z2850,(R u79 Z544 79)⟩,⟨(R u79 Z776 79),(R u36 Z2030 36),(R u121 Z3039 121),(R u79 Z776 79)⟩⟩,⟨⟨(R u65 Z70 65),(R u85 Z1110 85),Z2367,Z3866⟩,⟨(R u1 Z414 1),(R (R (R Z1366 u28 28) u59 59) u155 155),Z2590,Z4124⟩,⟨Z570,(R (R Z1760 u97 97) u100 100),Z2901,Z570⟩,⟨Z821,(R u57 Z2074 57),Z3193,Z821⟩⟩,⟨⟨(R u65 Z130 65),(R u32 Z1200 32),Z2411,Z3923⟩,⟨(R Z484 u14 14),Z1434,Z2644,Z4146⟩,⟨(R u79 (R u78 Z647 78) 79),(R u36 Z1825 36),(R u121 Z2934 121),(R u79 (R u78 Z647 78) 79)⟩,⟨(R Z930 u81 81),Z2165,Z3257,(R Z930 u81 81)⟩⟩,⟨⟨Z178,(R u57 Z1251 57),Z2435,Z4026⟩,⟨Z505,(R u78 Z1543 78),Z2795,Z505⟩,⟨(R u78 Z723 78),(R u101 Z1939 101),(R u60 (R u57 Z2950 57) 60),(R u78 Z723 78)⟩,⟨Z981,Z2218,Z3319,Z981⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1039,Z2325,Z3560⟩,⟨(R u79 Z343 79),Z1335,(R u121 Z2516 121),(R u53 Z4059 53)⟩,⟨Z548,(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160),(R Z2856 u117 117),Z548⟩,⟨(R u32 Z796 32),Z2046,(R u121 Z3137 121),(R u32 Z796 32)⟩⟩,⟨⟨(R u1 Z91 1),(R u85 Z1156 85),(R u78 Z2371 78),Z3901⟩,⟨(R u65 Z450 65),Z1375,Z2594,Z4129⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R u36 Z1774 36),Z2907,(R (R (R Z590 u28 28) u44 44) u140 140)⟩,⟨Z903,(R u121 Z2100 121),Z3207,Z903⟩⟩,⟨⟨Z149,Z1215,(R u79 Z2415 79),Z3931⟩,⟨(R u78 Z491 78),(R u85 Z1475 85),Z2677,Z4152⟩,⟨(R u78 Z702 78),(R (R (R (R u36 Z1843 36) u44 44) u52 52) u164 164),(R u121 Z2938 121),(R u78 Z702 78)⟩,⟨Z945,Z2169,Z3261,Z945⟩⟩,⟨⟨(R Z192 u100 100),(R u121 Z1271 121),(R (R (R Z2456 u44 44) u64 64) u176 176),Z4032⟩,⟨Z520,Z1553,Z2799,Z520⟩,⟨(R u79 Z761 79),(R u101 Z1986 101),(R u57 Z2954 57),(R u79 Z761 79)⟩,⟨(R Z988 u81 81),Z2222,Z3328,(R Z988 u81 81)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u85 Z1066 85),(R (R (R Z2354 u14 14) u38 38) u45 45),Z3694⟩,⟨(R Z379 u136 136),Z1339,(R (R (R (R Z2563 u49 49) u52 52) u54 54) u178 178),Z4114⟩,⟨(R u79 Z555 79),(R u36 Z1727 36),(R (R (R (R Z2884 u52 52) u55 55) u64 64) u184 184),(R u79 Z555 79)⟩,⟨(R u79 (R u78 Z805 78) 79),Z2053,(R u121 Z3150 121),(R u79 (R u78 Z805 78) 79)⟩⟩,⟨⟨(R u1 Z104 1),(R u85 Z1167 85),(R u78 Z2375 78),Z3909⟩,⟨Z463,Z1389,(R (R (R (R Z2620 u49 49) u55 55) u59 59) u179 179),Z4134⟩,⟨Z610,Z1809,Z2911,Z610⟩,⟨Z921,Z2117,Z3211,Z921⟩⟩,⟨⟨Z158,Z1224,Z2420,Z3936⟩,⟨(R u78 Z497 78),(R u85 Z1490 85),(R (R Z2697 u100 100) u124 124),(R u53 Z4160 53)⟩,⟨(R u78 Z706 78),(R u101 Z1895 101),(R u121 Z2942 121),(R u78 Z706 78)⟩,⟨(R (R Z962 u17 17) u23 23),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3293,(R (R Z962 u17 17) u23 23)⟩⟩,⟨⟨Z285,Z1293,Z2466,Z4041⟩,⟨Z532,Z1592,(R Z2804 u117 117),Z532⟩,⟨(R u79 Z765 79),(R u101 Z1996 101),(R u121 Z2978 121),(R u79 Z765 79)⟩,⟨Z1001,Z2262,Z3420,Z1001⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z1020,(R u101 Z2307 101),Z3493⟩,⟨(R u78 Z293 78),(R (R Z1311 u28 28) u154 154),Z2480,Z4048⟩,⟨Z541,(R u79 Z1599 79),Z2841,Z541⟩,⟨(R u79 Z773 79),Z2011,(R u121 Z3036 121),(R u79 Z773 79)⟩⟩,⟨⟨(R u65 Z67 65),(R u85 Z1107 85),(R u78 Z2362 78),Z3757⟩,⟨Z404,(R (R (R Z1363 u28 28) u59 59) u155 155),Z2586,Z4120⟩,⟨Z565,Z1756,Z2893,Z565⟩,⟨(R u78 Z814 78),(R Z2063 u100 100),(R (R (R Z3181 u61 61) u64 64) u190 190),(R u78 Z814 78)⟩⟩,⟨⟨(R u65 Z127 65),Z1180,(R (R (R Z2406 u15 15) u39 39) u45 45),Z3916⟩,⟨Z479,Z1422,Z2641,Z4141⟩,⟨Z616,(R (R Z1815 u97 97) u100 100),(R u121 Z2931 121),Z616⟩,⟨Z926,(R (R Z2143 u44 44) u170 170),Z3247,Z926⟩⟩,⟨⟨Z172,Z1235,(R u79 Z2427 79),Z4023⟩,⟨(R u78 Z502 78),(R u78 Z1532 78),Z2792,(R u78 Z502 78)⟩,⟨(R u78 Z720 78),(R u101 Z1936 101),(R u60 (R u57 Z2947 57) 60),(R u78 Z720 78)⟩,⟨Z972,Z2205,(R (R Z3316 u96 96) u124 124),Z972⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z1036,(R u101 Z2317 101),Z3500⟩,⟨Z333,Z1326,Z2485,Z4056⟩,⟨(R u79 Z545 79),(R u32 Z1620 32),Z2851,(R u79 Z545 79)⟩,⟨Z777,Z2031,(R u121 Z3040 121),Z777⟩⟩,⟨⟨(R u65 Z71 65),(R u85 Z1111 85),(R u78 Z2368 78),Z3868⟩,⟨(R u65 Z434 65),Z1369,Z2591,Z4125⟩,⟨Z576,(R (R Z1761 u97 97) u100 100),Z2902,Z576⟩,⟨Z883,(R u57 Z2080 57),Z3199,Z883⟩⟩,⟨⟨Z139,Z1201,(R u79 Z2412 79),Z3924⟩,⟨(R u78 Z486 78),(R (R Z1442 u96 96) u124 124),Z2645,Z4147⟩,⟨(R u79 (R u78 Z648 78) 79),(R u36 Z1831 36),(R u121 Z2935 121),(R u79 (R u78 Z648 78) 79)⟩,⟨(R Z932 u81 81),Z2166,Z3258,(R Z932 u81 81)⟩⟩,⟨⟨Z179,(R (R Z1256 u17 17) u29 29),Z2437,Z4027⟩,⟨Z512,Z1544,Z2796,Z512⟩,⟨(R u79 Z753 79),(R u101 Z1941 101),(R u57 Z2951 57),(R u79 Z753 79)⟩,⟨Z982,Z2219,Z3323,Z982⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1040,Z2329,Z3610⟩,⟨(R u79 Z344 79),Z1336,(R (R (R Z2537 u81 81) u97 97) u117 117),Z4061⟩,⟨(R u79 Z550 79),(R (R (R u32 (R Z1632 u28 28) 32) u64 64) u160 160),Z2859,(R u79 Z550 79)⟩,⟨(R u32 Z797 32),Z2047,(R u121 Z3138 121),(R u32 Z797 32)⟩⟩,⟨⟨(R u1 Z92 1),(R u85 Z1157 85),Z2372,Z3902⟩,⟨Z455,Z1384,(R (R (R (R (R Z2615 u49 49) u52 52) u55 55) u59 59) u179 179),Z4131⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R u36 Z1775 36),Z2908,(R (R (R Z591 u28 28) u44 44) u140 140)⟩,⟨(R (R Z906 u17 17) u22 22),(R u121 Z2102 121),Z3208,(R (R Z906 u17 17) u22 22)⟩⟩,⟨⟨(R u36 Z150 36),Z1218,Z2416,Z3932⟩,⟨(R u78 Z492 78),(R u85 Z1482 85),Z2680,Z4153⟩,⟨(R u78 Z703 78),(R (R (R (R u36 Z1844 36) u44 44) u52 52) u164 164),(R u121 Z2939 121),(R u78 Z703 78)⟩,⟨Z956,Z2170,Z3262,Z956⟩⟩,⟨⟨(R Z193 u100 100),(R u121 Z1274 121),(R (R (R Z2458 u44 44) u64 64) u176 176),Z4033⟩,⟨Z521,(R u32 Z1560 32),(R Z2801 u117 117),Z521⟩,⟨(R u79 Z762 79),(R u101 Z1987 101),(R u57 Z2955 57),(R u79 Z762 79)⟩,⟨Z989,Z2250,Z3352,Z989⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2356,Z3743⟩,⟨Z400,Z1340,(R (R (R Z2565 u49 49) u52 52) u178 178),Z4115⟩,⟨(R u79 Z556 79),(R u36 Z1728 36),(R (R (R (R Z2885 u52 52) u54 54) u64 64) u184 184),(R u79 Z556 79)⟩,⟨(R u79 (R u78 Z807 78) 79),Z2057,(R Z3155 u117 117),(R u79 (R u78 Z807 78) 79)⟩⟩,⟨⟨(R u65 Z116 65),(R u85 Z1168 85),Z2376,Z3910⟩,⟨Z469,Z1390,Z2626,(R u53 Z4135 53)⟩,⟨Z612,Z1810,(R u57 Z2918 57),Z612⟩,⟨Z922,Z2135,(R (R (R (R (R Z3232 u55 55) u59 59) u61 61) u64 64) u191 191),Z922⟩⟩,⟨⟨(R u36 Z159 36),Z1227,(R u79 Z2421 79),Z3938⟩,⟨(R u78 Z498 78),(R u85 Z1493 85),(R (R Z2698 u100 100) u124 124),Z4163⟩,⟨(R u78 Z707 78),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u121 Z2943 121),(R u78 Z707 78)⟩,⟨Z967,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3298,Z967⟩⟩,⟨⟨(R u78 Z287 78),Z1294,Z2467,Z4042⟩,⟨(R Z533 u15 15),(R u79 Z1595 79),Z2837,(R Z533 u15 15)⟩,⟨(R u79 Z766 79),(R u101 Z1997 101),(R u121 Z2979 121),(R u79 Z766 79)⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R (R Z2270 u100 100) u124 124),Z3427,(R (R (R Z1011 u28 28) u52 52) u148 148)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1024,(R u101 Z2310 101),Z3495⟩,⟨(R Z296 u69 69),(R (R Z1312 u28 28) u154 154),Z2482,Z4049⟩,⟨Z542,(R u32 Z1608 32),Z2842,Z542⟩,⟨(R u79 Z774 79),(R u36 Z2028 36),(R u121 Z3037 121),(R u79 Z774 79)⟩⟩,⟨⟨(R u65 Z68 65),(R u85 Z1108 85),(R u78 Z2365 78),Z3823⟩,⟨Z405,(R (R (R Z1364 u28 28) u59 59) u155 155),Z2588,Z4122⟩,⟨Z566,Z1757,Z2895,Z566⟩,⟨(R u78 Z816 78),Z2064,Z3188,(R u78 Z816 78)⟩⟩,⟨⟨(R u65 Z128 65),Z1182,(R (R (R Z2408 u15 15) u39 39) u45 45),Z3917⟩,⟨(R Z480 u14 14),Z1423,Z2642,(R u53 Z4142 53)⟩,⟨Z617,(R u36 Z1819 36),(R u121 Z2932 121),Z617⟩,⟨Z927,Z2152,Z3251,Z927⟩⟩,⟨⟨Z173,(R u57 Z1239 57),(R u79 Z2428 79),Z4024⟩,⟨(R u78 Z503 78),Z1533,Z2793,(R u78 Z503 78)⟩,⟨(R u78 Z721 78),(R u101 Z1937 101),(R u60 (R u57 Z2948 57) 60),(R u78 Z721 78)⟩,⟨Z979,Z2214,Z3317,Z979⟩⟩⟩,⟨⟨⟨Z35,Z1037,(R u101 Z2320 101),Z3505⟩,⟨(R u79 Z334 79),Z1328,Z2486,Z4057⟩,⟨Z546,(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),Z2852,Z546⟩,⟨(R u32 Z794 32),(R (R Z2035 u38 38) u39 39),(R u121 Z3041 121),(R u32 Z794 32)⟩⟩,⟨⟨Z87,(R u85 Z1112 85),Z2369,Z3895⟩,⟨(R u65 Z441 65),Z1372,Z2592,Z4126⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),Z1765,Z2903,(R (R (R Z588 u28 28) u44 44) u140 140)⟩,⟨Z898,(R u121 Z2093 121),Z3205,Z898⟩⟩,⟨⟨Z141,(R u32 Z1202 32),Z2413,Z3929⟩,⟨Z488,(R (R Z1445 u96 96) u124 124),Z2646,(R u53 Z4148 53)⟩,⟨(R u78 Z650 78),(R (R (R (R u36 Z1839 36) u44 44) u52 52) u164 164),(R u121 Z2936 121),(R u78 Z650 78)⟩,⟨(R Z934 u81 81),Z2167,Z3259,(R Z934 u81 81)⟩⟩,⟨⟨Z181,(R u121 Z1265 121),Z2439,(R u53 Z4028 53)⟩,⟨Z515,(R u78 Z1545 78),Z2797,Z515⟩,⟨(R u79 Z756 79),Z1957,(R u57 Z2952 57),(R u79 Z756 79)⟩,⟨(R Z983 u81 81),Z2220,Z3325,(R Z983 u81 81)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1041,Z2341,Z3613⟩,⟨(R u79 Z346 79),Z1337,Z2541,Z4063⟩,⟨(R u79 Z551 79),Z1712,(R (R (R (R (R Z2880 u52 52) u54 54) u55 55) u64 64) u184 184),(R u79 Z551 79)⟩,⟨(R (R Z799 u14 14) u15 15),Z2051,(R u121 Z3143 121),(R (R Z799 u14 14) u15 15)⟩⟩,⟨⟨(R u1 Z102 1),(R u85 Z1159 85),(R u78 Z2373 78),Z3907⟩,⟨Z459,Z1385,(R (R (R (R (R Z2616 u49 49) u52 52) u55 55) u59 59) u179 179),Z4132⟩,⟨Z600,Z1785,Z2909,Z600⟩,⟨(R (R Z908 u17 17) u22 22),(R u121 Z2106 121),Z3209,(R (R Z908 u17 17) u22 22)⟩⟩,⟨⟨Z155,Z1220,(R u79 Z2417 79),Z3933⟩,⟨Z495,(R u85 Z1487 85),Z2686,(R u53 Z4154 53)⟩,⟨(R u78 Z704 78),(R u101 Z1889 101),(R u121 Z2940 121),(R u78 Z704 78)⟩,⟨(R (R Z957 u17 17) u23 23),Z2183,Z3263,(R (R Z957 u17 17) u23 23)⟩⟩,⟨⟨Z247,(R u121 Z1277 121),(R (R (R Z2460 u44 44) u64 64) u176 176),Z4034⟩,⟨Z522,(R (R (R Z1579 u15 15) u23 23) u29 29),(R Z2802 u117 117),Z522⟩,⟨(R u79 Z763 79),(R u101 Z1988 101),(R u57 Z2956 57),(R u79 Z763 79)⟩,⟨Z990,Z2253,Z3412,Z990⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u85 Z1103 85),Z2358,Z3749⟩,⟨Z401,Z1341,(R (R (R Z2567 u52 52) u54 54) u178 178),Z4116⟩,⟨(R u79 Z557 79),Z1732,Z2887,(R u79 Z557 79)⟩,⟨(R u79 Z808 79),(R Z2058 u100 100),Z3158,(R u79 Z808 79)⟩⟩,⟨⟨(R u65 Z117 65),(R u85 Z1169 85),Z2382,Z3911⟩,⟨Z473,Z1391,Z2627,Z4137⟩,⟨Z613,Z1811,(R u57 Z2928 57),Z613⟩,⟨Z923,(R (R Z2138 u44 44) u170 170),(R (R (R (R (R Z3233 u55 55) u59 59) u61 61) u64 64) u191 191),Z923⟩⟩,⟨⟨(R u36 Z160 36),(R Z1230 u96 96),(R u79 Z2424 79),Z3939⟩,⟨Z499,Z1496,(R (R Z2699 u100 100) u124 124),Z4164⟩,⟨(R u78 Z713 78),(R u101 Z1932 101),(R u121 Z2944 121),(R u78 Z713 78)⟩,⟨Z969,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3304,Z969⟩⟩,⟨⟨(R u78 Z288 78),Z1296,Z2468,Z4043⟩,⟨(R Z534 u15 15),(R u79 Z1596 79),Z2838,(R Z534 u15 15)⟩,⟨(R u79 Z767 79),(R u101 Z1998 101),(R u121 Z2980 121),(R u79 Z767 79)⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R (R Z2273 u100 100) u124 124),Z3471,(R (R (R Z1013 u28 28) u52 52) u148 148)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1033,(R u101 Z2313 101),Z3496⟩,⟨(R u79 Z331 79),(R (R Z1314 u28 28) u154 154),Z2483,Z4054⟩,⟨(R u79 Z543 79),(R u32 Z1609 32),Z2849,(R u79 Z543 79)⟩,⟨(R u79 Z775 79),(R u36 Z2029 36),(R u121 Z3038 121),(R u79 Z775 79)⟩⟩,⟨⟨(R u65 Z69 65),(R u85 Z1109 85),Z2366,Z3854⟩,⟨(R u1 Z408 1),(R (R (R Z1365 u28 28) u59 59) u155 155),Z2589,Z4123⟩,⟨Z567,Z1758,Z2897,Z567⟩,⟨(R u78 Z818 78),(R u57 Z2067 57),Z3192,(R u78 Z818 78)⟩⟩,⟨⟨(R u65 Z129 65),(R u32 Z1199 32),Z2409,Z3922⟩,⟨(R Z481 u14 14),Z1428,Z2643,Z4144⟩,⟨(R u79 (R u78 Z645 78) 79),(R u36 Z1822 36),(R u121 Z2933 121),(R u79 (R u78 Z645 78) 79)⟩,⟨Z929,Z2164,Z3252,Z929⟩⟩,⟨⟨Z175,(R u57 Z1245 57),Z2429,Z4025⟩,⟨(R u78 Z504 78),(R u78 Z1536 78),Z2794,(R u78 Z504 78)⟩,⟨(R u78 Z722 78),(R u101 Z1938 101),(R u60 (R u57 Z2949 57) 60),(R u78 Z722 78)⟩,⟨Z980,Z2217,Z3318,Z980⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1038,(R u101 Z2322 101),Z3559⟩,⟨(R u79 Z335 79),Z1331,Z2487,Z4058⟩,⟨Z547,(R (R (R u32 (R Z1629 u28 28) 32) u64 64) u160 160),(R Z2855 u117 117),Z547⟩,⟨Z795,Z2045,(R u121 Z3132 121),Z795⟩⟩,⟨⟨(R u1 Z90 1),Z1128,(R u78 Z2370 78),Z3900⟩,⟨(R u65 Z447 65),Z1373,Z2593,(R u53 Z4127 53)⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R u36 Z1773 36),Z2906,(R (R (R Z589 u28 28) u44 44) u140 140)⟩,⟨Z899,(R u121 Z2096 121),Z3206,Z899⟩⟩,⟨⟨(R u36 Z148 36),Z1214,Z2414,Z3930⟩,⟨Z489,(R (R Z1446 u96 96) u124 124),Z2674,Z4150⟩,⟨(R u78 Z700 78),(R (R (R (R u36 Z1842 36) u44 44) u52 52) u164 164),(R u121 Z2937 121),(R u78 Z700 78)⟩,⟨Z936,Z2168,Z3260,Z936⟩⟩,⟨⟨Z184,(R u121 Z1268 121),Z2444,Z4030⟩,⟨Z516,(R u78 Z1546 78),Z2798,Z516⟩,⟨(R u79 Z757 79),(R u101 Z1985 101),(R u57 Z2953 57),(R u79 Z757 79)⟩,⟨(R Z985 u81 81),Z2221,Z3327,(R Z985 u81 81)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u85 Z1060 85),(R (R (R Z2353 u14 14) u38 38) u45 45),Z3641⟩,⟨(R Z349 u69 69),Z1338,(R (R (R (R Z2562 u49 49) u52 52) u54 54) u178 178),Z4064⟩,⟨Z554,(R u36 Z1726 36),(R (R (R (R (R Z2881 u52 52) u54 54) u55 55) u64 64) u184 184),Z554⟩,⟨(R u79 (R u78 Z804 78) 79),Z2052,(R u121 Z3144 121),(R u79 (R u78 Z804 78) 79)⟩⟩,⟨⟨(R u1 Z103 1),(R u85 Z1166 85),(R u78 Z2374 78),Z3908⟩,⟨Z462,Z1388,(R (R (R (R Z2618 u49 49) u52 52) u59 59) u179 179),Z4133⟩,⟨Z607,Z1808,Z2910,Z607⟩,⟨Z920,(R Z2112 u97 97),Z3210,Z920⟩⟩,⟨⟨(R u36 Z156 36),Z1221,(R u79 Z2418 79),(R u53 Z3934 53)⟩,⟨(R u78 Z496 78),(R u85 Z1488 85),(R (R Z2694 u100 100) u124 124),(R u53 Z4158 53)⟩,⟨(R u78 Z705 78),(R u101 Z1891 101),(R u121 Z2941 121),(R u78 Z705 78)⟩,⟨(R (R Z959 u17 17) u23 23),Z2188,Z3292,(R (R Z959 u17 17) u23 23)⟩⟩,⟨⟨(R u78 Z284 78),Z1288,(R (R (R Z2461 u44 44) u64 64) u176 176),Z4039⟩,⟨Z528,(R u79 Z1591 79),(R Z2803 u117 117),Z528⟩,⟨(R u79 Z764 79),(R u101 Z1995 101),(R u121 Z2977 121),(R u79 Z764 79)⟩,⟨Z992,Z2256,Z3415,Z992⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u85 Z1104 85),(R u78 Z2359 78),Z3752⟩,⟨Z402,Z1355,Z2579,Z4117⟩,⟨Z558,(R (R Z1737 u33 33) u38 38),Z2888,Z558⟩,⟨(R u79 Z810 79),(R Z2060 u100 100),(R (R (R (R Z3179 u54 54) u61 61) u64 64) u190 190),(R u79 Z810 79)⟩⟩,⟨⟨(R u65 Z118 65),(R u85 Z1170 85),Z2388,(R u53 Z3912 53)⟩,⟨Z474,Z1392,Z2630,Z4139⟩,⟨Z614,(R (R Z1813 u97 97) u100 100),(R (R (R (R u57 (R Z2929 u49 49) 57) u59 59) u61 61) u185 185),Z614⟩,⟨Z924,(R (R Z2140 u44 44) u170 170),(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191),Z924⟩⟩,⟨⟨(R u36 Z161 36),(R Z1233 u96 96),Z2425,Z4017⟩,⟨Z500,Z1500,Z2790,Z4167⟩,⟨(R u78 Z718 78),(R u101 Z1933 101),(R u121 Z2945 121),(R u78 Z718 78)⟩,⟨Z970,(R (R (R Z2195 u44 44) u59 59) u171 171),(R (R Z3312 u96 96) u124 124),Z970⟩⟩,⟨⟨(R u78 Z290 78),(R (R Z1309 u28 28) u154 154),Z2473,(R u53 Z4044 53)⟩,⟨(R Z538 u15 15),Z1597,Z2839,(R Z538 u15 15)⟩,⟨(R u79 Z771 79),(R u101 Z2000 101),(R u121 Z2981 121),(R u79 Z771 79)⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R (R Z2274 u100 100) u124 124),Z3488,(R (R (R Z1014 u28 28) u52 52) u148 148)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
