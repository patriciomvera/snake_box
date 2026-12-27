import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s2596467 : Store4 := (node (node (node (node (node (lf 57349) (lf 127007486189767) (lf 3178789) (lf 57349)) (node (lf 46730922074131) (lf 132505178579145) (lf 3457383) (lf 46730922074131)) (node (lf 56628003282983) (lf 139103053766869) (lf 56628003282983) (lf 56628003282983)) (node (lf 1387141674136125476) (lf 1974385) (lf 1387141674136125476) (lf 1387141674136125476))) (node (node (lf 13221601413) (lf 936859236700815496) (lf 3391797) (lf 13221601413)) (node (lf 1677910035) (lf 14430134419) (lf 3506557) (lf 1677910035)) (node (lf 11342766217) (lf 1008928926708973774) (lf 11342766217) (lf 11342766217)) (node (lf 4228341787) (lf 679987) (lf 4228341787) (lf 4228341787))) (node (node (lf 40133852209159) (lf 15906513101) (lf 3547567) (lf 40133852209159)) (node (lf 153933305774088) (lf 1540282755446358038) (lf 131954818023496) (lf 153933305774088)) (node (lf 4228259887) (lf 1892455) (lf 4228259887) (lf 4228259887)) (node (lf 4094074925) (lf 16980599005) (lf 4094074925) (lf 4094074925))) (node (node (lf 9887797121270329483268) (lf 8781650092566125265038) (lf 3539285) (lf 9887797121270329483268)) (node (lf 999903581619536014) (lf 16846151899) (lf 1884262) (lf 999903581619536014)) (node (lf 7583703081) (lf 68727060930605) (lf 7583703081) (lf 7583703081)) (node (lf 13758963909) (lf 3514795) (lf 13758963909) (lf 13758963909)))) (node (node (node (lf 1204357) (lf 127008023109831) (lf 3375401) (lf 1204357)) (node (lf 29138736029701) (lf 123709085524113) (lf 3375473) (lf 29138736029701)) (node (lf 6912532487) (lf 1135030266232520908) (lf 6912532487) (lf 6912532487)) (node (lf 12148170917) (lf 13577312605488510795824) (lf 12148170917) (lf 12148170917))) (node (node (lf 1105927) (lf 181425459019852) (lf 3522869) (lf 1105927)) (node (lf 5838659603) (lf 1531274456545771540) (lf 1179664) (lf 5838659603)) (node (lf 1433773) (lf 1585320401457348688) (lf 1433773) (lf 1433773)) (node (lf 1548349) (lf 2056315) (lf 1548349) (lf 1548349))) (node (node (lf 40133852274697) (lf 15906611405) (lf 3408201) (lf 40133852274697)) (node (lf 10805780617) (lf 122060220809414) (lf 123159530176596) (lf 10805780617)) (node (lf 16040468655) (lf 13208337187768711561254) (lf 16040468655) (lf 16040468655)) (node (lf 1564735) (lf 1974497) (lf 1564735) (lf 1564735))) (node (node (lf 13892706439) (lf 62128917192783) (lf 3539287) (lf 13892706439)) (node (lf 1351717) (lf 68725987057755) (lf 1351717) (lf 1351717)) (node (lf 1080961229026328744) (lf 16980484301) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 14295867589) (lf 3293453) (lf 14295867589) (lf 14295867589)))) (node (node (node (lf 1409359877) (lf 1035945575865442438) (lf 3506473) (lf 1409359877)) (node (lf 5704687637) (lf 1728595) (lf 3539313) (lf 5704687637)) (node (lf 1384489) (lf 1576312102422495310) (lf 1384489) (lf 1384489)) (node (lf 170428463464486) (lf 16175194321) (lf 170428463464486) (lf 170428463464486))) (node (node (lf 11208302727) (lf 14631420108) (lf 3522871) (lf 11208302727)) (node (lf 10268893319) (lf 121510330785989) (lf 131951596797976) (lf 10268893319)) (node (lf 4094042157) (lf 1013431976714698912) (lf 4094042157) (lf 4094042157)) (node (lf 4094124085) (lf 16980598971) (lf 4094124085) (lf 4094124085))) (node (node (lf 110510650499207) (lf 14027448519) (lf 3539273) (lf 110510650499207)) (node (lf 6241345557) (lf 999917328870719638) (lf 1736788) (lf 6241345557)) (node (lf 16040452239) (lf 130857387704486) (lf 16040452239) (lf 16040452239)) (node (lf 175926021685296) (lf 3195139) (lf 175926021685296) (lf 175926021685296))) (node (node (lf 7674638256168252850312) (lf 53331750363153) (lf 3408225) (lf 7674638256168252850312)) (node (lf 1315079681447600132) (lf 68725987057749) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 483379) (lf 1957999) (lf 483379) (lf 483379)) (node (lf 47834058006599) (lf 3473689) (lf 47834058006599) (lf 47834058006599)))) (node (node (node (lf 2483200005) (lf 12101532530700077023240) (lf 3244331) (lf 2483200005)) (node (lf 117110136316053) (lf 14430150867) (lf 3219847) (lf 117110136316053)) (node (lf 10920940888539839889416) (lf 15101321431) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 1482921) (lf 1007699) (lf 1482921) (lf 1482921))) (node (node (lf 13355901063) (lf 7315529805) (lf 3440961) (lf 13355901063)) (node (lf 1253401) (lf 117112082825364) (lf 123157382692916) (lf 1253401)) (node (lf 11611185293) (lf 15839543460) (lf 11611185293) (lf 11611185293)) (node (lf 8389107765) (lf 1711436586065690716) (lf 8389107765) (lf 8389107765))) (node (node (lf 110512261111941) (lf 16040714439) (lf 3342667) (lf 110512261111941)) (node (lf 1279072875734794252) (lf 8255135771) (lf 126458870415456) (lf 1279072875734794252)) (node (lf 3288703017) (lf 57731273269289) (lf 3288703017) (lf 3288703017)) (node (lf 1613893) (lf 3326211) (lf 1613893) (lf 1613893))) (node (node (lf 12013756563) (lf 132505178595529) (lf 3514795) (lf 12013756563)) (node (lf 12148056197) (lf 8389402717) (lf 12148056197) (lf 12148056197)) (node (lf 102266662445202) (lf 132507192058063) (lf 102266662445202) (lf 102266662445202)) (node (lf 56630687948871) (lf 3391773) (lf 56630687948871) (lf 56630687948871))))) (node (node (node (node (lf 155653) (lf 113812943986823) (lf 3227941) (lf 155653)) (node (lf 3556941843) (lf 114912724066449) (lf 3539303) (lf 3556941843)) (node (lf 2751782919) (lf 123709890928845) (lf 2751782919) (lf 2751782919)) (node (lf 1387141674136125460) (lf 13577312605488510992464) (lf 1387141674136125460) (lf 1387141674136125460))) (node (node (lf 11074183301) (lf 110514207752328) (lf 3424565) (lf 11074183301)) (node (lf 1677910023) (lf 1744981) (lf 3539325) (lf 1677910023)) (node (lf 11342749833) (lf 1843297) (lf 11342749833) (lf 11342749833)) (node (lf 8254873627) (lf 1859795) (lf 8254873627) (lf 8254873627))) (node (node (lf 22541666164741) (lf 14832738501) (lf 3178821) (lf 22541666164741)) (node (lf 10268893333) (lf 1540278906820018198) (lf 138551887888456) (lf 10268893333)) (node (lf 4228243495) (lf 61029808136231) (lf 4228243495) (lf 4228243495)) (node (lf 68723570810925) (lf 16980484317) (lf 68723570810925) (lf 68723570810925))) (node (node (lf 112161729912964) (lf 1712209) (lf 3359063) (lf 112161729912964)) (node (lf 10805780625) (lf 14967070875) (lf 138554572243056) (lf 10805780625)) (node (lf 62125695639569) (lf 1639378441399271468) (lf 62125695639569) (lf 62125695639569)) (node (lf 14295834821) (lf 3547567) (lf 14295834821) (lf 14295834821)))) (node (node (node (lf 1204359) (lf 118211393151111) (lf 3408169) (lf 1204359)) (node (lf 46730922074117) (lf 132505178546321) (lf 3441009) (lf 46730922074117)) (node (lf 10847144907794660253702) (lf 1826911) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 12148056213) (lf 13577312605488242360368) (lf 12148056213) (lf 12148056213))) (node (node (lf 2617319431) (lf 1695949) (lf 3359031) (lf 2617319431)) (node (lf 5838659591) (lf 1531270608053633044) (lf 98966247473176) (lf 5838659591)) (node (lf 1532079) (lf 193520556818512) (lf 1532079) (lf 1532079)) (node (lf 4094124085) (lf 8389615707) (lf 4094124085) (lf 4094124085))) (node (node (lf 40134926016521) (lf 15906480269) (lf 3424585) (lf 40134926016521)) (node (lf 720660063086346376) (lf 122060220809366) (lf 126458065109076) (lf 720660063086346376)) (node (lf 12819226791) (lf 13208364209916567142438) (lf 12819226791) (lf 12819226791)) (node (lf 516155) (lf 16913400032) (lf 516155) (lf 516155))) (node (node (lf 1187857) (lf 53331750395977) (lf 3211615) (lf 1187857)) (node (lf 29140078370853) (lf 6510321755) (lf 29140078370853) (lf 29140078370853)) (node (lf 434227) (lf 16980484269) (lf 434227) (lf 434227)) (node (lf 14295801989) (lf 3375385) (lf 14295801989) (lf 14295801989)))) (node (node (node (lf 2483101701) (lf 44535120437257) (lf 3522857) (lf 2483101701)) (node (lf 117108257235091) (lf 5839167571) (lf 3252619) (lf 117108257235091)) (node (lf 26940786663461) (lf 123710025195735) (lf 26940786663461) (lf 26940786663461)) (node (lf 170428463464470) (lf 16175177937) (lf 170428463464470) (lf 170428463464470))) (node (node (lf 13355786375) (lf 1679437) (lf 3359035) (lf 13355786375)) (node (lf 14429659287) (lf 117112149942421) (lf 1245208) (lf 14429659287)) (node (lf 7315267629) (lf 1892579) (lf 7315267629) (lf 7315267629)) (node (lf 8389107771) (lf 138555311210682) (lf 8389107771) (lf 8389107771))) (node (node (lf 110511187370119) (lf 14966989007) (lf 3195211) (lf 110511187370119)) (node (lf 1279055281267048460) (lf 6376104027) (lf 131955757547606) (lf 1279055281267048460)) (node (lf 1450033) (lf 127008761233574) (lf 1450033) (lf 1450033)) (node (lf 21475344444) (lf 3227907) (lf 21475344444) (lf 21475344444))) (node (node (lf 1204243) (lf 62127843385361) (lf 3440993) (lf 1204243)) (node (lf 11611218085) (lf 6510321749) (lf 11611218085) (lf 11611218085)) (node (lf 417811) (lf 62129856897103) (lf 417811) (lf 417811)) (node (lf 56630151028807) (lf 3490073) (lf 56630151028807) (lf 56630151028807)))) (node (node (node (lf 10000343173) (lf 12101532530700077006856) (lf 3309867) (lf 10000343173)) (node (lf 117110136283269) (lf 14698586323) (lf 3391869) (lf 117110136283269)) (node (lf 10920940892388331929608) (lf 15101321423) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 1482905) (lf 1007667) (lf 1482905) (lf 1482905))) (node (node (lf 13356032135) (lf 6241755205) (lf 3473729) (lf 13356032135)) (node (lf 153933305790484) (lf 120960574849172) (lf 138550545711156) (lf 153933305790484)) (node (lf 15906218149) (lf 15168209060) (lf 15906218149) (lf 15906218149)) (node (lf 499757) (lf 1711436586065690684) (lf 499757) (lf 499757))) (node (node (lf 110511187435657) (lf 13893165199) (lf 3391829) (lf 110511187435657)) (node (lf 855771900466610318) (lf 14967087323) (lf 131956428636256) (lf 855771900466610318)) (node (lf 3288702993) (lf 62129453998121) (lf 3288702993) (lf 3288702993)) (node (lf 46734412128261) (lf 3350935) (lf 46734412128261) (lf 46734412128261))) (node (node (lf 7748434236364146507923) (lf 114912858284177) (lf 3539297) (lf 7748434236364146507923)) (node (lf 810742502202318980) (lf 8389369941) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 1482805) (lf 131407143362735) (lf 1482805) (lf 1482805)) (node (lf 56630687883271) (lf 3440925) (lf 56630687883271) (lf 56630687883271))))) (node (node (node (node (lf 141838207991812) (lf 127008023060679) (lf 3227943) (lf 141838207991812)) (node (lf 3556974613) (lf 123709085556881) (lf 3309933) (lf 3556974613)) (node (lf 6912548903) (lf 139103322218709) (lf 6912548903) (lf 6912548903)) (node (lf 1387137825643986964) (lf 13577312605488510992432) (lf 1387137825643986964) (lf 1387137825643986964))) (node (node (lf 13221666949) (lf 114362699792520) (lf 3473717) (lf 13221666949)) (node (lf 47830433718279) (lf 51132995510293) (lf 3383707) (lf 47830433718279)) (node (lf 792726454291169416) (lf 53332690051153) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 94905178124558541550665754) (lf 1728691) (lf 94905178124558541550665754) (lf 94905178124558541550665754))) (node (node (lf 40133852209157) (lf 15906480325) (lf 3227975) (lf 40133852209157)) (node (lf 10805780629) (lf 1540282755446259734) (lf 1638472) (lf 10805780629)) (node (lf 7449468967) (lf 13208364209916567371846) (lf 7449468967) (lf 7449468967)) (node (lf 8389107765) (lf 2072817) (lf 8389107765) (lf 8389107765))) (node (node (lf 9731956871) (lf 53331750412361) (lf 3473751) (lf 9731956871)) (node (lf 15100813465) (lf 16846119067) (lf 1966192) (lf 15100813465)) (node (lf 7583703057) (lf 16980517101) (lf 7583703057) (lf 7583703057)) (node (lf 117111478853765) (lf 3383707) (lf 117111478853765) (lf 117111478853765)))) (node (node (node (lf 9798992004) (lf 963883583378350214) (lf 3424553) (lf 9798992004)) (node (lf 46732801155093) (lf 8855378520966094717072) (lf 3457393) (lf 46732801155093)) (node (lf 127005338443943) (lf 53332690034775) (lf 127005338443943) (lf 127005338443943)) (node (lf 846776247694688404) (lf 13577312604388730732592) (lf 846776247694688404) (lf 846776247694688404))) (node (node (lf 4764803079) (lf 1794253) (lf 3408183) (lf 4764803079)) (node (lf 10268893331) (lf 12544200348022960848916) (lf 116558433779736) (lf 10268893331)) (node (lf 12483674284) (lf 193520556802128) (lf 12483674284) (lf 12483674284)) (node (lf 499771) (lf 8389615675) (lf 499771) (lf 499771))) (node (node (lf 40134926082057) (lf 1695823) (lf 3457353) (lf 40134926082057)) (node (lf 1269787) (lf 118211594469526) (lf 131955623329876) (lf 1269787)) (node (lf 11745419407) (lf 127008828350631) (lf 11745419407) (lf 11745419407)) (node (lf 516143) (lf 3162371) (lf 516143) (lf 516143))) (node (node (lf 6493974569610265067656) (lf 62128917192781) (lf 3318163) (lf 6493974569610265067656)) (node (lf 29139809902597) (lf 8389369947) (lf 29139809902597) (lf 29139809902597)) (node (lf 3959857203) (lf 15906480301) (lf 3959857203) (lf 3959857203)) (node (lf 954875284611965060) (lf 3408153) (lf 954875284611965060) (lf 954875284611965060)))) (node (node (node (lf 4630585349) (lf 12101424440460528091144) (lf 3162411) (lf 4630585349)) (node (lf 117110136283283) (lf 6107619411) (lf 3449251) (lf 117110136283283)) (node (lf 10920688686960707141640) (lf 15101321435) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 170427658059798) (lf 1085498367919390896) (lf 170427658059798) (lf 170427658059798))) (node (node (lf 13355835527) (lf 5436448837) (lf 3375425) (lf 13355835527)) (node (lf 14429642899) (lf 120960574963908) (lf 98967321215016) (lf 14429642899)) (node (lf 11879686309) (lf 15235326117) (lf 11879686309) (lf 11879686309)) (node (lf 4094074925) (lf 2072701) (lf 4094074925) (lf 4094074925))) (node (node (lf 110512261111943) (lf 16040730831) (lf 3244363) (lf 110512261111943)) (node (lf 1279072875734843412) (lf 6376087635) (lf 138552827412566) (lf 1279072875734843412)) (node (lf 3288719401) (lf 62129454243913) (lf 3288719401) (lf 3288719401)) (node (lf 21475344432) (lf 3252619) (lf 21475344432) (lf 21475344432))) (node (node (lf 10134659219) (lf 62128917192721) (lf 3473761) (lf 10134659219)) (node (lf 12148088997) (lf 68725987057741) (lf 12148088997) (lf 12148088997)) (node (lf 12148170899) (lf 62129856897071) (lf 12148170899) (lf 12148170899)) (node (lf 56630687899719) (lf 3522841) (lf 56630687899719) (lf 56630687899719)))) (node (node (node (lf 11074084997) (lf 110514274869385) (lf 3326251) (lf 11074084997)) (node (lf 810731505810817156) (lf 14295916691) (lf 3416479) (lf 810731505810817156)) (node (lf 10920940892388331913224) (lf 14967070935) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 1384601) (lf 811091) (lf 1384601) (lf 1384601))) (node (node (lf 1122313) (lf 14027432133) (lf 3506497) (lf 1122313)) (node (lf 1261021641035644936) (lf 52232641372183) (lf 1474612) (lf 1261021641035644936)) (node (lf 15906218125) (lf 129757540286628) (lf 15906218125) (lf 15906218125)) (node (lf 8389107757) (lf 1711436586065559612) (lf 8389107757) (lf 8389107757))) (node (node (lf 110512261177481) (lf 16040845519) (lf 3424597) (lf 110512261177481)) (node (lf 999887088542466190) (lf 16846135515) (lf 1835104) (lf 999887088542466190)) (node (lf 7583703085) (lf 1941613) (lf 7583703085) (lf 7583703085)) (node (lf 1459208065542299652) (lf 3416479) (lf 1459208065542299652) (lf 1459208065542299652))) (node (node (lf 1220629) (lf 123709085573265) (lf 3359079) (lf 1220629)) (node (lf 1368103) (lf 8389369933) (lf 1368103) (lf 1368103)) (node (lf 29140480991253) (lf 131957436039342) (lf 29140480991253) (lf 29140480991253)) (node (lf 12027736546106405347334) (lf 3490077) (lf 12027736546106405347334) (lf 12027736546106405347334))))) (node (node (node (node (lf 1106053) (lf 118210990497927) (lf 3309863) (lf 1106053)) (node (lf 5704458261) (lf 132506252353737) (lf 3211631) (lf 5704458261)) (node (lf 6912598055) (lf 139103053717709) (lf 6912598055) (lf 6912598055)) (node (lf 1387141674136010772) (lf 111225344864161882050265136) (lf 1387141674136010772) (lf 1387141674136010772))) (node (node (lf 13221798021) (lf 114362699776136) (lf 3506485) (lf 13221798021)) (node (lf 5838675991) (lf 1531274456545771588) (lf 83572547584016) (lf 5838675991)) (node (lf 163831125229612) (lf 193520556818524) (lf 163831125229612) (lf 163831125229612)) (node (lf 12819325083) (lf 137454121795762) (lf 12819325083) (lf 12819325083))) (node (node (lf 22541666230281) (lf 13758931085) (lf 3342663) (lf 22541666230281)) (node (lf 10268876937) (lf 122609976631495) (lf 117661971955796) (lf 10268876937)) (node (lf 11879702695) (lf 13208364209916567371814) (lf 11879702695) (lf 11879702695)) (node (lf 138551150198956) (lf 2072801) (lf 138551150198956) (lf 138551150198956))) (node (node (lf 11745239183) (lf 62127843434569) (lf 3490135) (lf 11745239183)) (node (lf 15100813457) (lf 1810525) (lf 2064508) (lf 15100813457)) (node (lf 97318524493969) (lf 16175177933) (lf 97318524493969) (lf 97318524493969)) (node (lf 13490495621) (lf 3211529) (lf 13490495621) (lf 13490495621)))) (node (node (node (lf 872488965) (lf 1035941177416278150) (lf 3457321) (lf 872488965)) (node (lf 3556941829) (lf 8855446076609906966672) (lf 3482023) (lf 3556941829)) (node (lf 95668787273862) (lf 53332690001999) (lf 95668787273862) (lf 95668787273862)) (node (lf 4228177943) (lf 16175194349) (lf 4228177943) (lf 4228177943))) (node (node (lf 10134560903) (lf 1794255) (lf 3506487) (lf 10134560903)) (node (lf 118207768879251) (lf 1531274456545656852) (lf 123155503644696) (lf 118207768879251)) (node (lf 3288703013) (lf 15101305041) (lf 3288703013) (lf 3288703013)) (node (lf 8389107771) (lf 16980599003) (lf 8389107771) (lf 8389107771))) (node (node (lf 79791760605864921497911300) (lf 6376005711) (lf 3490121) (lf 79791760605864921497911300)) (node (lf 1270064576834265106) (lf 122060220711062) (lf 138552693194836) (lf 1270064576834265106)) (node (lf 16040452263) (lf 130857387704518) (lf 16040452263) (lf 16040452263)) (node (lf 12819316910) (lf 3187075) (lf 12819316910) (lf 12819316910))) (node (node (lf 7674638247921714299016) (lf 62128917192777) (lf 3375457) (lf 7674638247921714299016)) (node (lf 1315075283132653572) (lf 53332555767885) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 3557187603) (lf 1135039063399170220) (lf 3557187603) (lf 3557187603)) (node (lf 1630279) (lf 3424537) (lf 1630279) (lf 1630279)))) (node (node (node (lf 2483134469) (lf 12101532526851584983048) (lf 3195179) (lf 2483134469)) (node (lf 117108257235077) (lf 5839151123) (lf 3187075) (lf 117108257235077)) (node (lf 10920940892388331929636) (lf 123710025162959) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 170428463366166) (lf 1007715) (lf 170428463366166) (lf 170428463366166))) (node (node (lf 11208417415) (lf 6241787981) (lf 3408193) (lf 11208417415)) (node (lf 14429642887) (lf 120960574963860) (lf 1376296) (lf 14429642887)) (node (lf 15906250925) (lf 15839543492) (lf 15906250925) (lf 15906250925)) (node (lf 499765) (lf 68726792364093) (lf 499765) (lf 499765))) (node (node (lf 110511187370117) (lf 14966972615) (lf 3293515) (lf 110511187370117)) (node (lf 10478164998019837231116) (lf 6376087579) (lf 1753174) (lf 10478164998019837231116)) (node (lf 7583703087) (lf 62129454243881) (lf 7583703087) (lf 7583703087)) (node (lf 21475328048) (lf 3293443) (lf 21475328048) (lf 21475328048))) (node (node (lf 12013707411) (lf 123709085573321) (lf 3490145) (lf 12013707411)) (node (lf 11342749829) (lf 6510321741) (lf 11342749829) (lf 11342749829)) (node (lf 12550824083) (lf 1648378493358686254) (lf 12550824083) (lf 12550824083)) (node (lf 47833655336967) (lf 3293467) (lf 47833655336967) (lf 47833655336967)))) (node (node (node (lf 13221568645) (lf 114362699792580) (lf 3375413) (lf 13221568645)) (node (lf 1237015) (lf 14698602707) (lf 3441021) (lf 1237015)) (node (lf 11342766245) (lf 14967038159) (lf 11342766245) (lf 11342766245)) (node (lf 12080971928) (lf 811059) (lf 12080971928) (lf 12080971928))) (node (node (lf 22541666164743) (lf 14832771277) (lf 3522881) (lf 22541666164743)) (node (lf 153933305790472) (lf 1540282755446358086) (lf 126457259802696) (lf 153933305790472)) (node (lf 1433647) (lf 15839297700) (lf 1433647) (lf 1433647)) (node (lf 1024061) (lf 1711436585126035516) (lf 1024061) (lf 1024061))) (node (node (lf 6198790635083801870468) (lf 16040714383) (lf 3490133) (lf 6198790635083801870468)) (node (lf 999903581619568790) (lf 14832853147) (lf 131956831289446) (lf 999903581619568790)) (node (lf 3288670225) (lf 68727060930637) (lf 3288670225) (lf 3288670225)) (node (lf 117111747322053) (lf 3449251) (lf 117111747322053) (lf 117111747322053))) (node (node (lf 29138736029715) (lf 123709085556937) (lf 3408231) (lf 29138736029715)) (node (lf 3154452519) (lf 123709890978005) (lf 3154452519) (lf 3154452519)) (node (lf 11363464594523139899412) (lf 131407076245678) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 118211393167559) (lf 3522845) (lf 118211393167559) (lf 118211393167559))))))
set_option maxRecDepth 65536 in
private def p2596467 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13a61f7849508e5 0x32275c2930581 0xb12276c05300ae 0x2fc1f583e508c6) (w 0x5ac046818289df 0x13ce252846289e3 0xfac27ac4a50855 0x13de0b580bb0326)) (q (w 0x1227cc49d0935 0x2ea27dc03f0086 0x13cc1f544fd814e 0xc6c18a823089ff) (w 0x140e1d082c08a03 0xb3a282c2930551 0xae2283c31703fe 0x60a284c09b03ca))) (q (q (w 0xe840db850b810a 0xfe624e83f88a1b 0x364211849507f5 0x127421b417f82fe) (w 0x144624c84528a1f 0x108a289c4a508dd 0x123c2324515892a 0x127422d44658902)) (q (w 0x118a28bc4710903 0x8141a945138a26 0x146e23c84768a33 0x147e195851d887a) (w 0x33a290c50f0841 0x11720d1c2d90346 0xab41fd82d9892a 0xc6416543fb81b2)))) (q (q (q (w 0x14960ef82b48a47 0x12d60cd819d0969 0x10d2293c207059d 0x5ac0c2452989ea) (w 0xff61f083fc8a57 0x26625e809909a1 0x8a420d846d08ad 0x254006452d824e)) (q (w 0x49c1ed841c8a5f 0x14c614c82b6883b 0x14ce111823d0449 0x109a29ac49d0841) (w 0x14e622f853788f2 0xb3228bc5170659 0x14840eb4207840e 0x145e28b82ae8a77))) (q (q (w 0x11f229ec47908bd 0x106c093447d894a 0xb6c12182308837 0x150629481d28a7f) (w 0x60c28ac515093d 0x21417c81c5077a 0x145628a83bc8a87 0x632297c09b0a5d)) (q (w 0x8fc0e38227003a 0x340ef82bb060e 0xe9414d829d0462 0x5d416e83a68a8b) (w 0x7940ef800d0462 0x14bc2a282b9056e 0x66408781290256 0x89c11f82ba8a8b))))) (q (q (q (q (w 0xa7411884ed03be 0x78c15c41df8536 0x320efc1df0a8f 0x77c2a4c0970126) (w 0x152e290818283bf 0xae22a6c35d0671 0x14fc15b454f83d6 0x15262a4853f8572)) (q (w 0xb8609582e10765 0x2d4006809b0a9d 0x152416545518532 0x90419b45498532) (w 0x5e41e083a68aa7 0x152406180af056e 0x143c24d40af8532 0x102a2aac1d30a93))) (q (q (w 0x10e22abc421093a 0x75c2acc40d092a 0x95c17183208ab7 0xada171c0e101b6) (w 0x77a190c3a70782 0xcea0efc03b0402 0xe840c143c183c6 0x157e0b581828abb)) (q (w 0x112a2b0c1bf03ad 0x15962398563892a 0xf4a2b3c32b0432 0x15a600284190926) (w 0xcdc19d813b06dd 0x15b61d983a68ad7 0x1ba2b7c4950819 0x10ac0ca406380c6)))) (q (q (q (w 0x5ac0c0457187ca 0x15d61b483388ae7 0x5de0bb83b1074d 0x73a1d8c16b0321) (w 0x69e07080dd034e 0x119a0e7c3db07b1 0x7721ecc42f08f2 0xc9a0eec3cf0886)) (q (w 0x24415443db85e2 0xa4c15f444385e6 0x15562aa83bc857f 0x14860c1852103a5) (w 0x46a2bbc26f0659 0xf640ca455b8ab6 0x29c0b582c507b3 0x104423c844e8af3))) (q (q (w 0xd6c137811b0432 0xf8c1fa457b82c2 0xb6616c849e87eb 0x15f61de83990551) (w 0xf7c1f0849f08be 0x122bfc423084e 0xaa21eac3d507a6 0x127c1d083df08ba)) (q (w 0x11762bf83bd0306 0x9c07d45818372 0x160604685808b07 0x10c2209c3e30825) (w 0x159410a443187c6 0xd6c10c4215865a 0x234295456584de 0x10a61f184288a57)))))) (q (q (q (q (q (w 0x43a2b4c569024d 0x8b41d383b30256 0x340f682a102ea 0xec19b8339004e) (w 0x1ea1d9c33901ea 0x30405f807d013e 0x13941b3823105ca 0x131425b804d0aca)) (q (w 0x126c1ee83ed0892 0x5d41d383a90772 0x7bc07c800d0542 0x85203dc35d0076) (w 0x1bc02684a904e2 0xdbc1c984c5096e 0x43c094814d028e 0x9140f6801f0042))) (q (q (w 0x66403d833b03b2 0xed401d81ef0766 0x1ee2bf81828043 0x6e404681758736) (w 0xb9617882158b02 0x12cc1a68021097a 0xbc410482050546 0xea620c81268043)) (q (w 0xefa1d9c4550451 0xe641de43b98a92 0x123c2464449854e 0xcb41c6847508ab) (w 0x12361e284e488eb 0x1342bd457f89ce 0x16160cc84bc8b03 0xa840bb4587811a)))) (q (q (q (w 0x3dc079800d025a 0x161c179851681e7 0x434079833b03b2 0x13141378581096e) (w 0xec07e81ef0afe 0x3ce2738205069a 0x4b6210849d07d9 0x86259802101e5)) (q (w 0x10fc1c683e30921 0x5de18582ca81e7 0xf341e7840101dd 0x123c22643cf800a) (w 0x5e2226c3f107c7 0x1134060407980f2 0xce22b2c04d0aca 0x764155458786d6))) (q (q (w 0xfb22c4c08d0676 0x21c05d458b8902 0xb0c23183e507d6 0x12cc14981ef014e) (w 0x163e247840e8b1b 0x7741e6459187e2 0x13fc16141dd800a 0xf3614980a709fa)) (q (w 0x5ac1ecc3d90585 0x162c05d4593814e 0x28c05f45958552 0x10e424a83ee8b2f) (w 0x166e1d081948b33 0x86010858d09ad 0x116e0eb850f08b5 0x1432287c1b70886))))) (q (q (q (q (w 0x10ac2c6c3e5083e 0x84268459d832a 0x1f417382b68b3f 0xfac23780bb065a) (w 0x168e18082308b43 0x169615c82b70486 0xad42d1c3070b45 0x169403a800d004a)) (q (w 0xec10482990596 0x169e14c82ca8b4b 0x284051815d079d 0x2ec06081d70026) (w 0x10841f7843d030e 0x11dc1ee83df07c2 0x1604195847108e6 0xf3e04281b704de))) (q (q (w 0x15e426b8205098a 0x164a1efc0fd03de 0x169426b80a70b3a 0x7bc0b583df0616) (w 0x12f42bf859f01fa 0x15121efc4b3076a 0x160426283e18402 0x7bc2bf8199096e)) (q (w 0xec1da834d01fa 0xd3401d83e087df 0x167c1f783de87c3 0x166c16143df8966) (w 0x11ce0f5833a87df 0x4ac09483df038d 0x10ac23183ee838f 0x14fc2a882ca87df)))) (q (q (q (w 0xec29782090532 0x634013800c88c7 0xadc15d83a5053a 0xc240e3803b0a5e) (w 0x8bc115832307be 0xec1f08463041a 0x118e2cc80be838f 0x71c087453f83ae)) (q (w 0xfba0e3c03b0332 0x75c21a83e5014e 0x840e384d08a8b 0x22604480c08043) (w 0x5da0e3c5410761 0x15461938177813e 0x6540e4809f05c5 0xe6c1de45798322))) (q (q (w 0x108424d85818306 0x6e40e3449b87ba 0x16840bb832a838f 0x6520bbc29908de) (w 0x10ac23882990aa2 0x164c1f283dd09ae 0x60c1cc841f0842 0x6e404282f90a86)) (q (w 0x5ac2cf80fd03de 0x14dc0c143dd8966 0x27c0ca453787e6 0xf94185842b0596) (w 0x130c1378177079e 0x3f40f782050532 0xf7c259816b0b3e 0x29c2c683ee82ef))))))) (q (q (q (q (q (q (w 0x15fc0bb84d50b26 0x12cc07e81ef07ba 0x144c195417787be 0x113405f43cf858a) (w 0xf7e0f1822687bb 0x3821f2c1e30569 0x5dc25e444d813e 0x109c2c040218042)) (q (w 0x66c25e41778942 0xcb2261c0210943 0x38c03844d58a3a 0x15ec01e804b0952) (w 0x150e2c183368a3b 0xcea2a8c3690aea 0x5e400480fb03da 0x154411883af074e))) (q (q (w 0xebe14f82308013 0x2bc004c5510012 0x67408781290256 0x841a6803b0412) (w 0x82057c4c302f6 0x5ac2bc4551833a 0x12dc0a3851c8aeb 0x15fc2628551021e)) (q (w 0x94401081ef01fa 0x2bc01d820d04b6 0xb0c185844c815f 0x10bc23c8467057e) (w 0xa4c19181ef0aea 0xa4c287414789ae 0x12dc26b84d102c2 0x8140ce81df0afe)))) (q (q (q (w 0x139c01084c3015e 0x714048807a815f 0x5e60bc856c80f7 0x11e413884770659) (w 0x75c0ef843d098a 0xbe403d815f09a2 0xafe0dc80e30952 0x135c171809f07b1)) (q (w 0xb841d3442f83de 0x36c0708079058e 0x83203cc12b0166 0xa440ef8179045e) (w 0xb8c21784d1015a 0xec07e8079028e 0x5ac0bd8323069a 0xafc0a5814d0256))) (q (q (w 0x67408784b702d6 0x2bc1da80210076 0x8a4288846a8043 0x10f40eb40798622) (w 0x2be196847708f2 0x130a06dc15f03ad 0x14a40cb40218042 0xfc4060414783aa)) (q (w 0x46c207848f0297 0xd6c2ad414d86b6 0x5840dc84c5009a 0x3f427284e7096e) (w 0x741b680fa82bf 0x78411383370676 0x116c155417984fe 0x78c268808d0526))))) (q (q (q (q (w 0x135c0bc856b03b2 0x12dc0b0815f040a 0x5ec1e484e5069a 0x13741e384e70372) (w 0x107c285415f8042 0x29c0ca842b094a 0x6e407e820509ae 0x8426e83c709ce)) (q (w 0x6e4285417982d6 0x8426e83c709ce 0xebc165419782d6 0x29c26b85010412) (w 0x12742168195013e 0x137407e81970842 0x13420efc16b0042 0xc6416582990b12))) (q (q (w 0xeec1cc8195013e 0x11e4216849f08be 0x8342a6849d092a 0x47c2108423084e) (w 0x5e40ef81970456 0xec07e815f02d6 0xf1c27381b9069a 0xce208fc02109ba)) (q (w 0x604074833b048a 0x75c21b849d0842 0x5ac1e384e70372 0x13940ce84b702c2) (w 0x160c19c415f8792 0x57c0bcc36f0ad6 0xec0ce810f0252 0x12cc0bd83c9078e)))) (q (q (q (w 0x8426e834d023e 0x57e21c8560823f 0xd6c08d840d092a 0x3f41f084c5009a) (w 0x66c25983c709ce 0x12f40cc84b702c2 0x13741e484e5023e 0x151426b41978042)) (q (w 0x52a0efc1ef040a 0x46c207848f010e 0x77c262804d06b6 0xe120a5c4e502c2) (w 0x99c19b837706ba 0x113c10b821903b2 0x104424a84790916 0x1341ad811b081a))) (q (q (w 0x2f404580f083bf 0x13ec1f58409022a 0xf641f78173094a 0x81426b80a70526) (w 0x121c1e981df098a 0x125c24c84930802 0x49c20a84170832 0x13440a581af037a)) (q (w 0x12dc09f8161032e 0xd0407e8199021e 0x139c1a6803b03de 0x12cc1e484e5078e) (w 0x137408f84bd0336 0xbec03d403b8042 0xef2078c16b00f7 0x24417d850505b2)))))) (q (q (q (q (q (w 0x1340a64115838a 0xd6c026811a823f 0x19e0338070824f 0xd4a038c2fb0551) (w 0xc5c164413f8666 0xa7c18982c88297 0x65e12c837c829b 0xe3422584950915)) (q (w 0x12e02582730436 0xd4a0efc35d0679 0x73c00242598066 0x13940b184a8839f) (w 0xafe220843e84cf 0xcda163c305056d 0x1c216cc36703c2 0x58c02540718122))) (q (q (w 0x58e1eb80048097 0x692002c3d10009 0x114c11441a58866 0xb8e22b822885c3) (w 0x692114c4590451 0x11e41f941a5894a 0xcf622083fe8623 0xb82002c4990009)) (q (w 0x124c20142e18932 0xdb62498404869b 0xfa21e8c4930889 0x11b41fb43d388da) (w 0x58e236816287af 0x12a171c46d05c5 0x77c1df404b86b6 0xaec15c82e70746)))) (q (q (q (w 0x5bc0b6856883bf 0x5b60c3818301da 0x10da0b7c28707bd 0xbec0eb82878936) (w 0x86a1f0c091036e 0x162c15743e984de 0xfbe17980870182 0x1172168c30b05a1)) (q (w 0x9b4114417582ea 0x63c08d43f384d2 0x5840eb418f817e 0x104c1fa818e87ef) (w 0xb8c2428362831f 0x3a401e811c86c7 0x1006082834887ff 0x1492201c2030441))) (q (q (w 0x27c1654307860e 0x10360818194880b 0x149a207c04d017d 0xbc41964413816e) (w 0x81e05b8206882b 0xef220bc31f059d 0xefa0d9c1b3075a 0xfc2cb41318262)) (q (w 0x4c609981308833 0x108615c82430611 0x106a211c4e9017d 0x46a215c15502b2) (w 0x302217c1d50ab2 0x8bc18444338b32 0x11060ec8216887f 0x1552222c4310905))))) (q (q (q (q (w 0x2fa225c2f9037e 0x752226c11b0b22 0xcac23d82bf031e 0xbe4193444f82c2) (w 0x115e274832a88a7 0x7fc11844598182 0x10d427a819288b7 0x117e14c850888bb)) (q (w 0x6f41b083b903ad 0xd3c0a7810e8773 0x4140a3410f86a6 0x119e04a82b8828f) (w 0xdf2217c105085d 0x7bc164446b84aa 0x734083819088db 0x4260848194820f))) (q (q (w 0xd420adc15b03ad 0xeea01dc34f0076 0x2cc29143bb8372 0x11e61ae833e88ef) (w 0xb0212cc03104b1 0x83a242c3270a26 0xb34247c2cb04ae 0x7cc1a244938542)) (q (w 0x841a841f386e6 0xccc19c4345869e 0x125e1998336892b 0x4fa24cc1d906ba) (w 0xa64166449d83de 0x12960f182ba893f 0xd22261c3330689 0xa6415a446588ca)))) (q (q (q (w 0xc3414a848489f7 0x4c40eb429585d2 0xb541544131837a 0x29c16142d585a6) (w 0x141619983a68a03 0x142e15a8025056d 0x60a287c0850175 0x4ec07d45118122)) (q (w 0xb2c12b82cc8a27 0xadc12182b884af 0x108621082b68a3b 0xb2a22ec45d03a5) (w 0xb3a291c2c90072 0x148a105c0b70416 0x94c1d745258532 0x89429982cd059e))) (q (q (w 0xc1a018c031006e 0xc6420940378532 0x4f609e836e875f 0x151a293c09f0195) (w 0xccc19d4533853a 0x15360f1821e8a8b 0x43a2a8c1610715 0xccc102813f0062)) (q (w 0x7fc13c854c8063 0x15560f184fa8a9b 0x156614f831d0595 0xcda2adc29f0595) (w 0x144c19b456d8746 0x14ca289c3a30676 0x23427e45338126 0x140e28181948aeb)))))))) (q (q (q (q (q (q (q (w 0x8c20f9c35503e5 0x3ba13bc27704fe 0x58c1a680ab081a 0x151a13fc41b0752) (w 0xd7424a45798532 0x160623e8346892b 0xb4604f81ef05a1 0x125a033c16700cd)) (q (w 0x92c09e416783b2 0x124e0058492827b 0xee221fc22b087d 0x13cc28143b982ba) (w 0x13fc280450389ea 0x29c02681f5017a 0x2ec27f84ea8b07 0x13fe05380bc89d7))) (q (q (w 0x6522c4c1f50585 0xdda0b9c0a902e6 0xcc1674145828a 0x111c0fe402f805e) (w 0x58c203810a888f 0x4ec09a8394880f 0xe2e137838a872b 0x8a2275c0a709d5)) (q (w 0x72c215458d839e 0x1ea2c8c1d303ae 0xeca08ac1150736 0x14422c9c30f061a) (w 0x29c0c94511836e 0xcc106419382d6 0xecc1e881fc841b 0xece08283b083fb)))) (q (q (q (w 0x140a1e8c3610a59 0x73c2234597814e 0x6541d08500839f 0x150e2a18338888f) (w 0x11da160c0a90581 0xa64285459b8532 0x13408e459d860a 0x16861ba852c8b3f)) (q (w 0x75a2a0c5410325 0xd410744338866 0x16a605080ba8b4b 0xf5210dc04d0435) (w 0xcb22d5c3a90206 0xac22342ef85de 0xf52015c0a7005a 0x44c0c0402d8156))) (q (q (w 0x10c421481d10762 0x8ec0ee4113857e 0x61a0eec2a90556 0xd2a11dc0eb0382) (w 0xdac07d434b820a 0x111e0e6841a86d7 0x12aa2d6c0870965 0xefa2d7c0870122)) (q (w 0xe6c0c045b18372 0x6ac0da841a8b67 0x16ce2d983bc8357 0xddc0a281cd0761) (w 0xaac2c584fc828b 0x119428042ab8526 0x119615f849086ef 0xf3a248c0870555))))) (q (q (q (q (w 0x9a6187826903f2 0xf422dac2f10b29 0x55c0ea43d186be 0x16de0f6856a82af) (w 0x12e417d83c70975 0x21c2ca44b98332 0x12d425580a70526 0xbcc25c81990222)) (q (w 0x12e42d785948973 0x12d425580a70526 0xcfa25ac1990222 0x2f225cc36703c2) (w 0x94410840bd8082 0xcfa25dc223044e 0x12ca2d7c0f703ce 0x3c425a45b9833a))) (q (q (w 0x2b400640f189ce 0x14e428840ad8162 0x16ee0b584430a73 0xe0a2dec0fd0329) (w 0x14e403843838932 0x1240b2843280e3 0x7ec0fc858c8867 0x6140da80ee83f3)) (q (w 0x7342b441858306 0x72c22344998396 0x14440968574888f 0xf1c26e453982d6) (w 0x12d2078c0f10ad3 0x3c607882930b76 0x2ea25ac2930b75 0x7dc1ec457587d6)))) (q (q (q (w 0x7bc1ec41038206 0xd461a8834f01fa 0xdec12e825f034d 0x163622a838a84bb) (w 0x16fe0f780fd027d 0xcea0b6c23b02d9 0xcea1b5c33706d6 0x61a2e0c1e701f2)) (q (w 0xde411845c3825a 0xf1c25a84dc86f3 0xfe01f80be896b 0xdaa25ac4b50979) (w 0x14420f6c00703da 0xdcc2d0436b82d6 0x147e28f81d68b43 0x40a2e2c0eb0301))) (q (q (w 0x76c15541038156 0xa40b981fd039e 0x13d409f810f01fa 0xc3c18683eb03de) (w 0x12cc27584fd079a 0xd041e3819b09ba 0x13427f40298666 0x13940b08126839f)) (q (w 0x7bc09f80fd078a 0xfc4279858f0a02 0x12ca093c1cf07d6 0xa4c09381db8336) (w 0xa625a84b70052 0x5cc08d804303b9 0x7ec24084f50b1e 0xf341f683eb07e2)))))) (q (q (q (q (q (w 0x12341ab816109fa 0x10e0ed81050526 0x12dc021858303b5 0x12d4014829309c2) (w 0xd6c1ac84de8053 0x49e29c84bc8087 0x49c25585bb095d 0xf1c014819d0526)) (q (w 0xd22014c0290332 0xd5c08b4127888a 0x7ee2b883ea83bb 0x29c1bb839f07b1) (w 0xa62d6802883fb 0xa6014819b0969 0x1102155c44703a9 0x13a405d434983de))) (q (q (w 0xe7e01182ba86ef 0xf021e6c1eb08e6 0x6ec20d43c18666 0xa2411341ad835a) (w 0x61c09781d68513 0x40c2412f836a 0xea41a6836d0216 0x72c053816b032a)) (q (w 0x10f40978193039a 0xfac188853509ea 0x4441a084fd07da 0x6259819f097a) (w 0xfa085c1e90461 0x3ac13f403f814a 0x21400040a582d6 0x61622b80be8003)))) (q (q (q (w 0xb020c9c0010979 0x64c25941b5852e 0x9bc0b0851e8327 0x8f412a8230852f) (w 0x956055840c847b 0x151a160c08f02c5 0xd061b281e30ada 0xc06180829b0569)) (q (w 0x157a077c01701dd 0x2ea096c0bb025a 0x29c04283658a6e 0x170c060436d82d6) (w 0x15d2206c1b7010a 0xf7410c441b8a06 0x6541ce81268433 0x16f41a9412787b2))) (q (q (w 0x7f41d08126873b 0xf6608281fd814e 0x7f608281f503f9 0x12fa1eec0750139) (w 0x10e02184c106ae 0x16420fec35903f9 0xbdc1964441835a 0x75222bc26b088b)) (q (w 0x110622081cd02aa 0x75c0e9815d088d 0x9b61368444891b 0x6ee0dd815903ad) (w 0x9ee141827b0461 0xcac19382eb07e5 0x6b40e681568507 0xb20d6c2e3091a))))) (q (q (q (q (w 0xaf41ce402d8152 0x9b40d642bd83de 0x9b6053850e835b 0x87a032c0650019) (w 0x12ca1cec2270066 0xb408440998132 0x72c22383a902c6 0x9e41408230805b)) (q (w 0x111609182268213 0xb22255c2990a9d 0x157415442c98532 0xcdc1b383088553) (w 0x151c15d83a30536 0xdfc1ca44af83c6 0xdfe094822b0502 0xb742d385050421))) (q (q (w 0xad4184822f05b6 0x3414e807500ee 0x87c11380590066 0x12bc0f1839306ce) (w 0xb6c16540598792 0x94414082310422 0x2c03a8223044e 0x67415a809d0246)) (q (w 0xcdc19f83a301ea 0x78c02c85af092e 0x69a02cc3c9095e 0x88c184803505b6) (w 0x30c094837f001a 0x3ec04980c5018e 0x8c15a818b033e 0x125c19b833f0746)))) (q (q (q (w 0x1641e484af03c6 0x1de07f85aa80b3 0xef406881a50322 0x3ac27c843509ea) (w 0x60c041818101da 0x74421b853502d6 0x1dc1d840c782c2 0x13d404180c7075a)) (q (w 0x3b40758183086a 0x10dc29a816b0302 0x139c0db816103a2 0xf2427240778942) (w 0x67425b807709ba 0x111c21b81ba80ef 0x9540c081630a6a 0x20c047816b014a))) (q (q (w 0x37a063c1cd0396 0x42c00683150162 0xab406684d103d6 0x5dc1fe853d01ae) (w 0x1cc001808300c2 0x1312001c1d901ca 0x3c0f1811d06b6 0xab403084d101da)) (q (w 0xff429e858f01ae 0x7640c18177084a 0xa6c17f82b680c3 0x1f404884d10216) (w 0xe6400181a300c2 0x16842c0841e8007 0x13840c0810506ae 0x5ac19f849701d2))))))) (q (q (q (q (q (q (w 0xc5417f833080c3 0x78c0f4810b051a 0xc03583e109a2 0xeac1e8824d00c2) (w 0x3940b583bd072e 0xd7c1b0835d02c2 0x194070400389ca 0xadc14680c30126)) (q (w 0x42c18a829b0662 0x3940f181e903d6 0xcdc1d182b480c3 0xf44268824d00c2) (w 0x139417382ed05f6 0xe8c23b406b86ba 0x3a4063833909ae 0x10c421481810306))) (q (q (w 0xf5c03580030946 0xd741b0844707a6 0x72c0e681c902d6 0x166c26b400389ca) (w 0x14440c184d1018e 0x1ae0b584310852 0x14b40ef824d00c1 0x60c07480eb00fa)) (q (w 0xbec268853b0302 0xefc17382fd05da 0x584001806b0946 0x137427383c909ca) (w 0x7240e681cb096e 0x6dc0ce816b00ee 0xd6c1c540038942 0x1ae232838880c3)))) (q (q (q (w 0xaba039c04d0845 0xfd404580c1002a 0x1de238848108f6 0xdb2058c1e3067d) (w 0x4405d40c3838a 0x70c2e24011817e 0x3361748228818f 0xef4068c3ab07a1)) (q (w 0x34206bc2f90366 0x6e40e840d1875a 0x68e0dc818281bf 0x14d4279850d0b11) (w 0x21405d83ed07d6 0xbec1498594834b 0x70e185846c834f 0x111a0e8c16503ad))) (q (q (w 0x22c0b141df837a 0x53c1be41eb8102 0x148a0a7c353069e 0x154c2b542298626) (w 0xa3621582aa849b 0xcfa155c0970571 0xd740f1822707fe 0x10e427c856f077e)) (q (w 0x5841ab83f7086e 0x138425b83c909ca 0x9dc11881bf0402 0xba617382ff0606) (w 0xbf61df854907ed 0x13e42d94315837e 0xe5c1de434f8a6a 0x9f4142823086bf))))) (q (q (q (q (w 0xa4c03884e684fb 0x3d425e42858052 0xc3c0f884ee81eb 0x616026818486c3) (w 0x10821c4c1630881 0xe9c19082dd85ba 0x14c414c82b9066a 0xe9a190c32309ae)) (q (w 0xc8c19a82b105ba 0xcd61ac84c485bb 0x9840f7820307b2 0xd1411884e100d2) (w 0xc2c1c9838f06ce 0xa6c2428337001a 0xae414883a3053a 0x29c25b82e705ba))) (q (q (w 0x13841bc84c280d3 0x2fc1f584f30b12 0xa6c0f484c5009a 0xadc15d84a50522) (w 0x29c25b80f900d2 0x62c19183cb0642 0x7f426240698312 0x15fc0b0806084c3)) (q (w 0xfc4261845506e2 0x1340fe80bf09c2 0xb761da80a7096e 0xccc25283c3066d) (w 0xb7616e84c503c6 0x146c21d830d0359 0x1024208858f0b2e 0xd5c0b08269022e)))) (q (q (q (w 0x13842bf8105014e 0xc8403483b505ba 0x12cc07481890316 0x134425e84a1096e) (w 0x10ec1fb406981ea 0x47608e858f037e 0x78c19782e9043d 0x62c1e384e7094a)) (q (w 0x5841ad811c8313 0xf1c27383c909ca 0x13740c484c5009a 0x12cc07a84b700d2) (w 0x134407484bd0942 0x3d6026840c80d3 0x8c0f1851307c9 0xfdc2bf411d894a))) (q (q (w 0xd7402c84e48313 0x6242d883f7076a 0x128c29a8437096e 0x6dc07481870852) (w 0x16617384b3010a 0x3a402c80f50989 0xe7a02cc4b3096e 0x78c28940f5804e)) (q (w 0x13420684b28313 0x3a402c811d098a 0x16625984b702f6 0x15ca08ec1890a8d) (w 0x5840ee41898a6a 0x14d40db857283bb 0x5841ab81170816 0x45e25b810509ca)))))) (q (q (q (q (q (w 0x32c036809300c9 0xcd408c406581c6 0x12a4032803d00b6 0x10dc0ca80db013e) (w 0x109429a84f50b1e 0x15fc0dc8573083e 0x12dc08281170702 0x1564106405b82d6)) (q (w 0x96412e810f0216 0x1b60f183330192 0x6dc06d8189086d 0x12dc03680650952) (w 0x138424b80ad0986 0x4d409d813900b6 0x16e0bd80e901f6 0x6dc13884d501b5))) (q (q (w 0x1382032c0e30952 0x13cc1618589057a 0x6e42bf406d89ea 0x11bc196857304de) (w 0x5ac242806d083e 0x1b4032852680db 0x9ec11f828e80cb 0x12ec11382010212)) (q (w 0xc8c03284c50446 0xe8c14882e7000e 0xae414c84d70536 0x7d40934065812e) (w 0x19425b406d820a 0x16c00e802701ea 0xc2b4802781d2 0x58406f4027804e)))) (q (q (q (w 0x9e013805880b7 0x9941e74059833a 0x2dc0064065861e 0xe642c44093816a) (w 0x4cc2bf804f0776 0xb424683e702b6 0xac2038163000a 0x440eb800580fe)) (q (w 0x128c0ca80bb017e 0x13d42798311086e 0x107c21385350852 0x135c2a081cd0ae6) (w 0x5ac259809f0126 0x2fc00880048057 0x5ac05381950176 0xc4420f84f309ea))) (q (q (w 0x50421484a3084e 0x14d421b81d303ae 0xb6c18f8230800b 0xa6429885a70a3a) (w 0x12cc00285728023 0x89c24b8492800b 0xad411f8249013a 0xc7c18e82310216)) (q (w 0xa642d380110246 0x3a4015800509ae 0x3dc02c811102f6 0x6dc2688069004e) (w 0x8240a5400580d2 0x9e14e84668023 0xaaa015c31d0215 0xe8c19d402d83ca))))) (q (q (q (q (w 0xada027c1e30a8e 0xea02cc29d012a 0x1d42bc403b8666 0x1fe003809c80d3) (w 0x95c2d1802b0569 0xbec18a40978b4e 0xae18f802a815b 0xc2205bc3770659)) (q (w 0x2cc2ad40c9847e 0x78c1d1856a81bf 0x116c10f40f58a8e 0x159a07bc03703c6) (w 0xb3416581ef0616 0x169c03a800c8213 0x2c03f40758a4a 0x142c03a85308017))) (q (q (w 0x1574221407f8532 0x120423d84290122 0x8742a2411788e2 0xccc090812306a6) (w 0x49e239800c8233 0x49e09380f90019 0x4ce026846307ed 0x1c209ac10b066d)) (q (w 0x133427184d30526 0xa6c00582b880e3 0x92c12384968273 0x52e14082268277) (w 0xefc0a082390a59 0x4c40d981d703a6 0x37e18e80de8283 0x1920adc29f0451)))) (q (q (q (w 0x29c20d406583e2 0x1b61ac806c8313 0xef20d3c087034d 0xbba0f2c3ab05a6) (w 0xccc28c41f184d6 0x16440ef81d48403 0xfc27e81eb0856 0x15da01fc3f5057e)) (q (w 0xc6403f407380e6 0x77e074852a83ab 0x82614d82ff07c9 0x43c11580070b6d) (w 0x133a0a7c333029e 0xafc1c4420d85e6 0xdd40808346843b 0x6bc0b8845c8203))) (q (q (w 0x4fc1a4854482e3 0x46c2cf80fd01d2 0x46e02685630ade 0x2be0df82f9015d) (w 0x8a61788293054d 0xdc42a8811b0915 0xd6c0b0826f0986 0x2f605180bc8473)) (q (w 0x8c2123c25b0b49 0x87a125c24104a2 0x6c00642038406 0x976001819e84b7) (w 0xe1e583230005 0xfa2035c06b03ad 0xdc4137835b0706 0x1aa135c333068a))))))))) (q (q (q (q (q (q (q (q (w 0x65a035c26f02c2 0x6f420e42718252 0x6140e18218853f 0x9bc0268109013e) (w 0x8601082cc8213 0x139a0c2c2590019 0x69e0538029034e 0x1392078c0f109ad)) (q (w 0x125c1ae838f015a 0x12dc26b802909ce 0x11aa078c03b01e2 0x12420e1c2250722) (w 0x12cc26b80f103b2 0x5ac0d140f18336 0x5ac14284d68347 0xdba078c0f1097a))) (q (q (w 0x9141c7814f04e2 0x60407485450672 0x4440b582a30372 0x86601d8333076a) (w 0x125c0dc81d90891 0x1374178803b071e 0x128c213853d0792 0xe1a112c2190852)) (q (w 0x1bc13384a904e6 0x9042a280fb003a 0x150c09d835d048a 0x4a40a4815102f2) (w 0x13940a7819706b6 0x8642128455044a 0xed4199803b06e2 0x4440bd84c50546)))) (q (q (q (w 0x4ac1bd80088277 0x7b2004c3330252 0x65c1be810f0456 0xec00483c50666) (w 0x4ec27380f10546 0x139a004c17b0222 0x12a203dc3c700f6 0x77c2a2410f8866)) (q (w 0x145c23d81d90852 0x131413782f30aee 0x2425b85b9011a 0x4ac03d84dc8257) (w 0xb942bf407b82d6 0x2425b85b900f6 0x241e484dc8013 0x57a004c07b09ca))) (q (q (w 0xd6c0b084e70236 0xf242728199096e 0xf1c2628009097a 0x1ee00484bd03b6) (w 0x139208dc0090941 0x1392095c4dd0472 0x4ee01d838f04d6 0x59c1f883e308aa)) (q (w 0x12dc02683ef0182 0x131400484bd0332 0x12cc03d84dd0b5a 0x4340e140098236) (w 0xec01882010232 0x260788009040a 0x2426880050781 0xc409584c48063))))) (q (q (q (q (w 0xb5c0d0852c80f7 0x74c0aa832d049e 0x158417c845301aa 0x1ec1c0857f037e) (w 0x10f423d81bb08ae 0xfb418883f507f2 0x5ec04c804d0182 0x137401884c50012)) (q (w 0x1ac27240d580fa 0xce41b8835d071e 0x12f40db83330076 0x1314004800501aa) (w 0x492035c4dd0062 0x29c0a984d70042 0x2ec0eb803d013e 0x14d418884370182))) (q (q (w 0x140dc855f084e 0x6742598199097a 0x111c0ab40218012 0x3560b1848d0356) (w 0x10a405d812f0142 0x11402082bf07ea 0xc2c195845908f6 0x413784d700fe)) (q (w 0x12f425980210afe 0x1ac25b8199033a 0x24268807d0566 0x626e8031098a) (w 0x14c426b81990325 0x24268819d0002 0x7e00f81848083 0xd42020c041096d)))) (q (q (q (w 0x1394296823306f2 0xb0a035c16102b2 0x13d427981950b7e 0x72c03581d7086a) (w 0x19422e8295039a 0x6e40b58031098a 0x115c2c9845280d7 0x68c0c0801907aa)) (q (w 0x10dc21e85350a36 0x6e40b58031098a 0x38c00f80ca8033 0x2a400c80db0952) (w 0x1314081806b013e 0x139c0dc816b0062 0xa741d18291097a 0x1040c982b70536))) (q (q (w 0x426e853109ae 0x12a200cc00909a2 0x97c025816900c6 0x7c11e835d06f6) (w 0xce40f485870216 0xf142bf803b08e6 0xa7414d8019076a 0x76400282b70746)) (q (w 0x131400484d10002 0x6602081110062 0xde42c8823305c5 0x6341a282950352) (w 0xe941d1829b0afe 0xc4421e8361056e 0xc4262804d017e 0x140cd84b3014e)))))) (q (q (q (q (q (w 0x24268853109ae 0x66c259807b0702 0x137400080410032 0x29c0d4853e8003) (w 0xe94259818d009a 0x14c415b819b09ae 0x58401884c5000a 0xf242728199096e)) (q (w 0x85a00cc00909a2 0xfc407e83e3093a 0x5841ad81cf023e 0xc4262804d09ca) (w 0x56c0854041896e 0x3402084d70022 0x1f415980250132 0x5ec0cc80590032))) (q (q (w 0x134400083c903b2 0xf1c12e40118012 0x4400083230222 0x75427e84d68033) (w 0x6e40c184270622 0x6741e384b309ce 0x134403e8019096e 0x12f40b580010012)) (q (w 0xc6c1be40198022 0x9f4073833100ce 0x1240b2853e804b 0x29c1a880250952) (w 0x13140ce801f0966 0x135c0b584e50062 0xa741d182910a62 0x12f40dc82b70536)))) (q (q (q (w 0x641e384e70022 0x2426880010792 0xc8c00883c704ba 0x6fc27340018002) (w 0xb9c25b82fd0023 0x43a00cc4e709ca 0x484259801100de 0x4fc12f8019033a)) (q (w 0x4dc235819706fa 0xf0c09e836f0252 0xccc01d833906ba 0x2401884c5000a) (w 0x4627280010486 0x10a42518495077d 0x7e0b581b90306 0x1154199813b0671))) (q (q (w 0x13406083f107c6 0x7c25e819b0966 0x13742bf8021096e 0x1400883810792) (w 0xac41738031098a 0x4600484d10002 0xccc01d838f0671 0x12f200fc009000a)) (q (w 0x6740cc84b3010a 0xce41ae83c30032 0x400480050666 0x142a2801f0022) (w 0x6fc09940018012 0x460e581708013 0x6605581f70589 0x105a00fc16b0225))))) (q (q (q (q (w 0x95424c40218166 0x7e0b58431003e 0x88c11f8051051d 0xc2c2d34025843e) (w 0xabc109832c8063 0x8dc2d0403b8182 0xb2a020c385071a 0x89a024c2a1016a)) (q (w 0x12e0f1820904ee 0xa040f084450971 0x16608281dc80a3 0x13ea015c02b00fd) (w 0x7fc01040638216 0x19e0f281408043 0x6dc225839b0a41 0x284007816280d7))) (q (q (w 0x2ec06080d90146 0xafc1fa833d091a 0x1184251857c80df 0x1be0df806e80f7) (w 0x12f203fc17b0139 0x26c25e4095812a 0x26e0c584bc8133 0x67a04ec0f90979)) (q (w 0x5ec07d40b582f6 0x32e28484bc817f 0x12f206dc45f0979 0x170425e40e38a5e) (w 0x3c60bd83dc81cf 0x12f2013c0270979 0x5ec09c40f9824e 0x2e0bd800a81f7)))) (q (q (q (w 0x132a07ec17b0239 0x2840b141038002 0x43614383f68217 0x38c07c83a30a8d) (w 0x9c10f82270066 0x38e0d7829e8067 0x129414e800b04b5 0x141a025c3e50096)) (q (w 0xc0c17f823100d2 0xbc12d40698aaa 0xa640f185470442 0x8c413b845b062e) (w 0x1a42aa830305fe 0xa601484e6805f 0x1a629a84810551 0x3e6111824b066d))) (q (q (w 0x43e29984ed07bd 0x44e0e282f90935 0xa6c1d181e301f1 0x3e6087853309da) (w 0xc0c13b84030461 0x14c1f281e30412 0x3e40168533001a 0xb7c06280dc821f)) (q (w 0xe401a823105b6 0x14cc006854704a2 0x3e41f2823f005a 0x14cc00680530446) (w 0x89c0f180f9005a 0x78c299800d00a6 0x2c2016c0f9005a 0x6c02f83930246))))))) (q (q (q (q (q (q (w 0x9e4118829b0a8e 0x88c10f823f0516 0x8c201ac02d03c6 0x15340f180370602) (w 0x89c1c9833e806f 0x15e40f1801b0046 0x6c07882ca8037 0x6e14c8579005a)) (q (w 0x12e41bf8051017d 0x32425c8227003a 0xdc00d82db0612 0xd40f1802f040a) (w 0xf241e2843e8037 0xd400d80010422 0xb640b783088037 0xd0407e83a300aa))) (q (q (w 0x1c00580fb0a8e 0x1e01681e30036 0xe8c14e83cd00fd 0x78c00382b50576) (w 0x9e41014007805a 0x9c006401b8462 0xe7200ec1e3000e 0x32a00dc01b0502)) (q (w 0x72011c0e70746 0x1c01181e30036 0xe4c04d833e8037 0x341ce829b0a8e) (w 0x1c01380230036 0x29c096400783c6 0x36c04a800c8037 0x9dc019401d8af2)))) (q (q (q (w 0x6b2011c1e30412 0xc441fa843d08f6 0xde20e8282806b 0x14d40698017030d) (w 0x56c107401787f2 0xe6000822f029a 0x19a028c06f00f5 0x832029c24f0372)) (q (w 0xe842ca405585f2 0xd0c2c683f080bf 0x1342b2811f0182 0xd92033c16106ae) (w 0x8a4014406f811a 0x71417c83be80f7 0x75c2cc840e80ff 0x26e18f820a812b))) (q (q (w 0x402058c00701e9 0x23c00b40c586ae 0x29607680a4802f 0x12da064c19d096d) (w 0x161425b405d80ba 0x2fe08880be81a7 0x7e205ac1110169 0x1ec2808415046a)) (q (w 0x22c230846908f6 0x442da803f0102 0xfe05382950526 0xfea028c1bf00a1) (w 0x54007817f0742 0x152c246400f8026 0xd9c0f4833e8027 0xecc294805a802b))))) (q (q (q (q (w 0x584217405b8392 0x29203dc355009a 0x5cc08380590396 0x109427a858f0322) (w 0x206082816b083e 0x11f4251835f0801 0x127a045c41f0852 0x91c07040a5891e)) (q (w 0xdfc05f40db859e 0x3760f0814a817f 0x292070c161028d 0x1c26240a58532) (w 0x19c152821a81db 0x31a033c26f0aee 0x7ac2d440f582d6 0xbcc26840f982c6))) (q (q (w 0xafc214812e81f7 0x40602e84a681fb 0x292088c0c90959 0x324078800b0aaa) (w 0x3ec14c85310a16 0x13ea005c2e70002 0x42c009402b8056 0x28c046816b00de)) (q (w 0x152009c16b00de 0xc74118406f8056 0xb9c1da806e814b 0x15441b9836280df) (w 0x14d422a823b071a 0x9bc1fb84370876 0x3c61ac81b702c2 0xb9c01582f30205)))) (q (q (q (w 0x1f429880fa8207 0x78c262410b85ce 0xbdc17584fb01e2 0x42c17380fb09ca) (w 0x2e081806f0016 0xb9c1e2802b099d 0x152037c00b00de 0x2c03782a3078a)) (q (w 0x1561e384e68017 0x3c617d806f89ba 0x1342015c02b0991 0xb9c078802b03aa) (w 0xc5c031400b8016 0x14542af402b8626 0xfb4007808880c7 0x2140db80690026))) (q (q (w 0x28402280d4801f 0x2dc07e80c1017a 0x11ec1fa82bf04de 0x14c19640138aee) (w 0x13e421e847b064e 0x1161f6831107ea 0x25a029c5590461 0x45c19640898532)) (q (w 0x12e402b80be812f 0x2c009405781ba 0x4e25984e5010a 0x11c404f8031064d) (w 0x1312018c49b0176 0x16c2009c5690026 0x128c08381f301a2 0x10a41cb842d08fe)))))) (q (q (q (q (q (w 0x5ac0d180630936 0x427080850372 0x4c27284b309ce 0x1d2009c4c50016) (w 0xb1c2ce83050056 0x8c203ac29909ba 0xae18b802b0606 0x138205ec0c90025)) (q (w 0x22c2af40bf8002 0x7bc273851d00fa 0x127c04482570462 0x2fc0db80b301be) (w 0x22614c80010086 0x9bc26881b7012d 0x36a044c4dd0112 0x2cc18c80e500b6))) (q (q (w 0x405f83c709ce 0x2f40448013017a 0x1314272800b0026 0x116c12982c88027) (w 0x155418085a301ee 0x16e14c830703c6 0x12cc02d800f09a1 0x3e1e5800b0026)) (q (w 0x12a40ec805d0511 0x10dc1cc81d1055a 0x109c29a80630a7a 0x12cc26884f1011a) (w 0xbc1e384e70372 0x1394009800b001e 0x155c2b9400f816a 0xda419f80e900b2)))) (q (q (q (w 0x8406f823103c2 0x1bc19183cb036e 0xed4001402f89ca 0x3c06480bf005e) (w 0x11401840038026 0x137404284e70372 0xea007c3c9078a 0x109c1f684710a7a)) (q (w 0x4e26884f100d2 0x4e009808d09a1 0x4c1e281b909cd 0xf2426e84c5001e) (w 0xf24264400f8966 0xc005800e8027 0xbe1e284e6801f 0xc601782e509a1))) (q (q (w 0xc2009c2150025 0x1c0094031800e 0xf14005803109ce 0x3e2598003001e) (w 0x138426283590115 0xf140db84e70346 0x7bc118851d00fa 0x414c849f04ae)) (q (w 0x4e06f80b30192 0x13440dc809102e9 0x4e00983c509ce 0x8406f80570461) (w 0x3c00980010192 0x75a001c00b0006 0x29c0d2400b81e6 0x33c17580d8801f))))) (q (q (q (q (w 0x5c1a6818701de 0x5740b183a9011e 0x641eb81cd0396 0x12340e981d7036a) (w 0xafc214833d09e6 0xcac23d847108de 0x512009c1b704de 0xd8c24380eb00b2)) (q (w 0x146c030845705c2 0x2c27a856f08aa 0x10e421d843d015e 0xfdc0b0835b086a) (w 0x131200bc1b704de 0x135c25984e1001e 0x322007c0010006 0x5e186830f002e))) (q (q (w 0x6dc00b82970025 0x131400184d709ca 0x12c2007c00f09ba 0xc26b40138192) (w 0x6601a826c802f 0x64010c02d0965 0xc3418784e509a2 0x11ec01b40198052)) (q (w 0x62427b83f50286 0x29c13681b10382 0x12ca018c08506da 0x8426840358192) (w 0x5c00c80310052 0x89a00cc4e5001e 0x8613182750202 0x128c18780d700fd)))) (q (q (q (w 0x11c40e684290652 0x714089806b0346 0xe8c09a403185f2 0xaec115822d0492) (w 0xc403e80b10a8e 0x3241da81e30042 0x30c00981150222 0x132c062827e8027)) (q (w 0x3a40be8397009e 0x13e41a783bd0366 0x10d421b84f508fa 0xf8403e8083011e) (w 0x58408683f70772 0x1c2010c001038a 0x84258816b005a 0x3c00180c30026))) (q (q (w 0x5c00c82f9076a 0x6c00b400f89ba 0x71a009c085036e 0xeec17683d10396) (w 0xe5c1b98375077a 0x120c25184010696 0x60c041808f003e 0x5ac0828081018e)) (q (w 0x10c05f81f5036e 0x3c0008055006a 0x1314001801309ae 0x154007401989ca) (w 0xf418884fe8037 0x9dc173822702ee 0x2e4104804b03c6 0x12ca00fc1c5010a)))))))) (q (q (q (q (q (q (w 0x3c00b801f021e 0x1342007c01b0032 0x3c00b80350a72 0xc1f084c6802f) (w 0x1344040836a8033 0x40b0801909c2 0x5c00d800f09ca 0x5e13084e0801f)) (q (w 0x3a00cc1e708f1 0x4c01a401b805e 0x5b416084468027 0x71c04581cd01ea) (w 0x2ac08281b905f2 0xd640b5806d0152 0x135c00084e103ea 0x4e009801b0006))) (q (q (w 0x134400980ed001d 0x13741e4800e8027 0x454014400f8026 0xe00184d7001e) (w 0x1282007c2f50199 0x81c00e40138006 0x34a00dc0030532 0x264255401d8006)) (q (w 0x4e00984b2803f 0x113c2bd82d10899 0xd6c0b0804d020a 0x6c262402184de) (w 0xb408484e4805b 0x6c1e280430532 0x139c00980750002 0x11c226402d803a)))) (q (q (q (w 0x1c00b801c805f 0xd5c01740318002 0x9ec27282670952 0xc0f180330602) (w 0xc40538105098a 0xbe00084e1003a 0xbc00181fd01a5 0xb426b84e70026)) (q (w 0x7a016c00109c2 0x124006401f8006 0xae01c802b0a4a 0x54049825700a5) (w 0x7c14c82a3000a 0xa6401084e4800b 0x136200ac4c509ba 0x10c25f84df0212))) (q (q (w 0xac0008299002a 0x6c00e801f000a 0x8a002c01309ae 0x2425f40158006) (w 0x5a004c4d9002a 0x1400e8013000e 0xb9c05b40078002 0xe8c2a382b500fa)) (q (w 0x78c0198263049a 0x6e001802d076a 0xfdc19381bd0081 0x165c21a846f0912) (w 0x7341e88161020a 0x7e053826901c2 0xc9400780e30015 0x11d407183f28017))))) (q (q (q (q (w 0xf4400f800b05fa 0x58413480e1039a 0x4400d80430982 0x29c000802d052a) (w 0x7400981fd000e 0x7bc012400f800a 0xad41ec800d087e 0x136c1d183570196)) (q (w 0xcc00a8027049a 0xc01683b503c6 0x1c000800f002e 0x3e00e80050026) (w 0x113c1db80ff0015 0x9bc04a8065089a 0x10c25f804d00e6 0x1400980a70036))) (q (q (w 0x3c26f801d02c2 0x2401680070002 0x740028013014e 0x1c000800f09be) (w 0x4c41464005805a 0x13e420c80f90366 0x11c403b82bf07ea 0x17c0fd400788f6)) (q (w 0xbcc02840098176 0x104c04d80a48017 0xc16c80e7001a 0x4600284d0801f) (w 0x3c00483a30809 0x135c18580490b5a 0x1c01f810507b6 0xbc405c800109c2)))) (q (q (q (w 0x4c2bf8011003a 0x3042c582d4801f 0x7c413280790b5a 0x5c003841507b6) (w 0x131402682f10172 0x15fc0008011003a 0x1e2728013001e 0x872007c00501f5)) (q (w 0x39a00ac47b00ee 0x124165800d0746 0x54193830b0826 0x2404f80a10146) (w 0x3c00180b90b5a 0xc06981050022 0x135a004c00109c2 0x21c005400f8052))) (q (q (w 0x4c0048011001e 0x11ec0334009800e 0x1ec026818f08a2 0x10c26884c502c2) (w 0x1c1c08001003a 0x138400280130012 0xc04e40078002 0x1e00384dc8007)) (q (w 0x69c26840098792 0x1392005c00509ae 0xc00c40098012 0xebc273800d015a) (w 0x12400284d1078e 0x1c004801d0632 0xc08f84c48007 0x138408281610b5a)))))) (w 0x4004800509a2 0x2c00980b9003a 0x26 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2596467 : (runProg 5 (evenMask 217) (s2596467,get4 s2596467 0) p2596467).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h15 h16 h27 h28 h32 h44 h58 h59 h63 h64 h78 h79 h108 h114 h116 h122 h123 h127 h188
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u91 := (R u27 Z1341 27)
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have u14 := (R (R (R Z3960 u63 63) u78 78) u127 127)
  have u17 := (R (R Z4015 u63 63) u127 127)
  have u81 := (R (R Z4016 u63 63) u127 127)
  have u33 := (R (R Z4101 u63 63) u127 127)
  have u97 := (R (R Z4102 u63 63) u127 127)
  have u53 := (R (R Z4160 u63 63) u127 127)
  have u117 := (R (R Z4161 u63 63) u127 127)
  have u124 := (R (R (R Z4166 u60 60) u63 63) u127 127)
  have u128 := (R u124 (R (R (R (R Z3099 u108 108) u116 116) u122 122) u123 123) 124)
  have u92 := (R u124 (R (R (R (R Z3102 u108 108) u116 116) u122 122) u123 123) 124)
  have good : Claims4 f s2596467 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1797,Z3488,(R u1 Z3 1)⟩,⟨Z463,Z2049,Z3789,Z463⟩,⟨Z943,Z2361,Z943,Z943⟩,⟨(R (R Z1310 u28 28) u58 58),Z2859,(R (R Z1310 u28 28) u58 58),(R (R Z1310 u28 28) u58 58)⟩⟩,⟨⟨(R u65 Z68 65),(R Z1866 u108 108),Z3564,(R u65 Z68 65)⟩,⟨(R u27 Z515 27),(R u121 Z2106 121),Z3878,(R u27 Z515 27)⟩,⟨(R u92 Z1023 92),(R Z2429 u127 127),(R u92 Z1023 92),(R u92 Z1023 92)⟩,⟨(R u21 Z1461 21),(R u57 Z2928 57),(R u21 Z1461 21),(R u21 Z1461 21)⟩⟩,⟨⟨Z150,(R u101 Z1934 101),Z3620,Z150⟩,⟨(R (R (R Z591 u16 16) u28 28) u44 44),(R (R Z2193 u44 44) u59 59),Z4110,(R (R (R Z591 u16 16) u28 28) u44 44)⟩,⟨(R u21 Z1131 21),Z2594,(R u21 Z1131 21),(R u21 Z1131 21)⟩,⟨(R u14 Z1517 14),(R u128 Z3187 128),(R u14 Z1517 14),(R u14 Z1517 14)⟩⟩,⟨⟨(R Z270 u5 5),Z2009,Z3715,(R Z270 u5 5)⟩,⟨(R u79 Z775 79),(R u101 Z2316 101),(R (R Z4153 u63 63) u127 127),(R u79 Z775 79)⟩,⟨(R u32 Z1200 32),Z2768,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R u114 Z1750 114),Z3337,(R u114 Z1750 114),(R u114 Z1750 114)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1808,Z3508,(R u65 Z21 65)⟩,⟨Z473,Z2055,Z3826,Z473⟩,⟨(R u27 Z956 27),(R Z2379 u78 78),(R u27 Z956 27),(R u27 Z956 27)⟩,⟨(R u92 Z1316 92),(R Z2883 u64 64),(R u92 Z1316 92),(R u92 Z1316 92)⟩⟩,⟨⟨Z88,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z3570,Z88⟩,⟨(R u27 Z528 27),(R (R Z2140 u44 44) u58 58),(R (R Z3917 u63 63) u127 127),(R u27 Z528 27)⟩,⟨(R u85 Z1060 85),(R (R Z2459 u16 16) u64 64),(R u85 Z1060 85),(R u85 Z1060 85)⟩,⟨Z1500,Z3105,Z1500,Z1500⟩⟩,⟨⟨Z159,(R u101 Z1939 101),Z3653,Z159⟩,⟨(R u92 Z608 92),(R (R Z2217 u108 108) u123 123),Z4115,(R u92 Z608 92)⟩,⟨(R u85 Z1159 85),(R Z2618 u59 59),(R u85 Z1159 85),(R u85 Z1159 85)⟩,⟨Z1553,(R u128 (R u124 Z3307 124) 128),Z1553,Z1553⟩⟩,⟨⟨(R u79 Z344 79),Z2019,Z3724,(R u79 Z344 79)⟩,⟨Z883,Z2332,Z883,Z883⟩,⟨(R Z1230 u96 96),(R u114 Z2796 114),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨(R u114 Z1755 114),Z3378,(R u114 Z1755 114),(R u114 Z1755 114)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z1817 u97 97),Z3514,(R u1 Z37 1)⟩,⟨(R u14 Z478 14),Z2064,Z3832,(R u14 Z478 14)⟩,⟨Z989,(R (R Z2408 u15 15) u63 63),Z989,Z989⟩,⟨(R (R (R u27 Z1363 27) u28 28) u59 59),(R u128 Z2893 128),(R (R (R u27 Z1363 27) u28 28) u59 59),(R (R (R u27 Z1363 27) u28 28) u59 59)⟩⟩,⟨⟨(R u65 Z117 65),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3579,(R u65 Z117 65)⟩,⟨(R u79 Z543 79),Z2148,Z3936,(R u79 Z543 79)⟩,⟨(R u21 Z1078 21),(R Z2483 u108 108),(R u21 Z1078 21),(R u21 Z1078 21)⟩,⟨(R u14 Z1506 14),(R u121 Z3138 121),(R u14 Z1506 14),(R u14 Z1506 14)⟩⟩,⟨⟨Z174,(R u101 Z1985 101),Z3660,Z174⟩,⟨(R u14 Z678 14),(R Z2222 u123 123),(R (R Z4123 u63 63) u127 127),(R u14 Z678 14)⟩,⟨(R u85 Z1171 85),(R (R Z2642 u116 116) u123 123),(R u85 Z1171 85),(R u85 Z1171 85)⟩,⟨(R (R u32 (R Z1628 u28 28) 32) u64 64),Z3319,(R (R u32 (R Z1628 u28 28) 32) u64 64),(R (R u32 (R Z1628 u28 28) 32) u64 64)⟩⟩,⟨⟨Z404,Z2029,Z3759,Z404⟩,⟨(R (R Z908 u17 17) u50 50),Z2341,(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,⟨(R u57 (R u27 Z1248 27) 57),Z2806,(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨Z1770,Z3436,Z1770,Z1770⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z1843 u44 44),Z3521,(R u1 Z43 1)⟩,⟨Z501,(R u121 Z2093 121),Z3868,Z501⟩,⟨(R Z1013 u28 28),(R u79 Z2415 79),(R Z1013 u28 28),(R Z1013 u28 28)⟩,⟨(R u124 (R u92 Z1435 92) 124),(R u57 Z2924 57),(R u124 (R u92 Z1435 92) 124),(R u124 (R u92 Z1435 92) 124)⟩⟩,⟨⟨(R u65 Z129 65),(R u37 Z1908 37),Z3616,(R u65 Z129 65)⟩,⟨Z565,(R (R Z2167 u108 108) u122 122),Z4041,Z565⟩,⟨(R u85 Z1108 85),(R (R (R u114 Z2589 114) u116 116) u122 122),(R u85 Z1108 85),(R u85 Z1108 85)⟩,⟨(R u32 Z1513 32),(R (R Z3179 u58 58) u64 64),(R u32 Z1513 32),(R u32 Z1513 32)⟩⟩,⟨⟨Z183,(R u101 Z1996 101),Z3670,Z183⟩,⟨(R (R u14 Z697 14) u16 16),(R u37 Z2296 37),Z4134,(R (R u14 Z697 14) u16 16)⟩,⟨(R u32 Z1193 32),Z2657,(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z1712,Z3327,Z1712,Z1712⟩⟩,⟨⟨(R u65 Z449 65),Z2043,Z3763,(R u65 Z449 65)⟩,⟨(R u114 Z929 114),(R u14 Z2345 14),(R u114 Z929 114),(R u114 Z929 114)⟩,⟨(R (R Z1282 u81 81) u91 91),Z2838,(R (R Z1282 u81 81) u91 91),(R (R Z1282 u81 81) u91 91)⟩,⟨Z1782,Z3452,Z1782,Z1782⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),Z1798,Z3491,(R u1 Z5 1)⟩,⟨(R u14 Z465 14),Z2050,Z3792,(R u14 Z465 14)⟩,⟨(R u27 Z944 27),Z2366,(R u27 Z944 27),(R u27 Z944 27)⟩,⟨(R (R Z1311 u28 28) u58 58),(R Z2880 u64 64),(R (R Z1311 u28 28) u58 58),(R (R Z1311 u28 28) u58 58)⟩⟩,⟨⟨(R u65 Z69 65),(R (R Z1868 u108 108) u116 116),Z3566,(R u65 Z69 65)⟩,⟨(R u27 Z520 27),Z2117,Z3879,(R u27 Z520 27)⟩,⟨(R u92 Z1029 92),Z2435,(R u92 Z1029 92),(R u92 Z1029 92)⟩,⟨(R u21 Z1467 21),(R u121 Z2942 121),(R u21 Z1467 21),(R u21 Z1467 21)⟩⟩,⟨⟨Z155,(R u101 Z1936 101),Z3632,Z155⟩,⟨(R u92 Z594 92),(R (R Z2194 u44 44) u59 59),Z4112,(R u92 Z594 92)⟩,⟨(R u21 Z1140 21),Z2613,(R u21 Z1140 21),(R u21 Z1140 21)⟩,⟨Z1518,(R u128 Z3198 128),Z1518,Z1518⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),Z2011,Z3716,(R (R Z298 u69 69) u78 78)⟩,⟨(R u79 Z808 79),(R u101 Z2317 101),Z4163,(R u79 Z808 79)⟩,⟨Z1201,(R (R Z2778 u50 50) u53 53),Z1201,Z1201⟩,⟨(R u114 Z1752 114),Z3339,(R u114 Z1752 114),(R u114 Z1752 114)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1809,Z3509,(R u65 Z25 65)⟩,⟨Z474,Z2056,Z3828,Z474⟩,⟨(R Z959 u17 17),Z2382,(R Z959 u17 17),(R Z959 u17 17)⟩,⟨(R u92 Z1328 92),(R Z2884 u64 64),(R u92 Z1328 92),(R u92 Z1328 92)⟩⟩,⟨⟨(R u1 Z91 1),(R u101 Z1889 101),Z3572,(R u1 Z91 1)⟩,⟨(R u27 Z532 27),(R (R Z2141 u44 44) u58 58),Z3923,(R u27 Z532 27)⟩,⟨(R u85 Z1066 85),(R (R (R Z2460 u16 16) u44 44) u64 64),(R u85 Z1066 85),(R u85 Z1066 85)⟩,⟨(R u32 Z1501 32),(R u57 Z3111 57),(R u32 Z1501 32),(R u32 Z1501 32)⟩⟩,⟨⟨Z160,(R u101 Z1941 101),Z3654,Z160⟩,⟨(R Z613 u108 108),(R (R Z2219 u108 108) u123 123),Z4117,(R Z613 u108 108)⟩,⟨(R u85 Z1166 85),(R Z2619 u59 59),(R u85 Z1166 85),(R u85 Z1166 85)⟩,⟨(R u32 (R u27 Z1554 27) 32),(R u128 (R (R Z3314 u96 96) u127 127) 128),(R u32 (R u27 Z1554 27) 32),(R u32 (R u27 Z1554 27) 32)⟩⟩,⟨⟨Z353,Z2022,Z3752,Z353⟩,⟨Z894,(R u14 Z2333 14),Z894,Z894⟩,⟨(R u57 (R u27 Z1239 27) 57),(R u114 Z2797 114),(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨(R u114 Z1758 114),Z3432,(R u114 Z1758 114),(R u114 Z1758 114)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1831,Z3515,(R u1 Z38 1)⟩,⟨Z489,(R u57 Z2067 57),Z3854,Z489⟩,⟨Z990,Z2409,Z990,Z990⟩,⟨(R (R (R u27 Z1364 27) u28 28) u59 59),(R u128 Z2899 128),(R (R (R u27 Z1364 27) u28 28) u59 59),(R (R (R u27 Z1364 27) u28 28) u59 59)⟩⟩,⟨⟨(R u65 Z118 65),Z1905,Z3589,(R u65 Z118 65)⟩,⟨(R u79 Z545 79),Z2152,(R (R Z3939 u63 63) u127 127),(R u79 Z545 79)⟩,⟨(R u21 Z1080 21),(R u121 (R u114 Z2516 114) 121),(R u21 Z1080 21),(R u21 Z1080 21)⟩,⟨(R u14 Z1510 14),(R (R Z3155 u117 117) u127 127),(R u14 Z1510 14),(R u14 Z1510 14)⟩⟩,⟨⟨Z176,(R u101 Z1986 101),Z3663,Z176⟩,⟨(R (R u14 Z692 14) u16 16),(R u37 Z2278 37),Z4129,(R (R u14 Z692 14) u16 16)⟩,⟨Z1182,(R (R Z2644 u116 116) u123 123),Z1182,Z1182⟩,⟨(R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64),Z3321,(R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64),(R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64)⟩⟩,⟨⟨Z406,Z2030,Z3760,Z406⟩,⟨(R u114 Z922 114),(R u14 Z2342 14),(R u114 Z922 114),(R u114 Z922 114)⟩,⟨(R u57 (R u27 Z1251 27) 57),Z2812,(R u57 (R u27 Z1251 27) 57),(R u57 (R u27 Z1251 27) 57)⟩,⟨Z1771,Z3437,Z1771,Z1771⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z1844 u44 44),Z3524,(R u65 Z63 65)⟩,⟨Z505,(R u121 Z2096 121),Z3874,Z505⟩,⟨(R Z1014 u28 28),(R u79 Z2417 79),(R Z1014 u28 28),(R Z1014 u28 28)⟩,⟨(R u124 (R u92 Z1436 92) 124),(R u57 Z2925 57),(R u124 (R u92 Z1436 92) 124),(R u124 (R u92 Z1436 92) 124)⟩⟩,⟨⟨(R u65 Z130 65),(R u37 Z1910 37),Z3617,(R u65 Z130 65)⟩,⟨(R (R (R Z588 u16 16) u28 28) u44 44),(R (R Z2169 u108 108) u122 122),Z4048,(R (R (R Z588 u16 16) u28 28) u44 44)⟩,⟨(R u85 Z1109 85),(R (R (R u114 Z2591 114) u116 116) u122 122),(R u85 Z1109 85),(R u85 Z1109 85)⟩,⟨(R u32 (R u14 Z1514 14) 32),(R (R Z3180 u58 58) u64 64),(R u32 (R u14 Z1514 14) 32),(R u32 (R u14 Z1514 14) 32)⟩⟩,⟨⟨Z185,(R u101 Z1997 101),Z3708,Z185⟩,⟨(R u79 Z771 79),(R u101 Z2304 101),Z4137,(R u79 Z771 79)⟩,⟨(R u32 Z1196 32),Z2666,(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z1730,Z3328,Z1730,Z1730⟩⟩,⟨⟨Z455,Z2044,Z3764,Z455⟩,⟨(R Z930 u81 81),(R u14 Z2348 14),(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z1288,Z2851,Z1288,Z1288⟩,⟨Z1785,Z3454,Z1785,Z1785⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z1799,Z3501,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨(R u14 Z471 14),Z2052,Z3816,(R u14 Z471 14)⟩,⟨(R u27 Z945 27),Z2367,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z2881 u64 64),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩⟩,⟨⟨(R u65 Z70 65),(R (R Z1869 u108 108) u116 116),Z3568,(R u65 Z70 65)⟩,⟨Z521,Z2135,Z3881,Z521⟩,⟨(R Z1038 u116 116),Z2437,(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨Z1470,(R u121 Z2944 121),Z1470,Z1470⟩⟩,⟨⟨Z156,(R u101 Z1937 101),Z3645,Z156⟩,⟨(R u92 Z603 92),(R (R Z2195 u44 44) u59 59),(R (R Z4113 u63 63) u127 127),(R u92 Z603 92)⟩,⟨(R u21 Z1142 21),(R Z2615 u59 59),(R u21 Z1142 21),(R u21 Z1142 21)⟩,⟨(R u14 Z1519 14),(R u128 (R u124 Z3301 124) 128),(R u14 Z1519 14),(R u14 Z1519 14)⟩⟩,⟨⟨(R u79 Z331 79),Z2016,Z3721,(R u79 Z331 79)⟩,⟨(R u79 Z810 79),(R u101 Z2322 101),(R (R Z4164 u63 63) u127 127),(R u79 Z810 79)⟩,⟨(R u32 Z1202 32),(R u114 Z2790 114),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z1753,Z3341,Z1753,Z1753⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R Z1813 u97 97),Z3510,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨Z475,Z2060,Z3829,Z475⟩,⟨Z969,Z2383,Z969,Z969⟩,⟨(R Z1339 u122 122),(R Z2885 u64 64),(R Z1339 u122 122),(R Z1339 u122 122)⟩⟩,⟨⟨(R u1 Z92 1),(R u101 Z1891 101),Z3574,(R u1 Z92 1)⟩,⟨(R u79 Z539 79),(R Z2142 u58 58),Z3929,(R u79 Z539 79)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨(R u32 (R u14 Z1503 14) 32),(R u57 Z3112 57),(R u32 (R u14 Z1503 14) 32),(R u32 (R u14 Z1503 14) 32)⟩⟩,⟨⟨Z161,Z1958,Z3656,Z161⟩,⟨Z618,(R (R Z2220 u108 108) u123 123),Z4120,Z618⟩,⟨(R u85 Z1167 85),Z2636,(R u85 Z1167 85),(R u85 Z1167 85)⟩,⟨(R u32 (R u27 Z1558 27) 32),Z3317,(R u32 (R u27 Z1558 27) 32),(R u32 (R u27 Z1558 27) 32)⟩⟩,⟨⟨Z400,Z2025,Z3756,Z400⟩,⟨Z897,(R u14 Z2339 14),Z897,Z897⟩,⟨(R u57 Z1242 57),(R u114 Z2798 114),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z1760 u97 97),Z3433,(R Z1760 u97 97),(R Z1760 u97 97)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z1840 u44 44),Z3517,(R u1 Z39 1)⟩,⟨Z495,(R u57 Z2076 57),Z3861,Z495⟩,⟨(R Z1010 u28 28),(R u79 Z2412 79),(R Z1010 u28 28),(R Z1010 u28 28)⟩,⟨(R (R (R u27 Z1365 27) u28 28) u59 59),(R Z2908 u116 116),(R (R (R u27 Z1365 27) u28 28) u59 59),(R (R (R u27 Z1365 27) u28 28) u59 59)⟩⟩,⟨⟨(R u65 Z127 65),(R u37 Z1906 37),Z3614,(R u65 Z127 65)⟩,⟨(R u79 Z551 79),(R (R Z2164 u108 108) u122 122),Z4017,(R u79 Z551 79)⟩,⟨(R u85 Z1103 85),(R u114 Z2577 114),(R u85 Z1103 85),(R u85 Z1103 85)⟩,⟨(R u32 Z1511 32),Z3158,(R u32 Z1511 32),(R u32 Z1511 32)⟩⟩,⟨⟨Z177,(R u101 Z1987 101),Z3665,Z177⟩,⟨(R (R u14 Z694 14) u16 16),(R u37 Z2287 37),Z4131,(R (R u14 Z694 14) u16 16)⟩,⟨(R u32 Z1187 32),Z2653,(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64),Z3322,(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64),(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64)⟩⟩,⟨⟨(R u65 Z434 65),Z2031,Z3761,(R u65 Z434 65)⟩,⟨(R u114 Z924 114),Z2343,(R u114 Z924 114),(R u114 Z924 114)⟩,⟨(R u121 Z1271 121),Z2813,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z1773,Z3439,Z1773,Z1773⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1848,Z3525,(R u65 Z64 65)⟩,⟨(R Z506 u78 78),(R u121 Z2100 121),Z3875,(R Z506 u78 78)⟩,⟨(R Z1015 u28 28),(R u79 Z2421 79),(R Z1015 u28 28),(R Z1015 u28 28)⟩,⟨(R u124 (R u92 Z1440 92) 124),(R u57 Z2926 57),(R u124 (R u92 Z1440 92) 124),(R u124 (R u92 Z1440 92) 124)⟩⟩,⟨⟨Z141,(R u101 Z1932 101),Z3618,Z141⟩,⟨(R (R Z589 u28 28) u44 44),Z2188,(R (R Z4049 u63 63) u127 127),(R (R Z589 u28 28) u44 44)⟩,⟨(R u85 Z1112 85),(R (R u114 Z2592 114) u122 122),(R u85 Z1112 85),(R u85 Z1112 85)⟩,⟨(R u32 Z1515 32),(R (R Z3181 u58 58) u64 64),(R u32 Z1515 32),(R u32 Z1515 32)⟩⟩,⟨⟨Z186,(R u101 Z1998 101),Z3710,Z186⟩,⟨(R u79 Z772 79),(R u101 Z2310 101),(R (R Z4140 u63 63) u127 127),(R u79 Z772 79)⟩,⟨(R u32 Z1197 32),Z2753,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R (R Z1735 u33 33) u50 50),Z3331,(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩⟩,⟨⟨Z459,Z2046,Z3784,Z459⟩,⟨Z936,(R u14 Z2349 14),Z936,Z936⟩,⟨Z1296,(R (R Z2856 u117 117) u127 127),Z1296,Z1296⟩,⟨(R Z1788 u33 33),Z3456,(R Z1788 u33 33),(R Z1788 u33 33)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1800,Z3505,(R u65 Z19 65)⟩,⟨(R u14 Z472 14),Z2054,Z3820,(R u14 Z472 14)⟩,⟨(R u27 Z954 27),Z2372,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R (R Z1314 u28 28) u58 58),Z2882,(R (R Z1314 u28 28) u58 58),(R (R Z1314 u28 28) u58 58)⟩⟩,⟨⟨(R u65 Z71 65),(R (R Z1870 u108 108) u116 116),Z3569,(R u65 Z71 65)⟩,⟨(R u27 Z522 27),(R (R Z2138 u44 44) u58 58),Z3895,(R u27 Z522 27)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨(R u85 Z1487 85),(R (R (R u121 Z2945 121) u122 122) u123 123),(R u85 Z1487 85),(R u85 Z1487 85)⟩⟩,⟨⟨Z158,(R u101 Z1938 101),Z3651,Z158⟩,⟨(R u92 Z605 92),Z2207,Z4114,(R u92 Z605 92)⟩,⟨(R u85 Z1156 85),(R Z2616 u59 59),(R u85 Z1156 85),(R u85 Z1156 85)⟩,⟨(R (R Z1550 u78 78) u96 96),(R u128 (R u124 Z3302 124) 128),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩⟩,⟨⟨(R u79 Z334 79),Z2017,Z3722,(R u79 Z334 79)⟩,⟨(R u79 Z812 79),Z2329,(R (R Z4167 u63 63) u127 127),(R u79 Z812 79)⟩,⟨Z1214,(R u114 Z2791 114),Z1214,Z1214⟩,⟨(R u114 Z1754 114),Z3352,(R u114 Z1754 114),(R u114 Z1754 114)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z1814 u97 97),Z3512,(R u1 Z36 1)⟩,⟨(R u14 Z476 14),Z2061,Z3830,(R u14 Z476 14)⟩,⟨(R (R Z983 u81 81) u91 91),Z2387,(R (R Z983 u81 81) u91 91),(R (R Z983 u81 81) u91 91)⟩,⟨(R u27 Z1358 27),(R u128 Z2887 128),(R u27 Z1358 27),(R u27 Z1358 27)⟩⟩,⟨⟨(R u65 Z116 65),(R u101 Z1895 101),Z3578,(R u65 Z116 65)⟩,⟨Z542,(R (R Z2143 u44 44) u58 58),Z3931,Z542⟩,⟨(R u21 Z1077 21),(R u128 Z2475 128),(R u21 Z1077 21),(R u21 Z1077 21)⟩,⟨(R u32 Z1504 32),(R u121 Z3137 121),(R u32 Z1504 32),(R u32 Z1504 32)⟩⟩,⟨⟨Z164,(R u37 Z1960 37),Z3658,Z164⟩,⟨(R (R Z644 u5 5) u15 15),(R (R Z2221 u108 108) u123 123),Z4122,(R (R Z644 u5 5) u15 15)⟩,⟨(R u85 Z1168 85),(R (R Z2641 u116 116) u123 123),(R u85 Z1168 85),(R u85 Z1168 85)⟩,⟨(R (R (R Z1601 u91 91) u96 96) u127 127),Z3318,(R (R (R Z1601 u91 91) u96 96) u127 127),(R (R (R Z1601 u91 91) u96 96) u127 127)⟩⟩,⟨⟨Z402,Z2028,Z3758,Z402⟩,⟨(R (R Z906 u17 17) u50 50),Z2340,(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,⟨(R u57 Z1245 57),(R Z2803 u117 117),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z1765,Z3434,Z1765,Z1765⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z1842 u44 44),Z3519,(R u1 Z41 1)⟩,⟨Z500,(R u57 Z2080 57),Z3866,Z500⟩,⟨(R Z1011 u28 28),Z2413,(R Z1011 u28 28),(R Z1011 u28 28)⟩,⟨(R (R (R u27 Z1366 27) u28 28) u59 59),(R u57 Z2923 57),(R (R (R u27 Z1366 27) u28 28) u59 59),(R (R (R u27 Z1366 27) u28 28) u59 59)⟩⟩,⟨⟨(R u65 Z128 65),(R u37 Z1907 37),Z3615,(R u65 Z128 65)⟩,⟨(R u79 Z556 79),(R (R Z2166 u108 108) u122 122),(R (R Z4033 u63 63) u127 127),(R u79 Z556 79)⟩,⟨(R u85 Z1106 85),(R (R (R u114 Z2588 114) u116 116) u122 122),(R u85 Z1106 85),(R u85 Z1106 85)⟩,⟨(R u32 (R u14 Z1512 14) 32),Z3178,(R u32 (R u14 Z1512 14) 32),(R u32 (R u14 Z1512 14) 32)⟩⟩,⟨⟨Z182,(R u101 Z1995 101),Z3668,Z182⟩,⟨(R u14 Z696 14),(R u37 Z2291 37),(R (R Z4132 u63 63) u127 127),(R u14 Z696 14)⟩,⟨(R u32 Z1191 32),Z2654,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64),Z3325,(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64),(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64)⟩⟩,⟨⟨(R u65 Z440 65),Z2042,Z3762,(R u65 Z440 65)⟩,⟨(R u114 Z925 114),(R u14 Z2344 14),(R u114 Z925 114),(R u114 Z925 114)⟩,⟨(R u121 Z1280 121),(R (R Z2832 u53 53) u63 63),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z1774,Z3447,Z1774,Z1774⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z1865 u108 108) u116 116),Z3563,(R u65 Z65 65)⟩,⟨Z512,(R u121 Z2102 121),Z3876,Z512⟩,⟨(R u92 Z1017 92),(R u79 Z2426 79),(R u92 Z1017 92),(R u92 Z1017 92)⟩,⟨(R (R u92 (R Z1441 u91 91) 92) u96 96),(R u57 Z2927 57),(R (R u92 (R Z1441 u91 91) 92) u96 96),(R (R u92 (R Z1441 u91 91) 92) u96 96)⟩⟩,⟨⟨Z149,(R u101 Z1933 101),Z3619,Z149⟩,⟨(R (R (R Z590 u16 16) u28 28) u44 44),(R (R Z2191 u44 44) u59 59),Z4107,(R (R (R Z590 u16 16) u28 28) u44 44)⟩,⟨Z1129,(R (R (R u114 Z2593 114) u116 116) u122 122),Z1129,Z1129⟩,⟨(R u32 (R u14 Z1516 14) 32),(R (R Z3184 u58 58) u64 64),(R u32 (R u14 Z1516 14) 32),(R u32 (R u14 Z1516 14) 32)⟩⟩,⟨⟨Z188,(R u101 Z2000 101),Z3713,Z188⟩,⟨(R u79 Z773 79),(R u101 Z2311 101),Z4150,(R u79 Z773 79)⟩,⟨(R u32 Z1199 32),Z2767,(R u32 Z1199 32),(R u32 Z1199 32)⟩,⟨Z1749,Z3333,Z1749,Z1749⟩⟩,⟨⟨Z462,Z2048,Z3786,Z462⟩,⟨(R u27 Z941 27),Z2356,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R Z1309 u28 28),(R (R Z2858 u117 117) u127 127),(R Z1309 u28 28),(R Z1309 u28 28)⟩,⟨Z1796,Z3458,Z1796,Z1796⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2596467 ok2596467)
