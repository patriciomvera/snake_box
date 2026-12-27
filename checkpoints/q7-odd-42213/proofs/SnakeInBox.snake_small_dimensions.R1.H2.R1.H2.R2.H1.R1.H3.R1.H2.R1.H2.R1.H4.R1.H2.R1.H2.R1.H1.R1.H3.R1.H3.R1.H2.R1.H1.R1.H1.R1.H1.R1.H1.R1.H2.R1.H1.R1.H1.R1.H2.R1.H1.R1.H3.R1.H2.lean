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
private def s2588912 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539327) (lf 57349) (lf 57349)) (lf 26940786663433) (lf 14832738501) (lf 1076488969238724782)) (node (node (lf 40134926016521) (lf 16107044899) (lf 40134926016521) (lf 40134926016521)) (lf 3288719401) (lf 5704933395) (lf 141304224522429)) (node (node (lf 29139004497941) (lf 131955623329876) (lf 29139004497941) (lf 29139004497941)) (lf 4094124059) (lf 53332555767885) (lf 3375401)) (node (lf 33537051025429) (lf 56630687948871) (lf 129757540286628) (lf 3359063))) (node (node (node (lf 1409359877) (lf 138548129792016) (lf 1409359877) (lf 1409359877)) (lf 828759099802173604) (lf 100949364644900102929432590) (lf 141303419347121)) (node (node (lf 92919001391241) (lf 131952670539816) (lf 92919001391241) (lf 92919001391241)) (lf 132503030800529) (lf 12544200348022960848916) (lf 141303956250849)) (node (node (lf 117108257235077) (lf 15435915366) (lf 117108257235077) (lf 117108257235077)) (lf 8389107757) (lf 139103322218701) (lf 3473717)) (node (lf 999903581619568782) (lf 8486430125394151096454) (lf 127008761233574) (lf 3490145))) (node (node (node (lf 13221666949) (lf 16644243480) (lf 13221666949) (lf 13221666949)) (lf 1053944579064430754) (lf 53331750395977) (lf 2056371)) (node (node (lf 13892968591) (lf 13423370312) (lf 13892968591) (lf 13892968591)) (lf 29140480991253) (lf 1540278906820018198) (lf 3482023)) (node (lf 118207768879251) (lf 1597507) (lf 15101321435) (lf 3440961)) (node (lf 1351717) (lf 12101532530700077023240) (lf 2056427) (lf 3309933))) (node (node (node (lf 13355901063) (lf 2031644) (lf 13355901063) (lf 13355901063)) (lf 3288719399) (lf 123709085556937) (lf 1007675)) (node (node (lf 10134659219) (lf 16912449603) (lf 10134659219) (lf 10134659219)) (lf 846776247694688404) (lf 14832853203) (lf 3424537)) (node (lf 101715094462601) (lf 13758963909) (lf 141302345490593) (lf 3162443)) (node (lf 56628003282983) (lf 1695939) (lf 9298240007368015970476) (lf 3252619)))) (node (node (node (node (lf 9518817198302440767492) (lf 92368640737296) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 10920688686960707141640) (lf 14832738445) (lf 62129856913457)) (node (node (lf 84122371432583) (lf 16912449571) (lf 84122371432583) (lf 84122371432583)) (lf 7583703085) (lf 14698586323) (lf 1153060609606779068)) (node (node (lf 46732801155093) (lf 126458199326806) (lf 46732801155093) (lf 46732801155093)) (lf 12819325083) (lf 53332555702301) (lf 3522857)) (node (lf 51131384569877) (lf 98531217785703672605851654) (lf 57731273252903) (lf 3490135))) (node (node (node (lf 2483200005) (lf 92369177608216) (lf 2483200005) (lf 2483200005)) (lf 828759099802157192) (lf 14027448463) (lf 9445818464107209818288)) (node (node (lf 6198790635083801870468) (lf 13087703092) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 1466419) (lf 121510330671253) (lf 3187075)) (node (node (lf 954862087250813074) (lf 138553901154406) (lf 954862087250813074) (lf 954862087250813074)) (lf 95509714816837451367415836) (lf 1135030266232520908) (lf 3408183)) (node (lf 15100813465) (lf 57729259987013) (lf 62129454243881) (lf 3228003))) (node (node (node (lf 1543577607) (lf 11274616860) (lf 1543577607) (lf 1543577607)) (lf 7315234853) (lf 62127843418129) (lf 137454121795762)) (node (node (lf 10035389090457605750792) (lf 14362894422) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 1387137825643986964) (lf 122609976533143) (lf 3178761)) (node (lf 14429642899) (lf 811075) (lf 14967070935) (lf 3547567)) (node (lf 10773132750418740527108) (lf 114912455614601) (lf 13429788193594314407980) (lf 3342703))) (node (node (node (lf 13745036271623) (lf 12080021539) (lf 13745036271623) (lf 13745036271623)) (lf 7449468943) (lf 123709085556881) (lf 1135045110511911098)) (node (node (lf 12013723795) (lf 123158724870216) (lf 12013723795) (lf 12013723795)) (lf 20804157462) (lf 16846151899) (lf 3162395)) (node (lf 720660063086346376) (lf 13490495621) (lf 1013431976714698912) (lf 3293515)) (node (lf 6912598055) (lf 1679437) (lf 62129856897071) (lf 3375485)))) (node (node (node (node (lf 1597573) (lf 109960827043856) (lf 1597573) (lf 1597573)) (lf 10920940892388331913224) (lf 6376005711) (lf 13577312605488510992464)) (node (node (lf 110511187370119) (lf 13087604776) (lf 110511187370119) (lf 110511187370119)) (lf 7583703057) (lf 14698569875) (lf 210014909087838)) (node (node (lf 46732801122309) (lf 16644751446) (lf 46732801122309) (lf 46732801122309)) (lf 4094124085) (lf 68725718556701) (lf 3260715)) (node (lf 10478164998020038606860) (lf 127008023060679) (lf 13208364209916567371814) (lf 3277149))) (node (node (node (lf 9463472261) (lf 109961363914776) (lf 9463472261) (lf 9463472261)) (lf 1417379) (lf 16040845519) (lf 1007699)) (node (node (lf 112161729937549) (lf 123157382692916) (lf 112161729937549) (lf 112161729937549)) (lf 483379) (lf 990909030104334484) (lf 3252619)) (node (node (lf 47830433718291) (lf 2031851) (lf 47830433718291) (lf 47830433718291)) (lf 138551150198956) (lf 6510338139) (lf 3522871)) (node (lf 303139) (lf 57729259986953) (lf 1621353597059530792) (lf 3408231))) (node (node (node (lf 4764917767) (lf 13422362652) (lf 4764917767) (lf 4764917767)) (lf 12685025453) (lf 62128917192721) (lf 2039992)) (node (node (lf 7674566190327676371080) (lf 15436636262) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 101716973740181) (lf 122060220711062) (lf 3178773)) (node (lf 13745439023113) (lf 1859779) (lf 53332690051153) (lf 3227975)) (node (lf 99517145063557) (lf 110514207752328) (lf 16175177933) (lf 3457393))) (node (node (node (lf 40134925950983) (lf 1597603) (lf 40134925950983) (lf 40134925950983)) (lf 16040468655) (lf 132505178546321) (lf 1711436586065559612)) (node (node (lf 7748434236364146507923) (lf 131954818023496) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 101716973658265) (lf 9224371956933029675162) (lf 3522845)) (node (lf 828750302635262088) (lf 14295801989) (lf 1153045214430625952) (lf 3178833)) (node (lf 127005338443943) (lf 5436448781) (lf 7449927727) (lf 3506557)))) (node (node (node (node (lf 1335443) (lf 126453501706256) (lf 1335443) (lf 1335443)) (lf 101716168335497) (lf 5302181903) (lf 141303419363565)) (node (node (lf 110510650499205) (lf 123156577386536) (lf 110510650499205) (lf 110510650499205)) (lf 132503030849681) (lf 1531274456545771588) (lf 210014909087838)) (node (node (lf 99516071190675) (lf 15772418144) (lf 99516071190675) (lf 99516071190675)) (lf 4094074925) (lf 139103322218715) (lf 3178801)) (node (lf 14966595727) (lf 118211393151111) (lf 127008828350631) (lf 3375457))) (node (node (node (lf 10000375941) (lf 126454038577176) (lf 10000375941) (lf 10000375941)) (lf 1532079) (lf 53331750412361) (lf 679987)) (node (node (lf 11745239183) (lf 131953475846196) (lf 11745239183) (lf 11745239183)) (lf 12550824083) (lf 52232641470487) (lf 3350935)) (node (node (lf 5838659603) (lf 138554572243056) (lf 5838659603) (lf 5838659603)) (lf 2621500) (lf 6376087639) (lf 3277117)) (node (lf 1351843) (lf 12101532530700077023300) (lf 1007723) (lf 3539303))) (node (node (node (lf 13355786375) (lf 15435874332) (lf 13355786375) (lf 13355786375)) (lf 11611185293) (lf 114912858284177) (lf 1024123)) (node (node (lf 1204243) (lf 16107044931) (lf 1204243) (lf 1204243)) (lf 103915996881045) (lf 8255152219) (lf 3211543)) (node (lf 153933305774088) (lf 46734143692805) (lf 193520556818512) (lf 3424585)) (node (lf 12148056197) (lf 1695949) (lf 132507057627309) (lf 3359091))) (node (node (node (lf 40133852209157) (lf 15033720928) (lf 40133852209157) (lf 40133852209157)) (lf 12819226767) (lf 8855446076609906966672) (lf 141304224768221)) (node (node (lf 29139004465171) (lf 123159530176596) (lf 29139004465171) (lf 29139004465171)) (lf 101716906541208) (lf 53332555816989) (lf 3326245)) (node (lf 12550627475) (lf 56630151028807) (lf 15906414757) (lf 3424597)) (node (lf 1035923583015338118) (lf 100344827939109294114897932) (lf 132507191861423) (lf 3408255))))) (node (node (node (node (node (lf 155653) (lf 83572547584016) (lf 155653) (lf 155653)) (lf 57727649128487) (lf 15906480325) (lf 1974385)) (node (node (lf 40134926082057) (lf 16107462768) (lf 40134926082057) (lf 40134926082057)) (lf 62125695688745) (lf 6107619411) (lf 139104127525053)) (node (node (lf 46731190542357) (lf 16644735060) (lf 46731190542357) (lf 46731190542357)) (lf 8254890043) (lf 68725987057749) (lf 3424553)) (node (lf 51129237069845) (lf 47834057990151) (lf 15839297700) (lf 3408215))) (node (node (node (lf 2483101701) (lf 10200776728) (lf 2483101701) (lf 2483101701)) (lf 792726454291169416) (lf 14027448519) (lf 1153054011731837136)) (node (node (lf 110511187435657) (lf 16644374568) (lf 110511187435657) (lf 110511187435657)) (lf 797232803100295312) (lf 1531274456545656852) (lf 141304157634800)) (node (node (lf 117110136316053) (lf 15772467302) (lf 117110136316053) (lf 117110136316053)) (lf 8389107741) (lf 139103053717709) (lf 3506485)) (node (lf 999903581619536014) (lf 8486466157489704943750) (lf 130857387475110) (lf 3514795))) (node (node (node (lf 13221798021) (lf 138548666662936) (lf 13221798021) (lf 13221798021)) (lf 3288703013) (lf 62127843418185) (lf 1859795)) (node (node (lf 927837190414786694) (lf 14227767363) (lf 927837190414786694) (lf 927837190414786694)) (lf 33538661720085) (lf 1540282755446259734) (lf 3514795)) (node (lf 10268893319) (lf 565315) (lf 123710025162959) (lf 3473729)) (node (lf 29140078370853) (lf 12101532530700077006856) (lf 1941613) (lf 3211631))) (node (node (node (lf 13356032135) (lf 16912449564) (lf 13356032135) (lf 13356032135)) (lf 7449485359) (lf 132505178579145) (lf 16980599003)) (node (node (lf 10403094675) (lf 16913031292) (lf 10403094675) (lf 10403094675)) (lf 846777897163456660) (lf 16846135515) (lf 3473689)) (node (lf 101715631349909) (lf 112713432342661) (lf 141302345474257) (lf 3195211)) (node (lf 2751782919) (lf 1794255) (lf 1957999) (lf 3449251)))) (node (node (node (node (lf 1106053) (lf 98965710602256) (lf 1106053) (lf 1106053)) (lf 10920940892388331929636) (lf 15906480269) (lf 62129856716849)) (node (node (lf 92918464454791) (lf 16912769148) (lf 92918464454791) (lf 92918464454791)) (lf 3288670225) (lf 14295916691) (lf 1139548160517701820)) (node (node (lf 29139004465157) (lf 14362173526) (lf 29139004465157) (lf 29139004465157)) (lf 12550824091) (lf 68725987057693) (lf 3162411)) (node (lf 51131384569869) (lf 118211393167559) (lf 56631493189671) (lf 3539287))) (node (node (node (lf 4630683653) (lf 98966247473176) (lf 4630683653) (lf 4630683653)) (lf 385069) (lf 14966972615) (lf 1153054011731607728)) (node (node (lf 7379454317793297612932) (lf 109963242962996) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 434227) (lf 120960574963908) (lf 3195139)) (node (node (lf 954862087250813060) (lf 16107044971) (lf 954862087250813060) (lf 954862087250813060)) (lf 139100906021045) (lf 1135030266232471756) (lf 3424567)) (node (lf 15100813457) (lf 40136939708425) (lf 57731273269289) (lf 3309923))) (node (node (node (lf 2617319431) (lf 12080021532) (lf 2617319431) (lf 2617319431)) (lf 7315365933) (lf 62128917192777) (lf 2097401)) (node (node (lf 10035389090457605734408) (lf 15033172035) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 11363464594523139899412) (lf 122060220809414) (lf 3457297)) (node (lf 14429642887) (lf 1614019) (lf 14967038159) (lf 3178821)) (node (lf 99517413531813) (lf 114362699792580) (lf 13429734148749316948012) (lf 3375473))) (node (node (node (lf 22541129293831) (lf 12080930868) (lf 22541129293831) (lf 22541129293831)) (lf 11142328842871013425166) (lf 132505178579089) (lf 2072701)) (node (node (lf 14161207443) (lf 126457259802696) (lf 14161207443) (lf 14161207443)) (lf 170427658059798) (lf 14967070875) (lf 3244315)) (node (lf 828750302635278484) (lf 14295867589) (lf 1153045214564941984) (lf 3342667)) (node (lf 6912532487) (lf 5436448837) (lf 7584211023) (lf 3391869)))) (node (node (node (node (lf 1204359) (lf 116557896908816) (lf 1204359) (lf 1204359)) (lf 101716168335525) (lf 7449747535) (lf 13577312605488510992432)) (node (node (lf 110512261111943) (lf 109962437656616) (lf 110512261111943) (lf 110512261111943)) (lf 91882494582086001678942224) (lf 8043744303020015894674) (lf 25636585582)) (node (node (lf 83417800140907063963435012) (lf 138552827412566) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 4094124061) (lf 68725718491165) (lf 3309867)) (node (lf 10805797015) (lf 118210990497927) (lf 13208337187768711561254) (lf 3211615))) (node (node (node (lf 10000343173) (lf 116558433779736) (lf 10000343173) (lf 10000343173)) (lf 1532077) (lf 16040714383) (lf 1007667)) (node (node (lf 112161729912964) (lf 126455917625396) (lf 112161729912964) (lf 112161729912964)) (lf 417811) (lf 120960574849172) (lf 3260675)) (node (node (lf 1677910023) (lf 16912449643) (lf 1677910023) (lf 1677910023)) (lf 12819316910) (lf 53332690001999) (lf 3359035)) (node (lf 319523) (lf 57729796874309) (lf 893035) (lf 3424615))) (node (node (node (lf 4765048839) (lf 14227767324) (lf 4765048839) (lf 4765048839)) (lf 11879686285) (lf 101553901283135817486237712) (lf 17181909176)) (node (node (lf 7674638247921714299016) (lf 876611) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 103915996995749) (lf 999917328870719638) (lf 3277077)) (node (lf 153933305790484) (lf 1613893) (lf 1585320401457348688) (lf 3342663)) (node (lf 12148088997) (lf 114362699792520) (lf 16175177901) (lf 3482023))) (node (node (node (lf 13745036271621) (lf 13423108168) (lf 13745036271621) (lf 13745036271621)) (lf 12819226791) (lf 132506252353681) (lf 14020088513050138345532)) (node (node (lf 1220629) (lf 16644636744) (lf 1220629) (lf 1220629)) (lf 136901614280873) (lf 1810525) (lf 3178789)) (node (lf 1269787) (lf 7822338331541218279556) (lf 1859683) (lf 3211601)) (node (lf 127004935774343) (lf 6241755205) (lf 110620845065368920025317422) (lf 3539325)))) (node (node (node (node (lf 1597587) (lf 15771762704) (lf 1597587) (lf 1597587)) (lf 97318121808009) (lf 7449862223) (lf 141303419363537)) (node (node (lf 92919001325701) (lf 126455112319016) (lf 92919001325701) (lf 92919001325701)) (lf 97318390276241) (lf 12544200348022960848916) (lf 141304224751857)) (node (node (lf 117108257235091) (lf 131956428636256) (lf 117108257235091) (lf 117108257235091)) (lf 4094074909) (lf 139103053766869) (lf 3375413)) (node (lf 855771900466610318) (lf 127007486173319) (lf 131407143297191) (lf 3408225))) (node (node (node (lf 11074117765) (lf 10201423896) (lf 11074117765) (lf 11074117765)) (lf 1925295) (lf 62127843434569) (lf 1666398938913718322)) (node (node (lf 13892722831) (lf 16644472884) (lf 13892722831) (lf 13892722831)) (lf 837768498751226002) (lf 52232641372183) (lf 3416479)) (node (node (lf 5838659591) (lf 16913465468) (lf 5838659591) (lf 5838659591)) (lf 21475328048) (lf 6376054863) (lf 3350935)) (node (lf 1368227) (lf 12101424440460528091144) (lf 1941739) (lf 3211625))) (node (node (node (lf 11208351879) (lf 876572) (lf 11208351879) (lf 11208351879)) (lf 15906218149) (lf 132506252353743) (lf 8389615707)) (node (node (lf 1543675923) (lf 16107724912) (lf 1543675923) (lf 1543675923)) (lf 846777897163571364) (lf 6376087635) (lf 3277079)) (node (lf 101715094462613) (lf 11953832472922519257092) (lf 193520556802128) (lf 3457353)) (node (lf 6641602578041397330052) (lf 1679555) (lf 16980484301) (lf 3391859))) (node (node (node (lf 40134925950981) (lf 15436374118) (lf 40134925950981) (lf 40134925950981)) (lf 16040583343) (lf 1728595) (lf 139105067049149)) (node (node (lf 46731190509587) (lf 126458065109076) (lf 46731190509587) (lf 46731190509587)) (lf 136351858458792) (lf 68725718605909) (lf 3211559)) (node (lf 14698111123) (lf 56630687899719) (lf 15839543492) (lf 3473749)) (node (lf 1384489) (lf 14027432133) (lf 131407143362735) (lf 3441023))))) (node (node (node (node (node (lf 155655) (lf 9663905808) (lf 155655) (lf 155655)) (lf 26940786647049) (lf 13758931085) (lf 62129856946257)) (node (node (lf 79790579942186610048679940) (lf 2031651) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 7583703087) (lf 5839151123) (lf 1153060609606910172)) (node (node (lf 29138736029701) (lf 138552693194836) (lf 29138736029701) (lf 29138736029701)) (lf 11585104750433446281242) (lf 53332555767837) (lf 3457321)) (node (lf 33537050976269) (lf 56630687883271) (lf 1892455) (lf 3424599))) (node (node (node (lf 4630585349) (lf 10200834072) (lf 4630585349) (lf 4630585349)) (lf 828755251310133384) (lf 14966989007) (lf 1153054011731837104)) (node (node (lf 110512261177481) (lf 138549740404776) (lf 110512261177481) (lf 110512261177481)) (lf 1080961229026328744) (lf 121510330785989) (lf 141304157569248)) (node (node (lf 117110136283269) (lf 131956831289446) (lf 117110136283269) (lf 117110136283269)) (lf 33538661785629) (lf 1008927827197329612) (lf 3522869)) (node (lf 999903581216882830) (lf 1646665) (lf 1071983720075411622) (lf 3539297))) (node (node (node (lf 7231862348606289805445) (lf 286748) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 4094042157) (lf 62128917192781) (lf 1859763)) (node (node (lf 1187857) (lf 14228676692) (lf 1187857) (lf 1187857)) (lf 1387141674136125476) (lf 12617996332616565440534) (lf 3547567)) (node (lf 14429659287) (lf 581699) (lf 15101321431) (lf 3506497)) (node (lf 29139809902597) (lf 114912455614661) (lf 68727060930637) (lf 3285391))) (node (node (node (lf 7305658333200028598407) (lf 11274616867) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 3154436111) (lf 114912724066449) (lf 16980598971)) (node (node (lf 12013707411) (lf 116561655005256) (lf 12013707411) (lf 12013707411)) (lf 3422871575) (lf 14832853147) (lf 3490073)) (node (lf 101715094446217) (lf 14295834821) (lf 141302345474209) (lf 3244363)) (node (lf 6912548903) (lf 1794243) (lf 7584211047) (lf 3187075)))) (node (node (node (node (lf 1204357) (lf 9664225296) (lf 1204357) (lf 1204357)) (lf 10920940888539839889416) (lf 1695823) (lf 62129722695761)) (node (node (lf 110510650499207) (lf 98967321215016) (lf 110510650499207) (lf 110510650499207)) (lf 7583703081) (lf 14698602707) (lf 1153060608667254972)) (node (node (lf 46731190509573) (lf 15772336214) (lf 46731190509573) (lf 46731190509573)) (lf 16845856923) (lf 68725718556749) (lf 3195179)) (node (lf 10478164980977407000588) (lf 127007486189767) (lf 61029808136231) (lf 3490139))) (node (node (node (lf 4630814725) (lf 10201096216) (lf 4630814725) (lf 4630814725)) (lf 10994736881380318609442) (lf 16040714439) (lf 1153054011597390000)) (node (node (lf 1155085) (lf 116560312827956) (lf 1155085) (lf 1155085)) (lf 3959857203) (lf 120960574963860) (lf 3219847)) (node (node (lf 1237015) (lf 16108052592) (lf 1237015) (lf 1237015)) (lf 139100905971885) (lf 1826911) (lf 3473719)) (node (lf 123705863905425) (lf 57729796874311) (lf 62129453998121) (lf 3342691))) (node (node (node (lf 4764803079) (lf 548892) (lf 4764803079) (lf 4764803079)) (lf 7315234829) (lf 53331750363153) (lf 17181909176)) (node (node (lf 114910844690577) (lf 15033983072) (lf 114910844690577) (lf 114910844690577)) (lf 1387141674136010772) (lf 122060220809366) (lf 3522833)) (node (lf 963853893275631750) (lf 1630403) (lf 1008928926708973774) (lf 3260741)) (node (lf 95119098552453) (lf 936859236700815496) (lf 13429788191944845393964) (lf 3408241))) (node (node (node (lf 22541666164743) (lf 548899) (lf 22541666164743) (lf 22541666164743)) (lf 11879702695) (lf 132506252353737) (lf 1711436586065690716)) (node (node (lf 12013756563) (lf 13422649416) (lf 12013756563) (lf 12013756563)) (lf 20804059158) (lf 14698569883) (lf 3391773)) (node (lf 828746454143238280) (lf 117111747289221) (lf 9445746397716005126304) (lf 3391821)) (node (lf 88859811084653856798556166) (lf 6241787981) (lf 7584210991) (lf 3416479)))) (node (node (node (node (lf 1335431) (lf 117657408552976) (lf 1335431) (lf 1335431)) (lf 92919941079177) (lf 6375989319) (lf 13577312605488242360368)) (node (node (lf 84122371432581) (lf 116559507521576) (lf 84122371432581) (lf 84122371432581)) (lf 97318524493969) (lf 1744981) (lf 25636585566)) (node (node (lf 83418980732527781374738436) (lf 126458870415456) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 8389107771) (lf 105181121531399715726917660) (lf 3326251)) (node (lf 14966595739) (lf 127007083520135) (lf 13208364209916567142438) (lf 3277151))) (node (node (node (lf 11074084997) (lf 117657945423896) (lf 11074084997) (lf 11074084997)) (lf 1925293) (lf 8781650092566125265038) (lf 811091)) (node (node (lf 9731956871) (lf 12080472116) (lf 9731956871) (lf 9731956871)) (lf 12550840499) (lf 1761367) (lf 3293443)) (node (node (lf 47830433718279) (lf 16913358972) (lf 47830433718279) (lf 47830433718279)) (lf 21475328048) (lf 6510338135) (lf 3440955)) (node (lf 417827) (lf 44535120437257) (lf 909419) (lf 3457383))) (node (node (node (lf 10134560903) (lf 14362001436) (lf 10134560903) (lf 10134560903)) (lf 15906250925) (lf 123709085573321) (lf 17181909176)) (node (node (lf 7674638256168252850312) (lf 1925187) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 103916265447589) (lf 1794139) (lf 3293461)) (node (lf 1261021641035644936) (lf 46734412161093) (lf 1585320401457348688) (lf 3375433)) (node (lf 11342749829) (lf 114362699776136) (lf 139104396091597) (lf 3506545))) (node (node (node (lf 22541129293829) (lf 14228414548) (lf 22541129293829) (lf 22541129293829)) (lf 11745419407) (lf 8855446076609906966728) (lf 1711436585126035516)) (node (node (lf 15944596496403) (lf 138551887888456) (lf 15944596496403) (lf 15944596496403)) (lf 136901614280857) (lf 53332555817045) (lf 3227941)) (node (lf 1270064576834273307) (lf 1630279) (lf 13060772241828601151522) (lf 3375445)) (node (lf 127005338427527) (lf 7315497029) (lf 132507192058063) (lf 3359103)))) (node (node (node (node (lf 873787397950718084) (lf 131951059927056) (lf 873787397950718084) (lf 873787397950718084)) (lf 101716168319113) (lf 6375989263) (lf 141303419363505)) (node (node (lf 110511187370117) (lf 11275165736) (lf 110511187370117) (lf 110511187370117)) (lf 132503030833321) (lf 1531274456545771540) (lf 141304224751841)) (node (node (lf 117110136283283) (lf 16644833376) (lf 117110136283283) (lf 117110136283283)) (lf 8389107765) (lf 123709890928845) (lf 3391797)) (node (lf 999887088542466190) (lf 127008023044231) (lf 130857387704518) (lf 3440993))) (node (node (node (lf 13221601413) (lf 15771828248) (lf 13221601413) (lf 13221601413)) (lf 1532067) (lf 62128917192783) (lf 2056419)) (node (node (lf 11745222791) (lf 138550545711156) (lf 11745222791) (lf 11745222791)) (lf 1482805) (lf 1540282755446358086) (lf 3449251)) (node (lf 10256777027746147745798) (lf 2621488) (lf 12913153249393756520526) (lf 3375425)) (node (lf 1466531) (lf 99135754491495030974873608) (lf 1958123) (lf 3342697))) (node (node (node (lf 13355835527) (lf 1925148) (lf 13355835527) (lf 13355835527)) (lf 15906349229) (lf 123709085573265) (lf 8389615675)) (node (node (lf 1812127763) (lf 2031683) (lf 1812127763) (lf 1812127763)) (lf 846777897163571348) (lf 104576584825608357357961242) (lf 3375385)) (node (lf 88520954929289) (lf 11953868503918561476612) (lf 141302345490653) (lf 3490121)) (node (lf 1368103) (lf 1794253) (lf 16980484269) (lf 3506547))) (node (node (node (lf 22541666230281) (lf 1335403) (lf 22541666230281) (lf 22541666230281)) (lf 16040452239) (lf 5839167571) (lf 141304224653533)) (node (node (lf 46732801122323) (lf 14227955796) (lf 46732801122323) (lf 46732801122323)) (lf 136351858360472) (lf 51133398294557) (lf 3227943)) (node (lf 14698373275) (lf 47833655336967) (lf 15839543460) (lf 3490133)) (node (lf 26940786663461) (lf 14832771277) (lf 1080995317913796814) (lf 3473791))))) (node (node (node (node (node (lf 548871) (lf 10939924496) (lf 548871) (lf 548871)) (lf 57727649128485) (lf 15906611405) (lf 62129856946225)) (node (node (lf 79791760605864921497911300) (lf 2031779) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 3288703017) (lf 14430150867) (lf 1153060609606910140)) (node (node (lf 46730922074117) (lf 123159664394326) (lf 46730922074117) (lf 46730922074117)) (lf 12685107355) (lf 68725987057741) (lf 3506473)) (node (lf 51129237020685) (lf 98530627489893313900199942) (lf 61029942616135) (lf 3473751))) (node (node (node (lf 4630618117) (lf 10939990040) (lf 4630618117) (lf 4630618117)) (lf 828759099802173576) (lf 16040730831) (lf 1085498367919390896)) (node (node (lf 110512261243017) (lf 12080144436) (lf 110512261243017) (lf 110512261243017)) (lf 1080961229026328720) (lf 117112149942421) (lf 3162371)) (node (node (lf 810731505810817156) (lf 16644882534) (lf 810731505810817156) (lf 810731505810817156)) (lf 68723570810909) (lf 1135030266232520916) (lf 3359031)) (node (lf 10805780625) (lf 44535120453701) (lf 62129454243913) (lf 3195235))) (node (node (node (lf 1105927) (lf 1335324) (lf 1105927) (lf 1105927)) (lf 7315267629) (lf 53331750395921) (lf 1728691)) (node (node (lf 10035389090457605750796) (lf 14362001475) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 1387141674136125460) (lf 118211661586583) (lf 3383707)) (node (lf 118207768879239) (lf 680003) (lf 15101321423) (lf 3522881)) (node (lf 10773096719422698307588) (lf 110514274869385) (lf 68727060930605) (lf 3309935))) (node (node (node (lf 1122313) (lf 11275624488) (lf 1122313) (lf 1122313)) (lf 7449468967) (lf 132506252353741) (lf 16846119099)) (node (node (lf 10403111059) (lf 117661166649416) (lf 10403111059) (lf 10403111059)) (lf 20804157478) (lf 14967070931) (lf 3522841)) (node (lf 6789122479188201341064) (lf 117111478853765) (lf 1153045214564942032) (lf 3260747)) (node (lf 56627600613383) (lf 1053962173398220994) (lf 62129856897103) (lf 3219847)))) (node (node (node (node (lf 1335429) (lf 13087408144) (lf 1335429) (lf 1335429)) (lf 10920940892388331929608) (lf 5436465223) (lf 62129454063665)) (node (node (lf 92919001325703) (lf 11274838056) (lf 92919001325703) (lf 92919001325703)) (lf 62125695639569) (lf 14430134419) (lf 8255299679)) (node (node (lf 46732801187861) (lf 131955757547606) (lf 46732801187861) (lf 46732801187861)) (lf 1548349) (lf 51132995575837) (lf 3244331)) (node (lf 10478164998020038606868) (lf 113812943986823) (lf 13208364209916567371846) (lf 3178845))) (node (node (node (lf 78582687194285503361908741) (lf 13087473688) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 1433773) (lf 13893165199) (lf 1007715)) (node (node (lf 42333143965709) (lf 117659824472116) (lf 42333143965709) (lf 42333143965709)) (lf 3557187603) (lf 117112082825364) (lf 3227907)) (node (node (lf 1677910035) (lf 2031723) (lf 1677910035) (lf 1677910035)) (lf 103916332548268) (lf 53332690034775) (lf 3506487)) (node (lf 123156108083344) (lf 44535120453641) (lf 1621357445551800392) (lf 3359079))) (node (node (node (lf 2617434119) (lf 1597468) (lf 2617434119) (lf 2617434119)) (lf 11879686309) (lf 62127843385361) (lf 17181909176)) (node (node (lf 6493974569610265067656) (lf 15435874371) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 101716973740197) (lf 118211594469526) (lf 3391763)) (node (lf 1253401) (lf 1728707) (lf 1843297) (lf 3342661)) (node (lf 11611218085) (lf 936859236700815496) (lf 16980517101) (lf 3441009))) (node (node (node (lf 40133852209159) (lf 1335363) (lf 40133852209159) (lf 40133852209159)) (lf 12819243183) (lf 123709085524113) (lf 1711436586065690684)) (node (node (lf 14161240211) (lf 15772221512) (lf 14161240211) (lf 14161240211)) (lf 170427658059798) (lf 16846119067) (lf 3440925)) (node (lf 828750302635278472) (lf 13758931077) (lf 1153045214564843680) (lf 3359055)) (node (lf 96218610196615) (lf 7315529805) (lf 7449927759) (lf 3441021)))) (node (node (node (node (lf 1597575) (lf 123154966773776) (lf 1597575) (lf 1597575)) (lf 101716705222823) (lf 7449731143) (lf 13577312604388730732592)) (node (node (lf 92918464454789) (lf 117659019165736) (lf 92918464454789) (lf 92918464454789)) (lf 132503030849705) (lf 51132995510293) (lf 25636487262)) (node (node (lf 83418980840616371454885892) (lf 15033262176) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 68723570860061) (lf 123709890978005) (lf 3457327)) (node (lf 10805764239) (lf 127008023109831) (lf 13208364209366475784230) (lf 3318163))) (node (node (node (lf 13221568645) (lf 123155503644696) (lf 13221568645) (lf 13221568645)) (lf 1433763) (lf 1712209) (lf 811059)) (node (node (lf 113809185431687) (lf 15772057652) (lf 113809185431687) (lf 113809185431687)) (lf 12148170899) (lf 52232641470535) (lf 3326211)) (node (node (lf 5838675991) (lf 16644964464) (lf 5838675991) (lf 5838675991)) (lf 21475328048) (lf 6510338127) (lf 3178813)) (node (lf 811043) (lf 57729259970569) (lf 876643) (lf 3506535))) (node (node (node (lf 11208302727) (lf 15033171996) (lf 11208302727) (lf 11208302727)) (lf 12684992677) (lf 132505178595529) (lf 2056315)) (node (node (lf 7674638256168252833928) (lf 1597547) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 101716973625493) (lf 6376104027) (lf 3326229)) (node (lf 153933305790472) (lf 42336097181701) (lf 193520556818524) (lf 3408201)) (node (lf 12148121765) (lf 12175328519692063703106) (lf 139104396091565) (lf 3539313))) (node (node (node (lf 22541666164741) (lf 14362632278) (lf 22541666164741) (lf 22541666164741)) (lf 16040452263) (lf 8855378520966094717072) (lf 141304224768237)) (node (node (lf 46730922074131) (lf 117661971955796) (lf 46730922074131) (lf 46730922074131)) (lf 136901614182553) (lf 68725987057755) (lf 3309861)) (node (lf 1270064576834265106) (lf 47834058006599) (lf 1892579) (lf 3391829)) (node (lf 783718705347707014) (lf 7315628109) (lf 132507192058031) (lf 3383707)))) (node (node (node (node (lf 1089541) (lf 16644177936) (lf 1089541) (lf 1089541)) (lf 6789194545579406164104) (lf 7449731087) (lf 141303419347153)) (node (node (lf 110512261111941) (lf 15771959336) (lf 110512261111941) (lf 110512261111941)) (lf 132503030833297) (lf 1531270608053633044) (lf 141304224686305)) (node (node (lf 99516071190661) (lf 138553498501216) (lf 99516071190661) (lf 99516071190661)) (lf 4094009373) (lf 139103322218709) (lf 3424565)) (node (lf 999903581619568790) (lf 7896134315035445444742) (lf 130857387704486) (lf 3473761))) (node (node (node (lf 11074183301) (lf 131951596797976) (lf 11074183301) (lf 11074183301)) (lf 1925307) (lf 62127843434513) (lf 2056403)) (node (node (lf 13892706439) (lf 13422362691) (lf 13892706439) (lf 13892706439)) (lf 33538661834773) (lf 1540282755446358038) (lf 3457285)) (node (lf 10268893331) (lf 21475328048) (lf 123710025195735) (lf 3408193)) (node (lf 1859747) (lf 12101532526851584983048) (lf 1925347) (lf 3178861))) (node (node (node (lf 11208417415) (lf 16107044892) (lf 11208417415) (lf 11208417415)) (lf 1433647) (lf 132505178595473) (lf 1007707)) (node (node (lf 82814444134824463330082835) (lf 2031811) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 828761849185206420) (lf 14967087323) (lf 3408153)) (node (lf 101715631349911) (lf 117111747322053) (lf 141302345490641) (lf 3539273)) (node (lf 3154452519) (lf 1925325) (lf 15906480301) (lf 3539315))) (node (node (node (lf 40133852274697) (lf 1925283) (lf 40133852274697) (lf 40133852274697)) (lf 1450033) (lf 6107603027) (lf 141304224653501)) (node (node (lf 15944596496389) (lf 15772319828) (lf 15944596496389) (lf 15944596496389)) (lf 4094124083) (lf 68725718605853) (lf 3309863)) (node (lf 119859250946194) (lf 56629748359175) (lf 15168209060) (lf 3539285)) (node (lf 22542605918217) (lf 15906513101) (lf 1080995317913600174) (lf 3506559))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x12f249ec37b0979 0x218249fc3810a66 0x1f8c3ce49418636 0x1a524a2c6e11287) (w 0x11f425f49478cb2 0x19b431884989293 0x253631886949297 0x253e048809d0039)) (q (w 0x1b7436387810985 0x424163495182ae 0x1fdc3c049538556 0x1c9a4abc75512ab) (w 0x256e36e89598fee 0x2576155815305d2 0x1fb43f5495f8212 0xb9a4b1c79b12c3))) (q (q (w 0x1c3c0e3822d03be 0x1abc35486b10de6 0x30a4b2c0090d4e 0x19142cf496784fa) (w 0x25ae09b815292d3 0x34a4b6c5e50d25 0x2de1f380b3016e 0x198c4b7c5cf0d09)) (q (w 0x25ce4aa86dc92e3 0x18cc1744975897e 0x1fec39789778d2a 0x1e143c486bd0d86) (w 0x25ee31c84be92f3 0x1fd24bec47d0939 0x26063f4897f8fee 0x260e2a1838b09a1)))) (q (q (q (w 0x26160928367095d 0x184433689610f99 0x262608082c6930f 0x22f24c5c6390636) (w 0x24124c6c8b90b9e 0x19424c7c9010b9e 0x6a40b7499185e6 0x1e6c3f686ec9327)) (q (w 0x265609184ac8ddb 0x1e044cbc7f70ee9 0x11f425e849b1333 0x1c7c3f186ee8937) (w 0x26763f6873e9337 0x1e624cfc7e70ec5 0x268e3fa89a18fee 0x1f6431d49a58ab2))) (q (q (w 0xbd445147d98d8e 0x1f8c38f49a785e2 0x1ed43e987869353 0x26b64ac871a9357) (w 0x1e6c4d7c7ed0eed 0x26ce2e7857a9363 0x15544d0c9a10f01 0x26de1c885a0936b)) (q (w 0x1d143d0c7a30f41 0x1c724ddc5591373 0xcd619a89bd933a 0x1de24dfc391099d) (w 0x151426649c18fc6 0x271631886909387 0x74c2bf49c7897a 0x272e1af84aa9393))))) (q (q (q (q (w 0x269c44682f71175 0x273e1c984d0939b 0x1cf232ac2f30ca9 0x256439e49d18fee) (w 0xcf44eac2e713a7 0x218417b884893af 0x212c091885293b3 0x277636c813c93b7)) (q (w 0xb22132c26505cd 0x1bb42ad49df8556 0x48c44646ed831a 0x1fdc3e549e1912a) (w 0x1a324f2c7af13c7 0x1e642ac49e78b9e 0x1c4c3cb876893d3 0xb724f5c22d07ae))) (q (q (w 0x724f6c11d056e 0x107c4e349ef823a 0xe4c00e44198832 0x1af43bc84a2883f) (w 0x636282818d0dde 0x1bbe11686b90e29 0x12f238ac4870959 0x26e419e49c7929a)) (q (w 0xf4a4f9c55913e3 0x1c724fac3d107f6 0x237c00e49f78fda 0x175434648df910e) (w 0x1df43d1872293f3 0x27f624f82c913f7 0x1f4c3bd49ff8556 0x280e4d8855a9403)))) (q (q (q (w 0x1fd2502c393099d 0x280c25149d193a2 0x281e3d1877c9407 0x89220fc34d083d) (w 0x1342504c1b90376 0x1fdc3d74a0b8a8a 0x283e32f8694941b 0x13c2508c5cf0c45)) (q (w 0x173c3124a138cc6 0x285e31c849e942b 0x1fd2389c7130459 0x10041f349e393c6) (w 0x253425f4a1989be 0x28764e983389437 0x1fba50fc3710039 0x288e3388a219352))) (q (q (w 0x19c24f7c12513dd 0xd41704a258a16 0x148c1fe833107aa 0xf9c00e835f0966) (w 0x289e32384890916 0xf9c15b84e30c91 0x12b41b3835f003a 0x8e44f78a27095e)) (q (w 0x289e17981f7045e 0xd7c1ea83fd0965 0x122424583e7129e 0x28a61b284ae929f) (w 0x724a7c34d129e 0x253c515c1210236 0x28c0b4494f869a 0x243c14689d6945b)))))) (q (q (q (q (q (w 0x170c2be4a2f8d36 0x19d4519c1c11463 0x1aec38e87eb058a 0x140c18e83390e7e) (w 0x28d61558a2f1226 0x5ba51bc27f067d 0xdc42574a398146 0x12bc50c84ac9477)) (q (w 0x19a2515ca2b1433 0x28f611d823909d2 0x52400e81251475 0x2906243834d147f) (w 0x28f450c82d10c91 0x25643f44a438476 0x290c51f84cc948b 0x28fe17c8833090e))) (q (q (w 0x28ae2438a2b0999 0x19c4521ca4505cd 0xffc2bd4a458cb2 0x292623a83fb148f) (w 0x292e41982f51159 0x12b415d86790c91 0x121c515815b0282 0x82c5198616949b)) (q (w 0x133429686949467 0xbb4173812d0c66 0x1cf436387270fea 0x1cf419c4a4f867a) (w 0x294e50e82e694a3 0x20ac52ac31b0556 0x77441482f31046 0x26743f54a578ca2)))) (q (q (q (w 0x291252dc33914b3 0x1f8c3a04a5d863a 0x1cfc19f4a5f8e06 0x298e20185e094c3) (w 0x66c21584eb0a99 0x19e42564a658346 0xe344a74a678c92 0x15fa4a7c0630376)) (q (w 0xc6c4114a6986ca 0x29b6333864894d7 0x294a537c1fb05f1 0x77452a4a718636) (w 0xd45344a739056 0x19440dd8a2694eb 0x29de31c82c6944f 0xe344118a2714e5))) (q (q (w 0x20f42cc8063069a 0x29e615582c694e7 0x29ee3f786bd0e3e 0x133402080e10039) (w 0x138c27484ab095a 0x29bc52b4a7d890e 0x16b45194a578ca2 0x1f0a519c44b051a)) (q (w 0x29be2f983d7133e 0x271a53fc1c10415 0x1af436187fb0f12 0x14d4173872b0e5e) (w 0x1c0c3e88a32938f 0x15f2519c6bd0d82 0xc8c19f4a818382 0xe7c2438a4e9507))))) (q (q (q (q (w 0x2a1603181dd069a 0x1fec3c2c7e30f09 0x1a54544c4bd150f 0x271c31986391517) (w 0x1a6c51f49c78a6a 0xe5c542828d107e 0x20a40fb89c7106a 0x19443258a5705e6)) (q (w 0x7740dd8375069a 0x29cc24a859900c6 0x295e3f18758947f 0x29ce2ac83c10f3a) (w 0x1fec542c7e30e55 0x1a54547c2e7151b 0x2a4e04088029523 0x1c3c54ac7e10d5d))) (q (q (w 0xd4c2bd4a978012 0x15fc12d85e09533 0x96c1144a9b8af6 0x208a54ec5e104aa) (w 0xcb41204a9f8a16 0x2a8e3f187029543 0x1d92550c32b1541 0x2a561eb8009152a)) (q (w 0x19a2552c0b301a5 0xadc32480f1061a 0x1aec3f58670954f 0x2aae4b186709553) (w 0x5fc0d24aad8ab6 0x1b1c39382ea955f 0x2ace1b88a9a9563 0x19ba55ac2ab0589)))) (q (q (q (w 0x14d425e4ab78fd6 0x2aee3cd855a9573 0x2af63bb87ed0ead 0x2afe0ee8375138d) (w 0xb9a560c5051045 0x1b1c39382a903ba 0x176c2bd4ac38f32 0x15f2563c353158b)) (q (w 0x19943244ac98bb6 0x73c00e82410572 0x176c2bd857d06de 0x2b3615582e69597) (w 0x12343318ac30c91 0x2b1c24c4ac38b32 0x1aec3bb8ac307ce 0xd34282855b0f36))) (q (q (w 0x112c1cb883d0b32 0x28fc4198823107e 0x2b0e34d8abf106a 0xcca563c9a30d29) (w 0xcce0d1819d0612 0x3c235bc6b90d6d 0xd4c4e446b9856e 0x1b1c39382e69393)) (q (w 0x14142ad8acf8f32 0x112c56186391046 0x20cc0ee869b107e 0x18845314ac3947e) (w 0x15f4114857f04aa 0x2972531c2f303a6 0x84c3284a5d8556 0x29744154ad18afe))))))) (q (q (q (q (q (q (w 0x140c41e81dd14c6 0x19b2569c8331086 0x1fac24c86311462 0xeec3ab86bb0eee) (w 0xdd45698067042a 0x85641988430a06 0x85610a835315a1 0x41318a830225)) (q (w 0x1b643e1813d0be6 0x1d8c35486ad0da2 0x12041eb82ef0ec2 0x126425185310c72) (w 0x1cfc3bc89470d26 0x1aec35e87270fea 0x1fa43f587ef0d8e 0x19644e485c30cda))) (q (q (w 0x2974150882b0c4e 0x112c226883f1006 0x85421b84410872 0x16642cd81dd0b0a) (w 0x210c281882d1076 0x208a10aca3f1066 0x6ec0fb42ef8646 0x8544e4c0630db3)) (q (w 0x1a4a518cac3157e 0x1cac35e87fb0be6 0x1cae54882e70a6e 0x126424e83590225) (w 0x1f0c39586390566 0x1c3435486ad0da2 0xc54191822d0e16 0x1fac33686710496)))) (q (q (q (w 0x1ab632c85030eee 0x110421c853114dd 0x1fe455d89470d26 0x97c52e86ad0d76) (w 0x161430186591462 0x20b441d882503ba 0x28fc41988430a06 0xbbc19b472b9586)) (q (w 0x1e74519879e904b 0x77441f844b0ab6 0x20cc42185030b32 0x854414872b147e) (w 0x126210acabf1586 0x1e8c3c4472b9532 0xd6a519c72f1463 0x1d843a5c6a90e96))) (q (q (w 0xb3c17c4a5d87ae 0x20d429a85569533 0x2b0e27686489577 0x1b1c3cc8ac11575) (w 0x11f429a84bd0f02 0x8544188391106a 0x8561ba8a3f1066 0x1e0436387990aad)) (q (w 0x140c2ab4a3f897a 0x2b4633186489577 0x2b4e282810f0939 0x126456ac3530afd) (w 0x2b662ed83e695af 0x19c210ac2150c95 0x112c2ac4adb8cb2 0x258e4b1855a95bb))))) (q (q (q (q (w 0xce256fc7e90ce1 0x1262570c5571372 0xc744a94ae38c72 0x2b9e23e84bc95cb) (w 0xce252dca5b0ce1 0x2ba616389bd937a 0x155a575c44b0ab5 0xc8c4254aab9556)) (q (w 0x2bbe285885295db 0x7da578c28d0679 0x19ba579c26d042e 0xc7419f8af594b2) (w 0xaac18e8a5295ef 0x28ce51982ea95f3 0x2ada57dc5c70cdd 0x1e8c3ae4ab78d76))) (q (q (w 0xf0457ec7070ebb 0xa342d6844b041e 0x2c06303866e95ff 0x564373c6c50dcd) (w 0x2c16081884a9607 0x1fba583c4370ab5 0x19b42518b099382 0x15f42bf85c306a6)) (q (w 0x19c4318849c9617 0x1b0c3f7877d161b 0x1c7e38f87230d7a 0x1abe35886af0011) (w 0xb3431981c11615 0x140c18e871f058e 0x1af43bc849c8d63 0x19c416387ef0c72)))) (q (q (q (w 0x2af41dd477d8e3e 0x1b7c0ac4b0f8946 0x16643584b118d76 0x160a358c2150212) (w 0x2ae2589c5c30382 0x11f424e89999332 0x2c5e18e877c962b 0x7433484ef01e1)) (q (w 0xb3c16b81d90c92 0x56258cc23b0472 0x2bc44784b1b8106 0x1f40ab4b1d9126) (w 0x2b8e57182e6963f 0x1b1c35e87270ef2 0xdca590c7e90fde 0x15f431381d907f6))) (q (q (w 0xd4c590866d0b86 0x4b41764b21892a 0x12343638b190e4e 0x174433683e70fd2) (w 0x2c842bd857f0b86 0xbe411d86590cd6 0x140c0ee81bb03ee 0x2c862468a6c9633)) (q (w 0x7da591c04303b5 0x1a940dd8b1904da 0x2c5a58cc54f0cd6 0x170c3134b178212) (w 0x2c962ad866d086e 0x1aec35e879b0fde 0x1af628187770ef2 0x140c3cc87e91649)))))) (q (q (q (q (q (w 0x1f0c3f386aa8ef3 0x14dc2da85f30012 0x1a5434981b50266 0x2c62592c2e705da) (w 0x16642cd8063069a 0x2c6632583970722 0x1c9c173863915ad 0x85c35e87790d8e)) (q (w 0x166c0ee8b190426 0x1a9428186590b32 0x2b5e2a7864b0cd6 0xcf258cc3f50cd9) (w 0x1de639e877904fe 0x1d8435487bf0b95 0x3cc2514b2787ae 0x1c0e4a187029653))) (q (q (w 0x1cc2384c6c50e11 0x250e17387318d8a 0x1942595c1f10481 0x16b41e04ad795ae) (w 0x4244ef4b2d8896 0x1b16362872493bf 0x19b2392ca970459 0x100c1b94a978b86)) (q (w 0x298c2be857f006e 0x8e40fb4a6383a6 0x2cc638f82c6965f 0xc740848b338c66) (w 0x2cd62818b17962e 0x8b259bc44b0771 0x18dc173470f8e1e 0x1d963b283d69673)))) (q (q (q (w 0x19c259dca590ce9 0x1fac24c8b3d8c62 0x1f4259fc6bb0eee 0x2d063cf87d18fa6) (w 0x22925a1c55b0c2e 0x42404188bd05e6 0x2bfa5a2c15302ae 0x14145014aff8106)) (q (w 0x1c743f686de968f 0x2a661098a989693 0x224c478828d149d 0x101405580d29697) (w 0x2ae2bd804307f6 0x2bfc527828b103a 0x20225a5c3751696 0x228452782910156))) (q (q (w 0x7dc13a826d1696 0x19242e0866307ce 0x166403181bb069a 0x1a6c1098a99072e) (w 0x8540ee83910c96 0x74021857a8157 0x6ec1a680ab091e 0x2b62055c59900c6)) (q (w 0x16ec33b8649091a 0x16641a68a990156 0x2c72055c64b072e 0x2ac32849d593aa) (w 0x293e4d682e68157 0x22e44ef89ad1599 0x2b6608482c89533 0x1a6c32682171429))))) (q (q (q (q (w 0x2a660ee8a99142b 0x71a58ec52d0999 0x2435386a90de6 0x192c34d88d91697) (w 0x1b1c36e81590046 0xc643938133025e 0xaac52982e712be 0x77408481b103f6)) (q (w 0x2a662cd82151532 0x166c54c8a151171 0x2a66081885e942b 0xeea50ac9911429) (w 0x1d6a5a6c44b15aa 0x2d463718b4f8fa6 0x1b8c360875b1699 0x1b0456688aa8d83))) (q (q (w 0x1b0636e86c70e4e 0x562582c1091609 0xaea360cb050d82 0xc2c1204b4d81da) (w 0x19dc2ee84f10c92 0x2b2c2be83e70cfa 0x2d4e18d885c9597 0x2b2a5aacb5102b1)) (q (w 0x2b2e1a6857d0b76 0x127c0d883431695 0x1b1c38d877515b2 0x4bc09987270512) (w 0xaac4af8acd13ae 0x2b241f34b4b8212 0x7745a588b716af 0x18c0dd801d003e)))) (q (q (q (w 0x2af424f4b59869a 0x123c2468b58957b 0x18c0dd8acb08f6 0x7c40fd83970b32) (w 0x2d6631986949597 0x2d6e39387f505ce 0x15643cc8b5d8d8e 0x112c228881096bf)) (q (w 0x16ec2a483e696c3 0xbcc565857d1592 0xe5c2cc834d0ca2 0x2b2e10a8a150156) (w 0x22ac1558a7110a1 0x216c3924a7183ba 0xa24188831b108a 0x294c0978347050a))) (q (q (w 0xaac4af8b4b13ae 0x2b545a3884a9697 0x1bc03c8b4a96c7 0x112c5828b630d82) (w 0x2b5656a8a028d83 0x2b2c32a86c114e1 0x7741ba81fb142a 0x2ac10a83910b32)) (q (w 0x1aec3bb84a28d83 0x14140818ad4942b 0x29c62258aff1092 0x2d5a565c7410679) (w 0x7745384ad5891a 0x2ac10a859906ea 0x1fc4044a718d82 0x2d545964b4b8106)))))))) (q (q (q (q (q (q (q (w 0x25142ad4b638106 0x2d5a5b3c15916cb 0x275415486490cc6 0x15f24eac8ef0c06) (w 0x7744ea4b578bba 0xe5c2cc834d15aa 0xe4436088ef0156 0xd4c24f49d594e2)) (q (w 0x1a6c3254a718afe 0xe445b5c8f116d3 0x2b344ad815896db 0x40c5874b6f8212) (w 0x4cc27a8a94961f 0x55c2ab80f7020e 0x1b1c36e879902b2 0x2d7c220843916b6))) (q (q (w 0xbb44ad815696e3 0x14b4266812d16e7 0x2204450808316e2 0x192c34d88d91256) (w 0x1b044ea8b6d03ba 0x7dc11d8ad5042a 0x6ec1a680ab0d82 0x2ae1cb859900c6)) (q (w 0x123c0bd80e3154d 0x2c940d2801f003a 0x6ec12f827504e6 0x4b417382b30c66) (w 0x1b7a360c1dd05da 0x56424f89d5935e 0x2b560838079154f 0x7da592c5010931)))) (q (q (q (w 0x14b445e86c114c6 0x1c9c3fa8b5b159a 0x12540ee81bb0b0a 0x225b6c8e1126a) (w 0x4cc354c6a90d4e 0xb741948b450e6e 0x238444480f30206 0xacc15882a9061e)) (q (w 0x229239bc2ab117a 0x1cdc0ac808314c6 0x23d424a82ab117a 0x125c2ad4737926a) (w 0x20c10681590766 0x2b6445e8a63114a 0x12541a9857f0382 0x218a531c93511ea))) (q (q (w 0x14144314b458206 0x298c5a284a316e3 0x2b52531c1dd069a 0x298c31c873706b2) (w 0x1e6419e8339048a 0x1c0438d873d0eea 0xd345b686c70dba 0xe4447a859900c6)) (q (w 0x10dc5b8855a8e6f 0x1e6419e827f0c56 0x1b040fb4a638e7a 0x2b3429688bd0caa) (w 0x1b1c39387f516b6 0x16141a6873714c6 0x166c03181dd0376 0x24e447089350b32))))) (q (q (q (q (w 0xc4414287248cab 0x1bc03c812f0632 0x2dbc4af8a5313ae 0x229417988bd0556) (w 0xdd43528aff0c9a 0xe4447a81dd0a9e 0x180c47088891266 0x85456b80ab0caa)) (q (w 0x1aec3bb849c8157 0x1b745a281528cab 0x4dc26087810d8e 0x244c10a847d06ea) (w 0x1f4c38246c18156 0x1a9a3c0c6e30e6f 0x1302353c0090e96 0x1d2e09b896b12e6))) (q (q (w 0xc6c4314a6388fa 0x2b5e282855695ab 0xbb25a2ca330981 0x13043c486c30e5e) (w 0xdd4361c47d026e 0x27540a94b6d83ba 0xc6c42a4b6f893a 0xb9c4ac877896eb)) (q (w 0x22ba3bcc54f0d4a 0x1b045b686b11322 0x2bc2358c2150156 0x1af435d890f0e7e) (w 0x18cc31c849d0eee 0x19643bc46bd8a06 0x7dc44b826d0d7a 0x18c0ee81bb0d62)))) (q (q (q (w 0x1b043258b6d0b36 0x1262358c2150156 0x4cc0ab46bd86a6 0x1ac408188548d83) (w 0x1ac6055821516da 0x1d04370c7e30dc1 0xcf45bbc15316db 0x2dee282884a96f3)) (q (w 0x298a5bec535147d 0x182c2ad4b7f8206 0x1aec39f879b067a 0x18cc24e86930eee) (w 0x2afc48781dd05ce 0x1414358869b0156 0x1fd439382150206 0x2e0431c82e69703))) (q (q (w 0x29725c0c72703ba 0xed429b8531088a 0x128c2ab855b004a 0x1b743ba879902b2) (w 0x14140818b810d8e 0x243c48588c7042a 0x1ac434d80ab157e 0x2ae0558abf10aa)) (q (w 0x2ae2358c1bb15e5 0x26743bb4abf88fa 0x2ae055864a933b 0x562579c10110bd) (w 0x2e0e0828b8180f2 0x2e16529831b10a5 0x2e125c3cb7514a5 0x2ac45681dd0556)))))) (q (q (q (q (q (w 0x23dc1c888e4970b 0xbcc44a89c715fe 0x8540ee8375170a 0x2ac325869b1202) (w 0xaac5c34b858ca2 0x2e1e29a81dd115e 0x2e2607984f30959 0x8fe15d823f07cd)) (q (w 0x12b420080e90a36 0x1922533c4af14ce 0x19e4291851b047e 0x38400e80410956) (w 0xe5c24384cd14ce 0x166403181bb069a 0x133211fc52d170e 0x2bfc4734a67890e))) (q (q (w 0x55a57fc90f112e 0x182c2ac4b8792e6 0x2e362cc8a689717 0x214442f844b16bd) (w 0x22e422588aa971f 0x1b1c39e83390636 0x8fc5c78b5b16be 0x84c5c681dd0d36)) (q (w 0x2e1432882f90ca2 0xe34513423f8c96 0x1b1e2cc8063069a 0x12b4200851b07cd) (w 0xd341cf8487095e 0x155c31c8ace944f 0x2bfc29a84f316fa 0x287a567c37503f6)))) (q (q (q (w 0x2b3c25684b30916 0xd340dd806313de 0x1b1c513839703ba 0x6ec03189ef0d36) (w 0x192c5c2823f069a 0x8ec0fb4a1f842a 0x18c0dd81fb143e 0x2bfc29a8b5e943f)) (q (w 0x224c513844b072e 0xdd444f88a10d8e 0x6ec03189ef03ba 0x8fc50f8991069a) (w 0x854325869b170a 0x8fe1b8857e842b 0x8e411782150661 0x2b3e31c84c0943f))) (q (q (w 0x121c50c8a410999 0x6ec03189ef072e 0x7250cc23b069a 0x191c24582e10086) (w 0x18c4f784ad0966 0x14a450f834d0376 0xf8c1ec854f042a 0x1b1c1a68a19073e)) (q (w 0x55a363c0630476 0x286619f89ef96da 0x6ec4c886c703ed 0x196452d46c780c6) (w 0xc8c520c50b143f 0x2ac363890515ff 0x2ac3638853042a 0x2be456a8a528157))))) (q (q (q (q (w 0x1b1e10a81dd0556 0xb1c56ac6330ce1 0x1aec38e87eb16b7 0x1c7639f83388d77) (w 0x1562374c7e50dd1 0x14d43f5c4c31342 0x2e165a8815696bf 0x12ca5c6c9a11571)) (q (w 0xd941ea4b8f86e2 0x10ac274854c9723 0x2e561b284aa9727 0x22ba5cbc535112d) (w 0x2c0c3d24b99938e 0x2e6e1918a1e9607 0x1b1c4258aff1179 0x2d6a055c0ab042a))) (q (q (w 0x293210ac7f10e46 0x8e44e388af072e 0xbdc45e88b703ee 0x774328864b05ea) (w 0x18c1a683750376 0x156a363c0ab0b32 0x141419e89b99372 0xe44455844b1096)) (q (w 0x22e414689c7115e 0x273452588bd0d36 0x53c1ba81dd05ea 0x192c32886c70156) (w 0x43c2828b148d8f 0x2d6e1558a90962b 0x176c5648b230af5 0x76c1b9857e9647)))) (q (q (q (w 0x198c32482bb001a 0xf9a5cecb2307ce 0x2c8e5918b9d091a 0x1c9c5cec7f70e01) (w 0x8ec5268b228e4f 0xbdc0fb822f0472 0x6ec1cb86510c96 0x2ac2cc8063069a)) (q (w 0x225a526c6c7057a 0x28406a4b23938e 0x2e8617b8650973f 0x28bc3254ba38156) (w 0x2c8c1ba89c70556 0x1b1c1ba81dd1746 0x28d447b4a2f949a 0xe44363859903ba))) (q (q (w 0xbdc0fb823b129e 0x192c32880630376 0xdd459189c70156 0x28bc1c8865105ee) (w 0x218a4a7c1dd0156 0x1922517c1dd14aa 0x1b1a51ac17f01de 0x5ba363c94f145e)) (q (w 0x2cc24a7c0a3034e 0xb12517c327021e 0xaac3bc4a4d937a 0x19642cd81dd0cd6) (w 0x7745ad459b8d8e 0x19a451a47798cb2 0x28d42778ac2946b 0x9cc0d28b4d146b))))))) (q (q (q (q (q (q (w 0x2e840fb4a5584ea 0x1de43634ac38476 0x23fc533890c8ef3 0xd341cb8a2a9647) (w 0x7dc11c8a549457 0x18c0dd865105ee 0x1b1c33580ab0b32 0x1de429685351646)) (q (w 0x28d22cdc2bd0b36 0x9cc09f81a10576 0x57c0fb823904ea 0xaf433581bb05ee) (w 0x2ac2cc80630ca2 0x2cba0afc59b0d8e 0x192432882bb05ee 0x2e4c2a684e7027e))) (q (q (w 0x18c0dd84c90856 0x1324561815e8993 0x166403181bb0b36 0x57e15e80ab0a9e) (w 0x13261eb899f0f25 0x139e17b80a702e1 0x19422cdc28b067d 0x28d40d2477985ea)) (q (w 0x1a54154812d0a5a 0x1ca43fc82e705da 0x9d413986ad0fda 0xbdc0fb823904be) (w 0x53c03181bb03ba 0x196445a8869116e 0x153c33586a50c06 0x7de3bc88ab0ca2)))) (q (q (q (w 0x7dc45681451455 0x6ec1c88779116e 0x2ac2cc80630b0a 0x2e620fbc15f0d8e) (w 0x2ac1ba81dd05ea 0x2ae32881f702be 0x2e7a0afc1d905bd 0xbdc32641f78542)) (q (w 0x2ae055864a8b33 0x1ab619e89d305d9 0x562363cb110eed 0x1c1638287d30dc6) (w 0x15a23bbc5ad041e 0x100c2be499f8a8a 0xefa51ac57f1457 0x2c2424c4a5595fa))) (q (q (w 0x2c4604e83d49587 0xcfa591c10110ad 0x121c2574b2f96ee 0x28be2888a2e9663) (w 0x19c25adc2ab10ae 0x14444be8b779612 0x1dda5c9c327021e 0x20c10747778106)) (q (w 0x1a625cfc5ad1733 0x163a34cc58f0c5e 0x25f25d1c4c10c6a 0xb6a5d2c1030a22) (w 0x9543438641049e 0x2dde5bb849c974f 0x3525d4c6590a22 0x17943484bab8172))))) (q (q (q (q (w 0x2ebe288849c975b 0x1fea5d8c9e30c29 0x1a843264bb38fc6 0x2ede2bb85a0976b) (w 0x132a5dcc5430995 0x20425ddc48d0a7e 0x13025dec08300fa 0x2ea25dfc5951356)) (q (w 0x10b42ff4bc18206 0x17bc2f889ea9787 0x2f1e31a8592978b 0x184c5e4c7e30f9d) (w 0x1f2c30a4bcb8f66 0x2f2e5e58590979b 0x47c0b8803505bd 0x1e8c3db8592979f))) (q (q (w 0x163a3c4c7890c6e 0x1e245a24bd18c5e 0x15040bf47898982 0x11842b8419b8336) (w 0x2c243394bd38a42 0x2ece5d987b28ce7 0x1ed23fac9970fe9 0x116c2b747b58fa6)) (q (w 0x2f562a2856e932f 0x16923d7cb9d0f5d 0x27ec2504b9d86ea 0x2f6609084ac97af) (w 0x185c3accbc90eb1 0x2f26040844f0786 0x16725edcbc70981 0x173c3434bdd8bc6)))) (q (q (q (w 0x24042f288fa97bf 0x3cc5d7886097c3 0x2f9602c85a097c7 0x12ba5f3c52d0345) (w 0x191416d4be98246 0x2fb632282de97d7 0x225f7c48717d1 0x280424c46b78d6e)) (q (w 0xdec3c4475b8eb6 0x2fc64e886969403 0xf025f9c5e50676 0x113c2f286150eb2) (w 0x2fde1ca83d297eb 0x20725fccabd077d 0x1d1a5fdc28d0516 0x93c15247478e92))) (q (q (w 0x200c147883e97fb 0x17941bd8bbe97ff 0x40c23e8ba8977f 0x30065d986969753) (w 0x12b23d9c7e30f65 0xd842bd47e38a3e 0xdd45ee4c038ba2 0x30160878bae97bb)) (q (w 0x12ba603c5770b39 0x19643494c09806e 0x24a419188589817 0x23d41918850981b) (w 0x1a1431e8580981f 0x259e21989669823 0x19a215dc1bd0575 0x16f430046698b82)))))) (q (q (q (q (q (w 0x17f62de85fc8c03 0xe821d1c34d0745 0xd341cf43a1869a 0x124e1a78492873f) (w 0x7e21b9c34b06e5 0x16f42ff41f98376 0x17862dd85e08bff 0x2d320edc1b903b5)) (q (w 0x16f45e14b4d8616 0x17362d985cc9787 0x17222e5c5b30b95 0x6cc0f645c98b66) (w 0xd761a1835c83db 0xe1a1adc34306b5 0xd141c44387868a 0x17ce2da85f28713))) (q (q (w 0x71a2bac5b70ae9 0x6c40e441c78362 0x2e9e1968ba68393 0x106254ec5bb1539) (w 0xf9453e44198a76 0x2f261478bc894fb 0x2f125dfc5a7177d 0x169c5fa4bc58b6a)) (q (w 0x2de00b80b697eb 0x220d8c1b112c9 0x1aac00446b58d6a 0x2635980088d57) (w 0x37a017c6bf005d 0x1c2c11640df8d9e 0x1afe386822c8d67 0x9aa116c7110459)))) (q (q (q (w 0x1ccc182426b8e2e 0xc1639a83048d9f 0xf5a385c76107ad 0x1d9c1eb470d8ec6) (w 0x1c5e3b483d68e23 0xfe21ebc76b07ad 0x1dbc21043f98eda 0x13763c684dc8843)) (q (w 0x15d2399c7a90ae9 0x1e9c2ba47358f5a 0x15d63d585748ec3 0x18ea3b1c7db0c75) (w 0x1f7431d47678fbe 0x1b3e3fb86ce8c77 0x37a210c7f70841 0x1fb41fc40df8fda))) (q (q (w 0x1d8e3f6876287f3 0xba365c7d30d95 0x1f4c135402f8fa6 0x1b963d186e484d7) (w 0x1bc226ec7a309b9 0x1d2436646f18e92 0x1ace3f286b28d9b 0x1aaa385c7e50e15)) (q (w 0x1f9c35f46ab8fce 0x1c363f3870c8d7f 0x1bd23a4c7e70ec1 0x1f8437e46f58fc2) (w 0x1d463f087508dfb 0x1d32399c7e10e65 0x1f14004474d8f8a 0x8b63e2822c8013))))) (q (q (q (q (w 0x1b52388c7c50e21 0x1e5c35a46d58f2e 0x1c5e3cb87168d6b 0x1b5a37cc73b0df1) (w 0xf8400e46d78e76 0xd3e1a7801c87c3 0x721a5c34b0039 0xd0400e473b91ae)) (q (w 0xd361a6801c8683 0x721a8c3510039 0xf9400e43db87b6 0x1d86448801c87cb) (w 0x723b4c8c10039 0x238c00e476b918a 0x1dbe46d801c8edb 0x723c6c8c90039))) (q (q (w 0x20bc00e479791a2 0x1e9e466801c8f47 0x723d4c8a90039 0x213c00e47ab901e) (w 0x6e00d83e6803b 0xf9a3d6c87107cd 0x5c1f340118022 0xf9e43f87ac802f)) (q (w 0x1cea3d6c1bd1699 0x21bc1a0473b90fa 0xd460df83508683 0x15d239ac1b70e69) (w 0x6dc3a44575836e 0x6de0db87328e93 0x1da2399c8670ec1 0x21d43b5476190e6)))) (q (q (q (w 0x1dae445876c8ed3 0x1e323b6c8830edd 0x21ec3cb476f90ee 0x1e5e41387a28f1b) (w 0x1ea23d1c8790f4d 0x201c3d547a790d6 0x76423801c8f53 0x2da3d5c5ad1791)) (q (w 0xc7443140b78016 0xab439247c58636 0x11b45c847d3855e 0x5c00d88de8fb7) (w 0xf523eec9310022 0x1f8623687df86d2 0xcfc3f2c6bb0e7d 0x1f9e087831b0a22))) (q (q (w 0x1fb6400873105d1 0x18b4332829d065d 0x1fde2e7868d0d0a 0x201e0e982b705bd) (w 0x203e08d81210e65 0x20be45c85e51165 0xd2a427c31d15d9 0x21c625989950916)) (q (w 0x133a43fc9791291 0xfc16d4891825a 0x120423f8a949153 0xf0e22583c29183) (w 0x564462c9d50945 0x1414466c1031193 0x26bc50b82c691a3 0x2ccc3be48d793ee))))))))) (q (q (q (q (q (q (q (q (w 0x7840f387248efb 0x236e0ee820a8e4b 0x283a471c12f0d5d 0x11141eb49658a62) (w 0x8041764a0f887a 0x2a5607f81588403 0x184a576c28d067d 0x1f5a599c5b30b6a)) (q (w 0x5240784b4d8dce 0x13d41eb4bc9891e 0x1c5c3e085cc9827 0x30564d185568b9b) (w 0x305e27a853112ca 0x4bc60cc2b305d1 0x307629885569837 0x253424e4c1f89ea))) (q (q (w 0x1e6c3cc89af12fe 0x18e41744c218aae 0x2ff61388bfc9847 0x1ce2612c6650d11) (w 0x1b4a194c329045a 0x13e460e47398012 0x309e20280b2983b 0xd02614c1e50b25)) (q (w 0xf32615c11d024a 0x148c4e54c2d871e 0x30c609284ac985f 0x30ce2a585490fb9) (w 0x3d435a4c35899a 0x30e631982e6986f 0x184261dc1e305d5 0x11142ad4c3d8b86)))) (q (q (q (w 0x238e09988e2987f 0x55a620c08302ad 0x52c4e742018402 0x25de4bf8976939f) (w 0x310e3d287990e62 0x24ca622c5030ab5 0x311e2d985b90cde 0x2812624c5b90cd9)) (q (w 0x152c2684a058296 0x313632e86709897 0x52c46f4317862e 0x98c3494c4f8292) (w 0xd1c1a1849898a3 0x98461c8c5098a7 0x114c38587709873 0x31561c884ca8ee3))) (q (q (w 0x6ec2de82771541 0x316631b859298af 0x19d2624c5b31891 0xc546264245848a) (w 0x1ce639c8116989b 0x316e03b810702b1 0x317620a841b0b1d 0x1a4262fc4390ec9)) (q (w 0x1a52630c5b90b6a 0xe442ce4c638cc2 0x319e187833898cb 0x1a42634c0830781) (w 0x31ae29b85590826 0x1b02636c0430695 0xa410646c180da 0x31c62e5866c98df))))) (q (q (q (q (w 0x26fa122c2470489 0x4943b54c73890e 0x5643c0821098eb 0x31b60dc8c6c98ef) (w 0x31e61ba852d09a1 0x14a263dc6610d25 0xd3263ec4af0802 0x1f242f94c7f8036)) (q (w 0x320e18a83389903 0x321614082870e25 0x6c00880170edd 0x297c1074c87921a) (w 0xc8c4304c89867a 0x32363a383389917 0x1262631cc6313d5 0x1d0419c4c8f88fe))) (q (q (w 0x2db40ac4c918dc2 0x32564bf86969927 0x1a2a64bcbf10679 0x25644bb4c998cca) (w 0x326e4bf869492ef 0x1f7264ec1e50419 0x121c62a4c9f8cc6 0x35c0cb80d298ab)) (q (w 0x115c23187dc832f 0x328e1f185289943 0x251a652c6650d0d 0x324c19e4c15982a) (w 0x32a61a983be994f 0x1ee2655c01718d9 0xc8c52d4cad8e62 0x2bd419c4a5b8a16)))) (q (q (q (w 0x14dc298871695eb 0x14dc2988764995f 0x14140818c209963 0x32d64d7849e9967) (w 0x224264acc950f31 0x200434b489186ea 0x32e62f18696996f 0x1e06107878102ad)) (q (w 0x155a23ac42308e9 0x25142ac4cbb8a16 0x134c32185a0997b 0x3306092801c997f) (w 0x31fe1c5839318fd 0x1cf4661c95905d1 0x331e08e834c998b 0x2612664ca0f0c29))) (q (q (w 0xd8c1ea4ccb890e 0x171c59d833e86c7 0x152c2654ccd8642 0x156a668c38b199f) (w 0x4746604cd38f4a 0x6f456883e69983 0x1b6266ac351069a 0x335e2d0859d04ee)) (q (w 0x156266cc6e11595 0x133c296812d1886 0xdc1e54cdb8996 0x1cf419e4cdd87a6) (w 0x83a670c97719bf 0x47425747038e06 0x33960f28c8899c7 0x155c673c9b10939)))))) (q (q (q (q (q (w 0x22a645482dc99d3 0x33ae1ff83fd0d15 0xd3a676c4e30cd1 0x268c3484cef891e) (w 0x196434849a38aae 0x33ce352864e99e3 0x55a67ac4270bfd 0x314c4614cf7875e)) (q (w 0x1c3c37e81ec99f3 0x33ee1ba84ca8dfb 0xe1a62ecc5d0ab1 0x19c111438780a6) (w 0x33fe0f482e699fb 0x1ad447181eb05d5 0x163a680c7130e1e 0x104e62e8413081e))) (q (q (w 0xd141a183b9117d 0x340e18e866e98bb 0x145c07080110699 0x18425584af0a3a) (w 0x14ac1ee85269a0b 0x14ae28888488a4f 0x341e2a384550add 0x261e2f28659130d)) (q (w 0x67c0ce82790185 0x1fe2061c3e30a82 0x1a74327419f8ec6 0xe420480b284f3) (w 0xe606880d504a6 0x5c2684c42b0745 0x1a12685c09d023e 0x147c2594d0d8d3e)))) (q (q (q (w 0x34463ff86969a1f 0x2fd2689ca070941 0xc1c0bf4bf586f6 0x345e0a289c29a2b) (w 0x2f9268cc09508ed 0x17442c14be580ae 0x347631884be9a37 0x26862ab89a1097d)) (q (w 0x251c32c8aa90ff1 0x347e28583271553 0x1cca690c09502e1 0x2441a74d2380b2) (w 0xa442288b429a4b 0x133421583a09a4f 0x123c695c4cf1a53 0x34be0a1816e9a5b))) (q (q (w 0x163a698c089034e 0x1a5a699c5e706f2 0x2d042ad4d358bca 0x14b44e74b418c2a) (w 0x34e60a3816e9a6f 0x34ee0b5805502e1 0x15fa69ec6311341 0x258c33a4d3f97da)) (q (w 0x2f1e5e3893c92c7 0x174e2e981d70af9 0x35062ce80ab0b3d 0x24f42f28a311a21) (w 0x350e2bb857c9a23 0x170c6a2c5770af5 0x258459f867506a6 0x35261ba8bb69a8f))))) (q (q (q (q (w 0x12ca6a5c487099d 0x4743994d4d86ca 0x1a6c3264d4f824a 0x2b1e56385569aa3) (w 0x10826a9c5771a81 0x25542f583770832 0x26ac2c7441992fe 0x355637a87648843)) (q (w 0x18424d5c9ab0b25 0x121c2554d5793c6 0x2fd603f8bf49ab3 0x2e8e4aa8a0d1745) (w 0x13026adc7550781 0x11f45df4d5d92aa 0x358624189a09abf 0xcfa27bc4f70a5e))) (q (q (w 0x1272122c321048a 0xb9a26dc4d709b6 0x13026b1c1b3036a 0x40c4264d65826e) (w 0x35a62bb86489acf 0x330c38d4d6b8742 0xc6c6b6c10114f2 0x4b40a2884d105a)) (q (w 0xaac27584ed099a 0x12ac02084ac9adf 0xda42bb83a09ae3 0x9741984d7387c6) (w 0xb8432585830cfe 0x279430b4d7583b2 0x23642d4828d0b26 0x160c21b861f0b86)))) (q (q (q (w 0xcc0f283d50c96 0xe446ba88cf05ae 0xd143248d731ad6 0xbcc44783e30692) (w 0x238434e856a9ad7 0x232446885111196 0x35ce08183430106 0x22fc6bac3690afd)) (q (w 0x35ac32282cf1ae6 0x5f44268c311186 0x13bc26684cb0326 0xd0427284eb09da) (w 0x20b4179888f02f6 0x35ae6b788a705ea 0x1414462c8c502a5 0x144450f4d6f8206))) (q (q (w 0x19426bbc3231ae7 0x140c6294d6b9ad6 0xb7415b8c6c9af3 0x20c4474d7b85c6) (w 0xd026bec2f302ae 0x30ac2564d7f86e2 0x230c6b381529b03 0x4dc27684e51b02)) (q (w 0xd1c6b2878b0dce 0x12b44614d67868a 0x229c0a980f30212 0x35943c586e71ace) (w 0x13942768347068a 0x128a6b3c8c7026e 0xd026c1c1030a0a 0x35c42568d8581c6))))))) (q (q (q (q (q (q (w 0x25e26c3c4e509da 0x359409b8d898a6a 0xcba6c5c345068e 0x974326830705ea) (w 0x13bc27286890d0a 0x28bc5ec88c289df 0xaac0bd884d0682 0x13b432682f5114e)) (q (w 0x20b427788e109ca 0x2c52277cd6b1ace 0x2f666c388c3068a 0x213c2888d130429) (w 0x2f64465869d11c2 0x229c4268343068e 0x47c2778d871186 0x359c41688c701e6))) (q (q (w 0x2c043494bd99ad6 0x1fe43f48b01866e 0xc743b187d90e7e 0x19641a483470556) (w 0x15a468c81709a27 0x229c17a81a91a16 0x1a7446c88e11a26 0x14144264d198d42)) (q (w 0x2ae43c189af0932 0x2f642778d191196 0xf8c1a18347068a 0x231c27284eb07ba) (w 0x359c4168d871186 0x178c6a944ef9ad6 0xd0268cc69717b3 0x2b6a277c4ef02f6)))) (q (q (q (w 0x2b0e28883231586 0x359e1a383451ac9 0x127a56bc53515ad 0x21341a183470206) (w 0x35ae6b38783135e 0xb1a629c51118a5 0x4846c24d8793f6 0x36364aa8ab89b0b)) (q (w 0x21326c7c10f1099 0x11b42b34c5398a6 0x364e0d585689b23 0x365634f84730ad9) (w 0xd1c32c87d914a1 0x365e18e82ab0692 0x2132629c9af18a5 0x13bc46e4d999aee))) (q (q (w 0x366e1c6859c89df 0x2b7a6cec3231099 0xd1c155831d0fb2 0x10dc2b44adf8692) (w 0xd1c1a284c09b3f 0x6c00883409b43 0xff46d2c45b1b47 0x2f5c1634da791aa)) (q (w 0x36a608782c697af 0x76a6d5c57719ad 0x363c24f4dad84b6 0x30a26c7c343068e) (w 0x36926d7c349068a 0xe441e84da588ce 0x1b741558cc29b63 0x3cc6158153114e))))) (q (q (q (q (w 0x13340968371095e 0x35c429180110a96 0x23546c588c7090e 0x34543444cc38682) (w 0x1a7428f8d710c7e 0x2df44634db38682 0x12bc259848709e6 0x330c41681211afe)) (q (w 0xd1c1a28db31196 0x176c3454cc38682 0x108c67580109aff 0xce2675c3d507a2) (w 0x43c18d84a1133a 0x33aa6d9c343068e 0x19c04188bf06d2 0xbcc416888f11a2))) (q (q (w 0x36cc45388a905ea 0x5fc2828307061a 0x33ae1a188d5109a 0x223a6dac2f51151) (w 0x7740ff827f0446 0x5640338acd067a 0x7043a387310dce 0x42424f89ff0efe)) (q (w 0x1a5a0ffc343068e 0x1ffc19e85590c16 0x255451887470f32 0x36de55f85350f16) (w 0xd026dcc747067d 0x237466188c319d6 0x1eac4474ceb89de 0x36cc45388a905e6)))) (q (q (q (w 0x369c22e88d9101a 0xd0c683856f117e 0x2322454c4f30a8e 0x231c4c188bf00fe) (w 0x20b4406810314c6 0x22a40d481ab0326 0x13cc29085c30022 0x5fc18686890d0e)) (q (w 0x232c34e8d15109a 0xd1466188c319d6 0x2374277834311aa 0xc2c0bf430d8682) (w 0x15ba185c4ef061a 0x10ac267430d88ba 0x39c07788a9899a 0x229a661c8d50036))) (q (q (w 0x6546d9816b05ea 0x13cc29188c3109a 0x3bc07184cd1afe 0x26c46c14ceb81ce) (w 0x232c461884d0aae 0xd0c27985210a46 0x33ac4168d7f163a 0x2c7607380ef1986)) (q (w 0xb72516c1a71459 0xd145be4cc385ea 0x33ae2798b7d868e 0x63e163899b031d) (w 0x229c155831b021e 0x230c5bf882d1986 0x33ac465851f109a 0x3b40b9834509e6)))))) (q (q (q (q (q (w 0x36dc46c499b81c6 0x1a7434d88c31196 0xd144cd8689095a 0x2c7446380e301de) (w 0x1f6438d82c69337 0xaac18d810f163b 0x20b268ac349068e 0x34544538cc316fe)) (q (w 0x1f8c4614d7f868a 0x3b4077884d1afe 0x176c3464d7f81c6 0x13342a1801b0a42) (w 0x235434e8d7f118e 0x18b26bfc0e701de 0x23642ed869b08d6 0x223c145828d101a))) (q (q (w 0x9fc45382dd05e6 0x1d1c19c833d0636 0x152c34a801b1002 0x133446388d50a5a) (w 0x14d45454da7918e 0x35fc465884d1b4e 0x3bc0718347068a 0x1c52076c0ed01ce)) (q (w 0x35fe4618a8b8a46 0x3b64cd865701d9 0x266e0d380a102cd 0x12b25bec50516f9) (w 0x232c5be88c319d6 0x3bc071816b0352 0x232a5bec84d01ce 0x38c3f184ad19d6)))) (q (q (q (w 0x13cc2504ceb81de 0x1a743918685140e 0x345446582c70cae 0x33ac4618b15021e) (w 0xc3c1a18347068a 0x128617a88a70556 0xd0c1a3810f17ad 0xcbc12e84a0962b)) (q (w 0xc1c4268b7d05ea 0xbd46d988a68943 0x654465816b0a0a 0x1334071884d1386) (w 0x6c6bf80e701de 0x231c26684cf0856 0x3bc07188d50942 0x360a0cac0ed01ce))) (q (q (w 0x128619c873f135e 0xd0c42689c31196 0x10ac00d8a8b1186 0x38c46a84cd099e) (w 0x2a2e18780e701de 0x35943c5830f1919 0x2a2c4638347068a 0xc2c0768195105a)) (q (w 0x63a076c8dd09de 0x63e15583270202 0x1c520cac401095d 0x12b2185c48718fa) (w 0x28dc1134195832a 0x19c6be8083111e 0x31f42564a8b82ae 0xd9c0ec804496fb))))) (q (q (q (q (w 0x22fc5be80ef069e 0x1d1c43781dd1516 0x4dc373815700ce 0x1e2c3788191015a) (w 0x231c1a283471aca 0x63c4538c2b0616 0x232c470850b02e6 0x2b545a24191909a)) (q (w 0x1e0c4b081370322 0x231c1a283471aca 0x63c4538c2b0616 0x238442688cb0a16) (w 0x2134470832302e6 0x229c32c8ade831f 0x3bc0bf83071986 0x20b46c28b7d0c8e))) (q (q (w 0x2384426850b031e 0x2edc467418f9196 0x2374277818e8323 0x16ac6d7418f81da) (w 0xc2e6628338860f 0x367433846f1863a 0x19646bc8a070fe2 0x63c46188cb0a06)) (q (w 0x229a0c7c0ed11c2 0x5b417a884d021e 0xa2c19e4a8b81e6 0x2b7e46a8da495ab) (w 0xbd45becd97114d 0x19640cf894697af 0xaac1a483470a5a 0x25b45d9858e9857)))) (q (q (q (w 0x31f61a483450bca 0x3b44708bd70ca1 0xaac3b14bd791ba 0x1ed43fe89469987) (w 0x33ae350864a998b 0x159c2798b9b1099 0x367419b4d158d42 0x23826c2c7471aff)) (q (w 0x231a6bfc0ed1afe 0x2e7c09b88bf0722 0x1d044ac8aa305da 0x167c0ee8d7f0e7a) (w 0x361440086930bc6 0x223c146857719ae 0x31f445388cf05e6 0x33ac46c86511b2e))) (q (q (w 0x19640c78bd7105a 0x35fe46e80ed11c2 0x231c262c1370989 0x251c3fd87850a8a) (w 0x365e4708347068a 0x36126b3cd67118d 0xbcc4478d85851a 0x30ac4a388a71002)) (q (w 0x13126cec6510a5a 0x231a262c347068a 0x33ac46c4da58a8a 0x18ea6cecd9d1b4f) (w 0x19641a483470556 0x36be56f8d148c77 0x223c6d78d8511b1 0x229c3c58d9d05e6)))))))) (q (q (q (q (q (q (q (w 0x36163288a310c76 0x359a6d9c51d0965 0x22fc2bb8cd70722 0x23642d485ad119e) (w 0x36741798daf111e 0x3b44708d7f1b0a 0x63c5eb882d09de 0x2df446e865111ba)) (q (w 0x1332076c0ed11c2 0x5a0c7c4cb00c2 0x235468a846708b6 0xd0c1a28b3689df) (w 0xe661cc84d0966f 0x273c45f4b7d8296 0x1a6c46588d9166e 0x2cde3db875d0d3a))) (q (q (w 0x194417b81ff1059 0x2f5e4c888a683ff 0x121c0c74d1583fe 0x16a459b85969acf) (w 0xd1434d88d90bca 0x223c0f2864b0692 0x2cde6b388c31a2a 0x127c3bf86c515c9)) (q (w 0x2b961a183470212 0xc1a68ac5a918f9 0x273c3ba88bf141a 0x13bc465850319f2) (w 0x230c32c8d1511b2 0x223c0c7848d1ace 0x194457288a705e6 0x359c4618b3711c2)))) (q (q (q (w 0x1b1454582c689df 0xc7445f83070f72 0x223c1c980590556 0x1de417b84d1114e) (w 0x1944277882d028e 0x359c4618b3711c2 0x2d743cc8aba89df 0x14b42a288cb1517)) (q (w 0xc1c45f4abb83ca 0x230c2438a05198a 0x2f5a55dc52d1576 0x13bc55d888f1856) (w 0x1794600858e9577 0x192c572c69b11b2 0xf4259bc349068a 0x230c1c983650126))) (q (q (w 0xbe42d381ff117e 0x192c328869b11b2 0x53c2968b37114e 0x23642d4888e9857) (w 0x194434d82f3198b 0xd145724d7f8c96 0x35fc59b4ae58692 0x331259bc52d1856)) (q (w 0x194434d8ae505ee 0x238459b882d0c96 0x3b4277852d1576 0x7d421885fe89df) (w 0x5a55dc5a10b3a 0x133c2688425091a 0x15c02f83d313ea 0x13446758aba966f))))) (q (q (q (q (w 0x30ae1ce85a100be 0x35e43fac7f5128d 0x192c461869b11c2 0x133c26884870a5a) (w 0x35e62e7857c998b 0x232c6628abb09a1 0x15dc2d0805f1856 0x3b427788cf073a)) (q (w 0x177e2ef81da89df 0x229a55dc5e30b45 0x1ffc68c463b8c76 0x331655c85351462) (w 0xf4a68cc347068a 0x2f942ce81f519ea 0x35fe1ca8577176e 0x20c1df89571ac9))) (q (q (w 0xbd4447882d0b5a 0xd0c1a3834505e6 0x35fc45f86511b0b 0x238446c8d13114e) (w 0x3464465869d0d42 0x13bc46380ed0c96 0x346615582e881db 0x31f26cec2f50c99)) (q (w 0x238446c86590b4e 0x15f263ec69d0d42 0x23c4c94daf85aa 0x34544c8888e9b77) (w 0x196468988a71b7b 0x1a7435088e111b2 0x18cc4a187b89b7f 0xd142f28d150b2e)))) (q (q (q (w 0x192a68ac1e50692 0x3b446788cb1b7e 0x271e0f289c69b7f 0x2a1c6e0c535128d) (w 0xd1434d88e11572 0x14d469a4dc3868e 0x370c46c8ab9150e 0x36fc3258347068a)) (q (w 0x13bc46380ed119e 0x13be2438c2e81db 0xf426dfca5b1099 0xe4c5054dc3872a) (w 0x36844634dc5828e 0x59a6d0c12d028e 0x3b446e4dc78286 0x40c03e8aa681db))) (q (q (w 0xd1c0d5884d101a 0x37264618aa78686 0x15c256fc01715bd 0x123c0784dcb8352) (w 0x3c60a08119056e 0xd146b281a91059 0x5c6d14dcd868e 0x32962e78ca49b47)) (q (w 0x2b7e22d88d515bd 0xe626d1c8d51b45 0x2743f04399828e 0x373e2a084f08fc3) (w 0x15fa6e8c48b1451 0x14fc5094dd38aee 0x361e6c3849e9bab 0x151c6ebc5411b45)))))) (q (q (q (q (q (w 0x376e1b283ca9bb3 0x213458ac3271629 0x3776279852111c2 0xffc255863f0d09) (w 0xc6c5744ddf87f6 0x378e0d485689bc3 0x1de445382ab1bb9 0x37766f1851d1186)) (q (w 0x2c5647082ab1629 0x213458a8d9d114d 0x1474290855d1186 0x236258acddd09e6) (w 0x1a7435088e11a26 0x1de44538dcb1bbb 0x37743254b15962a 0x147467c4dcb91ba))) (q (q (w 0x35f43274cf989e6 0x3cc259835f117e 0x33e46b588c302a6 0x1e2c3c186e7135e) (w 0x2c5441684c5026e 0x365a262c52d1b4a 0x20b429684c50d3a 0xa3437e44c5962a)) (q (w 0x1c469886d0512 0x1bf61908afa800f 0x230c6b384871b01 0x231a436c4f30a22) (w 0x287c176886d026e 0x178c2bb859f03ba 0x25644b68693119e 0xc8c19c873d12fe)))) (q (q (q (w 0x238446c8659109a 0x2c54416869d0d42 0x23746e588a7098a 0x2372262c8dd0c96) (w 0x113c30a486d8c96 0x9742f048d38522 0x19646de88d895f7 0xe346d54b1591c2)) (q (w 0xbcc6c288bf1afe 0x2c5446788d90ca2 0x1a743508ddd114e 0x15a267cc8dd10da) (w 0x1244553864909c6 0xda44618341056e 0x368c45f8d7f06ca 0x15dc54d8cf91b0a))) (q (q (w 0x1944179888f11aa 0x23646ec8779105a 0x37744538b15119e 0x21b434e84c50d42) (w 0x37242b44aa791ba 0x368c43784e314fa 0x15dc6158cd7072e 0x20b432882f3111e)) (q (w 0x229c58a88cf0ef2 0x2a9c46386a11bba 0x2374436869d1bb2 0xc8c5e04a7d898a) (w 0x13c428b88c3109a 0xe5c6d1848d14fa 0x2a9c4638c2b19ae 0x1de4179882d0aee))))) (q (q (q (q (w 0x376458a88cf0ca2 0x1a846ee88e1114e 0xd1c262886d0d3a 0x2132262c8dd01da) (w 0x13cc28b88c3161e 0x1d5a53ec343068a 0x131421b83bb18a6 0x1d5e04183450686)) (q (w 0x230c2448d810c75 0xd141dd875d0eae 0x10dc0418a7d0686 0x12340c7463b898a) (w 0x35944ab83ba8eaf 0x20c31d8757118e 0x10dc1a18347068a 0x1742d0463b898a))) (q (q (w 0xc1c467819d00b6 0x25545068dcd1b42 0x369a02dc8bf01da 0x1d5462e4a7d8b5a) (w 0x1d5c463843700b6 0x46c1a0405b898a 0x145c2448d71095a 0x1d5c6cc88c28eaf)) (q (w 0x18ec4168a7d00b6 0x335a02dc8dd117e 0x233c54d8d7f078a 0x16c23688d91a2a) (w 0x19ac0fd84c511aa 0x7742d288ce80b7 0x1c24506820f060e 0x2041de875f0eaa)))) (q (q (q (w 0x22fc40685ad051e 0x1174213842311b2 0x16c6d18adf08aa 0x131421b8343068a) (w 0xc1c0ee819080b7 0x1d543848a0d041e 0xa3c04083bd0ebe 0x236445f880d0b5a)) (q (w 0x2b7c22a845d0846 0x10dc1a183451b46 0x13c42b1864a8323 0x3b402d863d0c86) (w 0x16e46e84c50322 0x2384076c69d0c95 0x375a02dc8dd00b6 0x16e262805b084a))) (q (q (w 0x23744368ddd17ad 0x317202dc05b111e 0x169c2c787b70eba 0x31f46a288ce8323) (w 0xfec1ff88bf10da 0x2374262805b08c2 0xc1e146861480b7 0x223c68a8cc5119d)) (q (w 0xd1c1a2865105ee 0x16c4658d8b105a 0x180c33586a4877b 0x158e02d84c58c96) (w 0x18ee5db8b3719ad 0xe4446a82f30aee 0x1cc465b4757918e 0xba42ac860b101b))))))) (q (q (q (q (q (q (w 0x14b40968c4319c2 0x230c2438c55137e 0x229c17c82ab03fe 0x16c465814f0eae) (w 0x1d5e1de88c70ca2 0x18ea436c48f137d 0x26fe2bb863b8722 0x23543ab882d1742)) (q (w 0x15623abc3bd118e 0x325c5728c430c1e 0x132c267852d025a 0x121c02d88cb0bca) (w 0xbcc45381ff1186 0x233c68a888f0ca2 0x158c470864b0eae 0x2e5253ec3bd118e))) (q (q (w 0x29f41c58da30a36 0x7fc46184ef090e 0x223c32882f3114e 0x231c3ab88cf1a2a) (w 0x1d5e2b188e1077a 0xd241a285e50321 0x1c1734191917e 0x31ec30a8633050a)) (q (w 0x25fc3ea8bd90d26 0x1d7c3aa875d0e62 0x112c0c888cf18ba 0x1d5c02d88cb117e) (w 0x3cc1cb8a26800f 0x14b40a984cb031e 0x1cc437288010d2e 0x289e24382e90e5e)))) (q (q (q (w 0x14b453ec9a50d2d 0x20b4513812d099a 0x230c243865105ee 0x264445382ab03fe) (w 0x16b44478d530bc6 0x112c0c888cf000e 0x158c4708757117e 0x231c02d88cb11aa)) (q (w 0x19646df4007877a 0x232c325869b11c2 0x1e00388d900b6 0x2f7a02dc2f90ca1) (w 0x115c6ed4191861e 0x10941e641ff8716 0x158e0488168877b 0x23723abc3a10995))) (q (q (w 0x48c38a4007800e 0x231e1b28d58905b 0x233e24685490999 0x1332513c1dd041d) (w 0x190c2bd4aa7891a 0x15fc6d6857a95bf 0x3742587c64315cb 0x2440b74b158236)) (q (w 0x2f5e1468db8966f 0xf52621c69f13cd 0x147c2554c53814e 0x31f60d4816a98bb) (w 0x32de0e9811905bd 0x76a0b7c0a702dd 0xc7419c4cc584b2 0x3456084896a99f3))))) (q (q (q (q (w 0x1da26b5c97b05d5 0x23fc00b80110036 0x46408f87689afb 0x13341ce8cee9aff) (w 0x9c42ff4cef89a2 0x74c15a82da9b03 0x10b402c83a29b0b 0xf5a6c5c3cb07aa)) (q (w 0x76a6cbc3f709ae 0x15ec12b8d998086 0x1a1431e8da18afa 0x368e34d85cf13ce) (w 0x369628186591345 0x1ada699c5a71a65 0x2cfa6d3c0fd0222 0x6c3cb4b3f8a06))) (q (q (w 0x36ae41e8011002e 0x36b628c848d1ba9 0x5a0bfc30902fd 0xba2184c45508c2) (w 0x25544ac813712f6 0x39416882ba9b7b 0x3726398877e9b7f 0xc601d8031043d)) (q (w 0x6723e9c7d3058d 0xc9c512417f82fe 0xa6c1114a258cb2 0x272a0e6c097039a) (w 0x71a14dc6430a3a 0x1ad437a813b1876 0x337a37ac7130e1e 0xa4454149cb92b2)))) (q (q (q (w 0x142c1918aaa9877 0x337e19188449557 0x562648cc9102a5 0xa2c6534dcb8dca) (w 0x1a7c5084dcd80fa 0x27164e284be9423 0x350a6eac07d02b1 0x191c16f4dd78b9e)) (q (w 0x377632588849bb3 0x2d5a519ca33097d 0x121c5144de383ae 0x379e3218a689bcb) (w 0x31926f4c1d91591 0x274c6b14c658aee 0x2644432828d067a 0x3774442869b1102))) (q (q (w 0x2206600859090cb 0x6d40d98cdf14a5 0x1a4a432c8651112 0x100c1b94885951a) (w 0x30062968bac9113 0x156a66fc50312f9 0x4b42694d63889a 0x3776216839e89a7)) (q (w 0xd942584deb8b3e 0x37be1ff83d49bdb 0x30fa6f8c69f12dd 0xc6c4224c3f8a02) (w 0x2eae14a8baa908b 0x15c26f9c0a702d1 0x197c3b14df5884a 0x103c3188ab89bef)))))) (q (q (q (q (q (w 0x27ec24e4df998d6 0x19643f986709bf7 0x6cc4228a529bfb 0x6ce4328869036a) (w 0x21b20dac5030ef9 0x19c10648458282 0x21a6021837290cb 0x21b62ea84670c59)) (q (w 0x15d26ffc4870fc5 0xd240db45758692 0x1cd61a48734836f 0x35fa1a4c3490e91) (w 0xff46ef47498246 0x365e2d98d969aff 0x25c265bc2f1196d 0x4c69649718a36))) (q (q (w 0x21c609188709a5b 0x328a2e6c5b30b99 0xa246664ca387b2 0x106629d8418999b) (w 0x4a6094800d0255 0x1062095c2b7196d 0x29440f44198876 0x24c46f4cb79146)) (q (w 0x304c24c4ddf9146 0x10e403888c11b4e 0x4441dc83bf0882 0x14041eb4c138366) (w 0x3fc61b4e0189ea 0x6c6554c378366 0x2ef454988309957 0x28c43ff89469527)))) (q (q (q (w 0x4e4701c949177b 0x4ec5de84c09c0b 0x1c36886a906fa 0x60426e4e078366) (w 0x312415f83d70226 0x1fe43ff89610ec6 0xddc1bd87350d2a 0x4dc35b8bbd097a)) (q (w 0x6cc70380070276 0xd6423e8e051c06 0x25fc4a3418186aa 0x19c40c0849c89bb) (w 0x11f426e87e90eea 0x6043fa84988303 0x6cc353418188fa 0x12744fd82cc89bb))) (q (q (w 0x1a1434384f3061e 0x1a9e201868c8d0b 0x1fd64ac89551ad5 0xdec0aa89731ac9) (w 0x21a25dec1370106 0x25cc4a44d6b8802 0x2c245d7497382a6 0x2c2631986390ce2)) (q (w 0x1642701c2ff05cd 0x38161318b399672 0x552703c37b0b1d 0xcb43464e09826e) (w 0x4c425f4e0b8bae 0x383e1bd84c09c1b 0x12b4663c125198d 0x4e415982ea9c23))))) (q (q (q (q (w 0x143458c84989c27 0x44a58cc961135e 0x44e0d986a90da2 0x34820e4c2430391) (w 0x4640b54d21823e 0x113440e4e158282 0x142c4104e178896 0x7bc10f4e19900a)) (q (w 0x114422688f09c37 0x4400d87a89c3b 0x15aa40dc81b002e 0x4ec0894df59bea) (w 0x185270fc1370272 0x1732710c26104ce 0x388e3088615048e 0x19c2712c9a51759))) (q (q (w 0x13c09e4e278642 0x134209ec2e905ce 0x1342714c05f00c6 0x33ba715c05500b2) (w 0x6400685450292 0x2ec65d886969c5b 0x38be32f85390d21 0x27aa3a9c7530711)) (q (w 0x38c60d985390a76 0x38ce234845d0021 0x155a71ac6430961 0x2f121f6c55907da) (w 0x6cc3924bc58366 0x1aa60d986a88e4b 0x1aaa004c1b30011 0x6cc46046ab8366)))) (q (q (q (w 0x1ade0d986b69183 0x1ad2357c1b30d5d 0x6cc38946b58366 0x1bbe0d986ee8e27) (w 0x1aca387c1b30e1d 0x6cc35f46b38366 0x8b60d9822c8d7f 0x27aa631c1b318c5)) (q (w 0x6cc64249eb8366 0xca60d98328990b 0x238a39cc1b30e71 0x6cc68048e38366) (w 0x1f4e0d987d29a03 0x1bd26d3c1b31b4d 0x1a6c48041b38366 0x1bfc0f646f5920a))) (q (q (w 0x1ad438946ff8d6a 0x38e60848ae89c6f 0x38ee47a844d1041 0x200271ecda707ad) (w 0x93c3134e3f991a 0x1aa4364424f84b6 0x1ad437b4087810e 0x8140118e41838e)) (q (w 0x14ec34b4e4395b2 0x391e2258bb09c8b 0x1a5a724c44b0c29 0x4dc4b94e4b8a6a) (w 0x4400b87a29c9b 0xf5a727c9190036 0xddc1dc4e518d6e 0x18dc2c84e538872)))))))))) (q (q (q (q (w 0x39563988a0d05d6 0x1a9a72bc5cf0c59 0x198c29246a78802 0x214a72cc6870d1a) (w 0x28ba72dc1090202 0x2caa5c9cb930c66 0xe842684b2b8376 0xa47204e5d99de)) (q (w 0x1cd272fc2c5058e 0x39861bd837d1b4e 0x398e1178239065d 0x39960f9839d0b41) (w 0x399e299852f0ec9 0x36a2734c2630be5 0xd547284da98636 0xd9c09084b29cd7))) (q (q (w 0x82c55187fa9cdb 0x17942d481e50d26 0x7745ce4e6f8cb2 0xaac09b82e8973b) (w 0x15ec434857c9ce3 0xf7e2df85bb07be 0x39ce2cf80630b39 0xe2273ac5bf0b7a)) (q (w 0x6021c4c7650ea2 0x2b320c0c6590a6a 0x19644b64e7783ca 0x16ec1b2857a9cf3) (w 0x82a477c8ef0b7e 0x39ee2df85bb1502 0x1d5a73ec6e702a9 0x27aa3abcd67090e)))) (w 0x18dc70345c78b8e 0x1cff 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,67),(4,1805979735667294212),(8,1053962173398220933),(11,1053962173398220935),(13,1053962173398220947),(14,80273342496796),(23,128450877253388956818538501),(24,6789194545579405975685),(28,66800826099900788803485832),(45,136901278630040),(67,178283314408939000453610389508),(85,1121523314164293729),(91,4746623651983288989274405549965447),(97,68010157747887788702957702),(111,126033542186047456325828627),(118,16980582625),(120,968373436022988947),(137,163423802254450952530827460612),(148,116560313385109),(149,99517144965267),(158,11438233373678686634002),(175,828761849185075333),(183,7416419872882147139734),(191,67103426629303556386209934),(192,4612122918174616887369),(198,29319587378408007435190284),(199,122060220809351),(200,1153060609606950973),(202,117112082899092),(203,7674638251220450508936),(205,557140422303465144792414044302),(207,1724945734069534770),(216,51509734935509093607014656500949893124),(217,421967749017640905964050751747907429482500),(218,4612122914324513988628),(219,26643054691),(227,1315075283132653572),(228,1315079681783144452),(230,779215655408902277),(237,810742502202318980),(246,10847144907794660253702),(251,72845455238512379174199438),(252,126455515504774),(255,1085485721992159433),(256,11438242360536372289558),(266,15790975927630359339028),(278,1806001728584532012),(287,124259109470341),(290,1711543788650594349),(295,1085498366040055973),(306,170427658133519),(309,15680227885003563122702),(316,139104932864184),(333,1022440824767094985),(349,102266662445202),(375,83571272818712),(386,15495814494059871223834),(387,13577312605488242360361),(388,8634089656273023344775),(389,4026941462),(390,9445746397715132317841),(395,1711436584052023325),(404,307041168527758110209454997532),(409,999894785526513806),(410,20737130544),(416,80273342496835),(420,26374619235),(421,887298196832829572),(422,896305396087570564),(423,950348591616016516),(424,124804368744580),(429,1459208065542299652),(430,1459212463857246212),(433,936861435924906117),(441,954875284611965060),(451,12027664488512367419431),(452,2150187984958800258232302042628102),(460,999917328669024391),(463,963883583378350214),(464,1035941177416278150),(465,1035945575865442438),(478,8228180212511533465736),(481,99136086640987943144554504),(491,15053020595190753755202),(493,923326993851793540),(495,15772319944),(496,932334193106534532),(498,986377388634980484),(499,119860593524899),(502,193520556818509),(508,126034501605920164077404172),(521,108211847831768195333365839),(524,1860048774350102601),(527,7933005284632488460420),(528,12654961887705280823366),(570,8855446076609772716231),(585,981902380739747986),(589,28413151353713249686683668),(592,3579051193655401619481),(610,136904231067761),(612,12950091770787864870978),(617,999917328870719511),(621,1531276106215890964),(622,22972247214609227875139588),(627,9187383865151929393300),(631,1139528917520589001),(635,563003285842878486),(659,138553499295956),(661,756673463116800040),(689,7416311777694326096007),(698,27112816739),(716,140754199847065),(717,175925887311889),(739,20771479616327491572077834781940203566),(740,1639378441600868396),(741,1639371844329504812),(742,37480722203628425615786028),(745,132506319233197),(751,8744680027829260558468),(752,1135039063399170220),(761,13503521126143398363182),(766,131957436235982),(767,131957436039342),(768,131407076245678),(797,8634116682269236732072),(810,1878051627853299732),(820,138555311210682),(825,12581242475300793319484),(834,5192923331761277002917761473871892),(844,115465624137407002751778886),(851,1153060606586691772),(852,1751936540138848260),(853,1769950938648330244),(854,3221536790),(855,1787965337157812228),(856,101716705206406),(857,1751958533056086060),(858,1823994134176776196),(859,1842008532686258180),(860,7748447747163028619411),(861,15385147558008749203476),(862,1531332181376016466),(863,1769972931565568044),(864,153934379556871),(865,391859901523345433),(866,3547445),(867,187468410421256),(869,3481873),(870,3547409),(871,15237560077027937501210),(874,3318037),(875,3350805),(876,95668787273862),(880,3449113),(882,3514649),(883,3547417),(884,3186971),(886,29319845686868234897358860),(887,1842030525603495980),(888,68723033915414),(890,9482747966750479745108),(892,3350821),(894,1711436586065731629),(895,252559716987521837668862312452),(897,13023869716791220813832),(898,163279154610184),(900,3547433),(901,14352044320389790793794),(902,14499618272979467206722),(903,1783483730447679532),(904,14794766178158820032578),(905,1819512527466643500),(906,120960709206164),(907,14942340130748496445506),(910,3407932),(911,11400650838089163833364),(914,2150190453584585897409895756611588),(915,2548009),(917,12544848943885543186514),(920,3547447),(921,756685010740740136),(922,27381252195),(923,3481897),(924,207993875794555023565875363844),(925,80273342496875),(931,3547457),(932,815235655193903188),(933,391858252255797268),(934,3285317),(936,3252551),(937,15053002574194771812358),(939,8486502191235465855176),(940,3023177),(941,1481734860644696132),(942,3514697),(944,900800198816596040),(945,1878068121400131634),(946,14610298737421724516418),(947,1945622115810689074),(948,954843394345042004),(949,1134987379439861884),(950,1080944183911415920),(951,963850593599782998),(952,2271892346101135253292025345753104),(955,34154847844943360432480276),(956,16711590041),(958,4612100396326377136148),(960,31433842382079911780335624),(962,3449175),(964,31435871731117794965897238),(966,1035908187637710950),(971,684627416702812184),(976,3514721),(977,1008886589873487968),(979,810728206269186100),(980,657604719426961424),(981,4169450589554852831249),(982,12081062043),(983,2941225),(985,3449191),(986,3481959),(994,16911933493),(1000,3481969),(1001,51177427936563469212387987540404125700),(1004,1860053722890649650),(1005,1085491219550249096),(1006,136354073264332),(1007,114362699284613),(1008,1085491218744549509),(1009,1139534415078768788),(1010,11843372695856515293204),(1011,562996686222655517),(1013,3579091736498750930966),(1014,25703104534),(1018,1860038328989302806),(1019,77380587593326034649776297),(1027,828761848581095571),(1030,20871757918),(1031,7859069664260307075112),(1037,981897982155816976),(1042,1441235452031270936),(1046,990910129817165977),(1047,1080990366486618164),(1058,1040449724912705683),(1063,12080619581),(1074,10921089541962360733732),(1076,954875284611965093),(1078,9445872508951267483824),(1080,66498779207020608142491780),(1087,51682885672982),(1088,4058752127208774156326),(1090,20871856238),(1092,1067469673342738564),(1096,118211593429015),(1108,118211594543254),(1120,262468981064678267941168398340),(1122,3394583752915957235732),(1123,120960709206217),(1124,3394583752915957219336),(1126,3394583752916225695752),(1127,14698602646),(1128,3579051193653321211912),(1129,13577312605488242302993),(1131,15384967400829514850324),(1133,10921224649951651635236),(1135,136349240836228),(1137,1787965337627713540),(1143,15772328008),(1182,12618036868861838114889),(1183,12618036870511105556559),(1184,16643498037),(1185,29058547750),(1186,2892057),(1187,25636610142),(1188,1540282755446382614),(1189,114860497212369227316109380),(1190,25636356179),(1191,905324690440110225),(1192,3468379737509561810952),(1193,1387155418501259289),(1194,3383639),(1195,2810185),(1196,3383607),(1197,2547993),(1198,29138736037908),(1199,46732801155094),(1200,3416445),(1201,4612172460519632535612),(1202,25636380763),(1203,131401304367238),(1204,130857387319462),(1205,153937466564628),(1206,210014909112423),(1207,1153060609606951132),(1208,1153060609002791125),(1209,3468379745755899019284),(1210,1265563178176757782),(1211,27716730902),(1212,23019110422),(1213,1540282755446104086),(1214,1531274456680013844),(1215,3383679),(1216,3137917),(1217,1013428127551529110),(1218,959382182841196677),(1219,37783101313563761341857872),(1220,11363464594523139842073),(1221,1387154318519672857),(1222,1067452076055724084),(1223,1067469668241768532),(1224,16711590057),(1225,1013411081497002120),(1226,990909030104211609),(1227,9445818456959444705440),(1228,1535780805086429254),(1229,6789163011584847675537),(1230,2793793),(1231,1013430876867526816),(1232,3579091739247999860758),(1233,549499634189058140),(1234,210562987049040),(1235,101716973527080),(1236,3449141),(1237,12654934865557425012774),(1238,2548021),(1239,3416405),(1240,2892117),(1241,139104396001476),(1242,1544788004811014224),(1243,1040455773166575782),(1244,176478126571600),(1245,176478126587984),(1246,2531388),(1247,1053969320827756712),(1248,3449173),(1249,123709488251030),(1250,14094852763866106617878),(1251,463924093772152873),(1252,109413085282471),(1253,2547760),(1254,101715093651496),(1255,122060220735623),(1256,3137857),(1257,2629943),(1258,2793753),(1259,3355836454),(1260,101715093553180),(1261,689132662241525788),(1262,14462634676551925514246),(1263,1387155418031357977),(1264,6198795141428650868776),(1265,3137905),(1266,3023207),(1267,1153060609002799292),(1268,226505905651792),(1269,262470492037476332793191841836),(1270,959370087072440467),(1271,176473294159880),(1272,2891824),(1273,53332622835760),(1274,112713432350856),(1275,3416373),(1276,9445872508950931939516),(1277,2793781),(1278,25692699239112873404039188),(1279,3136315825087020564500),(1280,31435871731117795167223830),(1281,3579082728199984545812),(1282,118211594494087),(1283,3514709),(1284,101166412488840),(1285,123709488152726),(1286,3383655),(1287,123314603042287727034376258),(1288,1139543212849635536),(1289,9335052421375286984858),(1290,1878051627853185044),(1291,1531270607113969684),(1292,270242367599198216),(1293,1720563080452825110),(1294,2547772),(1295,8389361724),(1296,3121461),(1297,1391681012522254396),(1298,1711436584387518493),(1299,10921224649951651635208),(1300,117112082866324),(1301,124258572869796),(1302,905307647808536721),(1303,562996686222671901),(1304,3514711),(1305,3468379744108309430294),(1306,15168282788),(1307,21476286524),(1308,7416419867933875028113),(1309,117112082432133),(1310,138555311251631),(1311,3579091739247999860806),(1312,68725986787357),(1313,25568886822),(1314,563000534983131174),(1315,124258841370820),(1316,8855455092055700259016),(1317,9187433413538822389784),(1318,32988906012708),(1319,20737048614),(1320,3375164),(1321,4026941478),(1322,10957834394281592782856),(1323,3449161),(1324,3121473),(1325,68727664812061),(1326,262470492037476336092465086468),(1327,2629929),(1328,27917778992),(1329,391859901523238932),(1330,67707742001203571661652110),(1331,122060220833942),(1332,124259109773476),(1333,83566977785880),(1334,1017933926403367090),(1335,2271904730338006202848682145497134),(1336,12544803873803939233812),(1337,31435650401713008532832264),(1338,1017930627264094341),(1339,1387154318989631508),(1340,169328817643540),(1341,209460992057364),(1342,60479649857616),(1343,10921215642752396894246),(1344,15839543333),(1345,175930249445405),(1346,3449143),(1347,3137879),(1348,1724930340168548422),(1349,563003286044188710),(1350,3137847),(1351,25703104550),(1352,67076517937190),(1353,900803498021822473),(1354,1261023840260128773),(1355,1711498158918287452),(1356,1080925488924532757),(1357,9298240005718211657924),(1358,76171182140342292813521032),(1359,684615869347373080),(1360,9335106447525834768546),(1361,3449129),(1362,515044718053547153251739172996),(1363,122060489285782),(1364,68725785722940),(1365,563017030140936221),(1366,4612235510914415722556),(1367,67103426624814250410000526),(1368,227052506890262),(1369,76171182126843590505758853),(1370,169328817643556),(1371,1878069772278399036),(1372,1540284404713799750),(1373,127006881923183),(1374,1481731012152557588),(1375,1540284404713824326),(1376,684600475916083224),(1377,562996688168976413),(1378,139103389196484),(1379,67076719624284),(1380,139103389196452),(1381,3440688),(1382,20804182054),(1383,1540278906014556182),(1384,1139534965237235890),(1385,12544222866021097578525),(1386,21475172369),(1387,1585320400987529245),(1388,11363577184513824161817),(1389,208915598639164),(1390,1585329197751713865),(1391,15839420612),(1392,53332622934076),(1393,12545182136590219640870),(1394,1017921280006226052),(1395,1540282755446382662),(1396,32988906012692),(1397,1585329197751697481),(1398,175929444237353),(1399,954831846989602900),(1400,21475762217),(1401,1080925486777049109),(1402,68727664902204),(1403,563017030878797872),(1404,8389042214),(1405,1135039063399170237),(1406,2695465),(1407,8389402653),(1408,115466436739913713867169852),(1409,194065480187912),(1410,98961750958101),(1411,193528073035868),(1412,37782326446705681365180436),(1413,68310359903299754909147156),(1414,114860497212360430753120276),(1415,950367285595668612),(1416,936859236566245509),(1417,13154230309),(1418,117111478493331),(1419,563000536660877337),(1420,15385147574503101579341),(1421,1261048030589820948),(1422,36875853429412795251048468),(1423,1261030437330010129),(1424,1017933926738911410),(1425,1008859096646098965),(1426,12544222866021097775172),(1427,277331515939624790701357154348),(1428,1531305793096949828),(1429,8634116660276118233255),(1430,99136086609449551411879944),(1431,270242367599198228),(1432,118211795779732),(1433,1657386792460812336),(1434,563003285439946777),(1435,7416419867933875028103),(1436,13209264933140643504166),(1437,1445724207111176252),(1438,1711436584052219964),(1439,15385147560759206117436),(1440,34156213156237184021954608),(1441,34156139369260889183748144),(1442,3210102802481169088534),(1443,3579051200253008257044),(1444,2531609),(1445,756683907134595081),(1446,3023129),(1447,3481929),(1448,2695449),(1449,15771082805),(1450,180871340654600),(1451,139103388934308),(1452,25636356147),(1453,1008875042450874421),(1454,27716730918),(1455,436896997980028950),(1456,900799097895395409),(1457,34155733401264832295149588),(1458,154487894016080),(1459,3579082725447514095624),(1460,16980582641),(1461,1139547608345083976),(1462,2629913),(1463,3394583760612538630164),(1464,1134975282328608853),(1465,20892398829576),(1466,117653516034101),(1467,37783433282889047305846804),(1468,26389956968468),(1469,810701265482457140),(1470,122060220784775),(1471,391859901523271705),(1472,1261048029516038149),(1473,1261048031395127301),(1474,180871340670984),(1475,188567922065416),(1476,117112081981461),(1477,12987016795678822875185),(1478,1589824000614875206),(1479,120960574455941),(1480,117111948648584),(1481,562997787881807901),(1482,120960574963913),(1483,963862685744357416),(1484,89464347903039054343880729),(1485,8389361693),(1486,1071983720074371111),(1487,89464679944432381115809817),(1488,16711491737),(1489,124825649627337670324174870),(1490,12544348967910376710169),(1491,9445872477612233072813),(1492,4612077878328240087065),(1493,7674633757517434462344),(1494,1720442135448969310),(1495,12544348966810663755796),(1496,4169459613798282952752),(1497,3137895),(1498,136905372737720),(1499,15503769766),(1500,1013428127752904902),(1501,123709756727494),(1502,31133049957880831081127956),(1503,34155954825250710810312726),(1504,4612068869479717904409),(1505,131957435981998),(1506,33551491928950896100589612),(1507,7261949420530040974526888299511846),(1508,968371786755506323),(1509,279807698323500495343442067494),(1510,15200626083974682902576),(1511,6789217068524942598277),(1512,13208422760010325221446),(1513,9445872500153832251552),(1514,1153045214095081632),(1515,238051851206697),(1516,136904700715105),(1517,886468435123296013548869959702),(1518,127008760520775),(1519,1153060609606951100),(1520,1080990368634101844),(1521,12544902944752088555602),(1522,127008760733831),(1523,855771900198109279),(1524,959382182505652377),(1525,1022420481855627428),(1526,1022418282630906004),(1527,968391031027835033),(1528,21542846558),(1529,508963389050421296),(1530,34155954825245761330159633),(1531,1040445876621869191),(1532,257517220870620737397615394824),(1533,131951059410985),(1534,1080995314088083621),(1535,8855121781692070961176),(1536,1720497661390233703),(1537,132506319429833),(1538,12544348966810663952413),(1539,15973802182),(1540,959382179284066437),(1541,25636610158),(1542,138553900974141),(1543,138551887462461),(1544,9445872506202152796324),(1545,31060567259791251540050830394205915729809016954901),(1546,68725987065948),(1547,6510305365),(1548,20803928083),(1549,20803952659),(1550,193520556793885),(1551,193520556793941),(1552,436900847076155412),(1553,20804427798),(1554,1153060607593251003),(1555,108313439215748),(1556,13208337187768711561257),(1557,9187519004481194483847),(1558,7674777890300112208007),(1559,1139527817807634633),(1560,990909030104211589),(1561,136354408882380),(1562,1117010919182401686),(1563,14942159953224739758086),(1564,210027525054511),(1565,1441220607818833937),(1566,13577871053491706593360),(1567,1585329197751640141),(1568,1261048030589820950),(1569,1139543211977179324),(1570,1585335794821406800),(1571,208924121587772),(1572,208915598762076),(1573,118211393142934),(1574,208915598639163),(1575,136353871487108),(1576,210014908588079),(1577,936859236566376601),(1578,1040453574143418569),(1579,1139542110049312935),(1580,13208337187766832357414),(1581,1261054627659587589),(1582,1139534415078768836),(1583,980480551227314684194674253890),(1584,25636462686),(1585,7748142940296344128765738736795692),(1586,130857387614409),(1587,2621629),(1588,99135754491495030974652441),(1589,1720568579890094159),(1590,108312969494662),(1591,89464347758918367367462917),(1592,940944446718709459338985570348),(1593,1040449725718405270),(1594,76170185763930494244798588),(1595,31433842382078812268691464),(1596,118207567093831),(1597,25636487227),(1598,1013411081497002132),(1599,579421832775745762476176982148),(1600,15053047628335000698926),(1601,21475860539),(1602,1819512527466668073),(1603,981902380337037398),(1604,468400752277372936),(1605,16644022333),(1606,3547196),(1607,1531274456948449348),(1608,32987026735124),(1609,176473294143496),(1610,23690330206),(1611,7382745136),(1612,1139540462862303419),(1613,27716960350),(1614,10920940922624901677064),(1615,1139548711078707404),(1616,1117025213370474697),(1617,138553499295951),(1618,1153060609002537147),(1619,26389956952072),(1620,12101951378659562012680),(1621,8634058124478226407589),(1622,2941239),(1623,14942340134597927993410),(1624,14610298741271156064322),(1625,436900846605934617),(1626,1878047779361161236),(1627,1117003217700716560),(1628,25637544030),(1629,1585335794821480477),(1630,154487894032464),(1631,8523395679381877997718),(1632,959366236432547868),(1633,1878068121400131637),(1634,810740302977540228),(1635,7859209291242790887558),(1636,67798091991572551582523688412303081520),(1637,968391031363379333),(1638,68727060791341),(1639,118211594543302),(1640,118211594543305),(1641,237501021913168),(1642,626461136084909589234153734276),(1643,1040455772025454726),(1644,2302000),(1645,968389381893922896),(1646,114362699792517),(1647,12544348973408069525524),(1648,6308626454),(1649,959382182505652371),(1650,468430989316923400),(1651,1589821251701587988),(1652,3579091739247865643028),(1653,16712081633),(1654,138555311235258),(1655,8523395679379461947524),(1656,210015110414430),(1657,1135044011402985656),(1658,131957436063918),(1659,10330541512984105263126),(1660,21475860533),(1661,122060220809287),(1662,792726454291169289),(1663,170431214927919),(1664,421967749342159459622477478531062644752388),(1665,1711436586065690677),(1666,4746640984655217755168260771561623),(1667,1153045213558153376),(1668,1035950524204638342),(1669,7416419879479216906373),(1670,9335178533710866424028),(1671,1139534415078654100),(1672,4169428083102863474761),(1673,68727060586549),(1674,1261055730124234777),(1675,123709488251033),(1676,20804182038),(1677,132504910069924),(1678,1540298698834763798),(1679,563003286043926557),(1680,6789217058628868120709),(1681,7342560826347343609896),(1682,63778253305456582278062212),(1683,4169450606599229636625),(1684,69521167673658758919274630),(1685,8486470663288422318214),(1686,1035946125218201747),(1687,828750302635163783),(1688,101165338599559),(1689,13208377720165357969481),(1690,210014305050718),(1691,118210989973599),(1692,7932928701997742358663),(1693,828750302635262087),(1694,4538335942979625869334),(1695,882806694182420628),(1696,1121527164602957921),(1697,15839584420),(1698,15839584452),(1699,15385624957713340080188),(1700,15503507527),(1701,118211795796118),(1702,120960574890132),(1703,7859128219301800099880),(1704,139104932995256),(1705,136905171460193),(1706,10810269458237556883522),(1707,14130714927699797540944),(1708,120960709206212),(1709,15200585535083281694728),(1710,1860034480363323414),(1711,34155954825252360077754390),(1712,3579091739248268337174),(1713,1585320401322975249),(1714,1540278906820018201),(1715,122060220833927),(1716,137454457340082),(1717,995412079304810661),(1718,2213848007115133886486),(1719,3579051193653321211926),(1720,120960574963845),(1721,68725181480989),(1722,124258304163973),(1723,8389304349),(1724,139104396001444),(1725,7268863942938726662278),(1726,981901280825409620),(1727,1153060607123661005),(1728,131957436039345),(1729,12544222866020157857817),(1730,846779546632364201),(1731,25692699239116721896177684),(1732,188572754436118),(1733,8818579612809165349060),(1734,1860039978257104966),(1735,186922681524277),(1736,9445818456959444811977),(1737,1013431976714698897),(1738,76473450434700800018350225),(1739,15053034108739421585474),(1740,887308094182588581),(1741,1071983720075485385),(1742,140754199945369),(1743,1013431976714305617),(1744,1062973769558425768),(1745,9335174030110164943016),(1746,563010433071169621),(1747,15089819494550180372486),(1748,1387155418031472669),(1749,981897982155882520),(1750,1139534415481462938),(1751,1062973769558466741),(1752,1040449724913057928),(1753,1013427027905642644),(1754,9187325324955051303045),(1755,508960090045980742),(1756,29058629680),(1757,8301863588419735830663),(1758,227055460081689),(1759,102266997989525),(1760,210015110307927),(1761,1040442027995627655),(1762,1013428127148482695),(1763,6789122479188067025031),(1764,2793783),(1765,235846922043400),(1766,22541666254865),(1767,9224385467731911786650),(1768,117111478452371),(1769,15503753380),(1770,1261030437329993745),(1771,139104396042404),(1772,950360688592978068),(1773,117111948648646),(1774,1076477972109123718),(1775,9150490364358582894632),(1776,29140413816852),(1777,139103388999853),(1778,118211795820692),(1779,117112149975204),(1780,1139534964297474181),(1781,69823804974946436332699782),(1782,990909030104375444),(1783,1067465825119142024),(1784,1139548160853287132),(1785,7416352313939464470676),(1786,1153045214430617760),(1787,1878054926790836274),(1788,115465403821309382422569039),(1789,1391662868097286164),(1790,237502900961340),(1791,1139534415213011092),(1792,123314344747336099095494722),(1793,170428396429350),(1794,108210298305266000442286118),(1795,108202919607636519910301769),(1796,1261055726097432584),(1797,9445872508950931742893),(1798,12617996332616565071891),(1799,12618036865013211799574),(1800,66498779337645340180627590),(1801,170430141087763),(1802,7932928713543084351635),(1803,1080943081916342345),(1804,1134986277444886544),(1805,55617081744409742328004743),(1806,1080973868241920017),(1807,26296571781038489540403204),(1808,13577312602188096593959),(1809,61147003104704681136571173945312116802),(1810,4501514517374382620752),(1811,1711436586065559597),(1812,122060220457095),(1813,122060220211335),(1814,127008694263955),(1815,210014103625815),(1816,262472003526792244406432153644),(1817,8634089656273022886021),(1818,1022438075987951764),(1819,262463237744553761983627837444),(1820,382838957232504857),(1821,9298059812248247607377),(1822,2150158272886700134584118252052486),(1823,3137596),(1824,19948899517284195091136516),(1825,419242000432821672316582341869828734787590),(1826,210014103593039),(1827,34156213156237184156114992),(1828,111225344864159682557190192),(1829,210014103674967),(1830,423386199433093140),(1831,1008926177124515936),(1832,262470492037476332790507159556),(1833,99135754568063921825587268),(1834,130881457479341632779501590),(1835,1153060609002700976),(1836,77380587570810235804811452),(1837,116551789518869),(1838,549710364806472495737670254724),(1839,6247145584145743035067464222392326),(1840,245138425051357206955090681877),(1841,12685050031),(1842,1040455773166313607),(1843,119687567288493311217205314),(1844,13503521126143398363185),(1845,17614096571487847391846150224063021060),(1846,990909029500002437),(1847,4612194981813351161892),(1848,170430141210649),(1849,130857387704455),(1850,15772475527),(1851,170431214952489),(1852,210015110439015),(1853,10921530894726312828966),(1854,1950072384023330824),(1855,108202919607636519171989555)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2588912,get4 s2588912 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2588912 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xee242ec10110b9 0xdd42d14e8186f6 0x3a1609b84c29d07 0x35923a9c6b70ea5) (w 0x393a743c2eb0c72 0x36642bd4e899a82 0x16ec11a8d998afa 0x4e425f42358b7e)) (q (w 0x18402e8aae9d17 0x121c68b4aaf8026 0x12640158e1e9d1b 0x14d409b8ce09d1f) (w 0x14d46c484c299c3 0x308e6118d649d23 0x35c2749c48718b9 0x1bba74ac51f090e))) (q (q (w 0x24f274bc3110632 0x3a664aa897f129a 0x32c274dc33105b5 0x20c6444e9d8d5e) (w 0xc5419089ea9d3f 0x277635589dc9d43 0x2f6a5e3c37b178d 0xb9a5edc3850276)) (q (w 0x1cc45068c5998b2 0x3a9604182109d47 0x2f1e4aa8a0d178d 0x3a9e2df85bb0af9) (w 0x16f42cf8e750db1 0x39ea11dc5bf0476 0xa3419e87411546 0x8d273ac1e50b52)))) (q (q (q (w 0x39ee32882f705ea 0x1e643178a0d1c0d 0x112c2d385591c4a 0x1a5a754c5350bca) (w 0x4dc6c4897b0fda 0x3aa44774eab8a6a 0x16fc2de8d411246 0x1a7448c869b125a)) (q (w 0xb3c75348ef8c96 0x23bc48684870c92 0x3ab632885bf0b82 0x2d4c154885d15d1) (w 0x121c3248e7b107a 0x243475688b70b82 0x3aaa42ec5bf11de 0x16f46a089230bca))) (q (q (w 0x20f434d892d0b7e 0x192c34e89191cf6 0xbcc73a889e91df 0x3504491869b125a) (w 0x16fc2de869d1232 0x5625a9c64b0ca2 0x1b1419e8e439c86 0x12743bf87470dce)) (q (w 0x308429684cd08f6 0xc3c18c868b09e6 0x2ba4096812f0266 0x22dc08482ab12be) (w 0x23542dd85c116a6 0x39ec41e885d11fe 0x2434325869d1232 0x36c72f485d91de))))) (q (q (q (q (w 0xaac73b82c705d2 0xc7456686fd03d6 0x200436287310cb2 0x1bf673c87f912c2) (w 0x3a444bd858d1521 0x4dc75585351b12 0x27a622589e891df 0xf7c6368d371515)) (q (w 0x2434243848f11fe 0x227c32488ef03ca 0x20f42e082f3059e 0x24d432c86511cf6) (w 0x16f46a0892310ba 0x3a9c2dd85bf0af6 0x16ee1558a4c87bf 0x7041ef88b7063a))) (q (q (w 0xf7e42e89351d4e 0x39ba2e0c6fd1245 0x8ec44f8923051a 0x194442e893505e6) (w 0xf7c48c86a1125a 0x8ee75381c10c96 0x8d4109859f0b81 0x24b4753823b116e)) (q (w 0x19441ef89190d42 0x16f4325885d126a 0x154a11ac8d50b7e 0x381a11dc44b0a6a) (w 0x14a425543df93ca 0x16fe15482e68b7b 0x1fb22e0c6c10d69 0x1fb64a3897912f6)))) (q (q (q (w 0x2a245d6483d826e 0x18d43d98e0690bb 0x17945d6885d0ff6 0x297c108485d86f6) (w 0x2c0c575489f867e 0x39e44e88336916f 0x23fe02e83a091ab 0x3a12486c03f03b5)) (q (w 0x4bc0a949198a6a 0x24b615882e69247 0x24d629b85ef0d21 0x164a4bcc6b30f7d) (w 0x14ec3b247258e4a 0x11bc2b4497b8a72 0x2a2e3778a0e93cb 0x2c0e38781e30d5d))) (q (q (w 0x2d4e09881350d6d 0x2eb2737c061073d 0xa2419b4e758cb2 0x14042ad4e7b8642) (w 0x1340258e869d0b 0x1afc37d4e87826e 0x2f444b64ea783da 0x2c62756c5e517a3)) (q (w 0x7741764eaf88fa 0x3ace31785909d63 0x2f6a75ac13b0d5d 0x30fc4f54bdb83d6) (w 0x2b340fe82c49d6f 0x1d1c39886c5066e 0x4f400486da9d73 0x4f601b83728013)))))) (q (q (q (q (q (w 0x24c236dc05d0339 0x104430a4235846a 0x105c67844118836 0x1452498c53b097a) (w 0x832388c7110f22 0x7241074cf180a6 0xeac52e41c9841a 0x13040aa8415004a)) (q (w 0x127c1f9894909b6 0x212275dc47d093a 0x3abc1eb4ebd8206 0x3afe29c853b0cb2) (w 0x3b061ac83771ca1 0x3942761c3030fb1 0x3b1608684fd0a1e 0xf5a637c02118dd))) (q (q (w 0xc641664ec786aa 0x197c1eb4ec98386 0x105e34b8695082e 0x3b04730865f0fb1) (w 0x398607e847d06aa 0x1a5a765c10f1045 0x70c0d84ecd8bda 0x43c42b4ecf8556)) (q (w 0x3b4e35b87349da3 0xd6a76ac0b500c9 0x1e44385874d06ee 0xd6e1f985150f1e) (w 0x1d9228ac5750fb1 0x160a3a6c50d09f6 0xfcc26e478f8b9e 0x12623c8c49d093e)))) (q (q (q (w 0xdf47604ec79d8e 0x43c4314ec186aa 0x33c60268cf09daf 0x130402780490419) (w 0xec662404999e2 0x33161fa85cc8077 0xc960e183250599 0x33c61be8071077d)) (q (w 0x145276cc1e50b29 0x15ea28ac68f0bca 0x3ec762468f8c7a 0x306609c8c189d8b) (w 0x185a76dc5dd03b5 0x62419c4edd851a 0x22cc4c68d449dbf 0x90611a82409dc3))) (q (q (w 0x2aca05bc235016d 0x8d454d4ab3846a 0x2a8611a8aa09537 0x5a008c2350021) (w 0x8d400d4017846a 0x341611a8d048037 0x18ea63fc23518fd 0x8d44df463b846a)) (q (w 0xc2611a8308937f 0x32aa719c2351c65 0x8d45954cab846a 0x2cae15887d8846b) (w 0x2caa761c2b11d85 0x443d34b2b8cba 0x3b9600d876a9dc7 0x118422a83090022))))) (q (q (q (q (w 0x1e5611687949dcf 0x4400d80170f19 0x20dc08188569dd3 0x2c14765882a9dd7) (w 0x6c00b8ee29ddb 0x3bbe087885e9dc7 0x3bc6008801b0e65 0x2fc0bfc17f0345)) (q (w 0xc7433a40bf8286 0x3bd602684c09de7 0xb1269fc1d31a7d 0x2844084ef78c66) (w 0x4400b8ee49df3 0x397c12183369dcb 0xc643894243858a 0xc8c4244e5f8622))) (q (q (w 0x20dc08488b09df7 0x3bde77b86709dfb 0x22e277fc37d0981 0x3bfa780c83f0212) (w 0x6a442b4eff8276 0x20160d388049e07 0x212a782c1d31ba5 0x2dec4584f078a22)) (q (w 0xa5c14e82409e13 0x3c3614481c69e17 0x192787c02d0f21 0x7205ec1ef017a) (w 0x3c46008801b002e 0x28404d812b0f51 0x3c3c1644f13811e 0x4247654f0f893e)))) (q (q (q (w 0x176c2ee80b09d97 0x5c77840b1808a 0xb418c8e409de3 0x2d4c20783d69c83) (w 0x41c2ac8c1f07da 0x1e9a207c3450a6a 0x1adc7634b5381c2 0x23c6e34ec59d8a)) (q (w 0x43407d8ec49b8f 0x99e13381ec9d8b 0x1ada735c3591cd5 0x2972763c0f7020e) (w 0x17b43494a5d8686 0x381c317896c9e2b 0x3c5e0f982249c0f 0x37da4c9c0a71325))) (q (q (w 0x10dc7114df78e6a 0x1a7c22d856c9e33 0x3c6e62883368adb 0x1a3a78ec5ed0c25) (w 0x1a5a347c96f0b9e 0x37da133cacd04ce 0x37de1ac8e6b0d6e 0x301428883270ce5)) (q (w 0x37ae6f585a08ce7 0x210278fcbc30b3d 0x12f2790c8610206 0x28c43d08949081e) (w 0xfcc388440f88fa 0x2b5c2828ce68e23 0x22ea791c47d19cf 0x73c5ab4f258ca2))))))) (q (q (q (q (q (q (w 0x3ca60a188de9e4f 0x17dc2cf4f2b827e 0x9d413981a29e5b 0x117423487dc84e7) (w 0x3cbe4ea896a84eb 0x156a798c47d093e 0x33de09b8d6519ee 0x3caa4d5c9ab1ac9)) (q (w 0x23cc42081a91a16 0x21047978bae9e67 0x2ebe430847d1e42 0x2e43ee8aa113f1) (w 0x11cc0fb85470a82 0x7de4438d950d3e 0x33c01884690165 0x2e414a81f101aa))) (q (q (w 0x264a018caa1065a 0x1f72239c8f31e66 0x151c2b649938a8e 0x3bfc762849e8adb) (w 0x1cfc4aa8419135e 0x365619d847d0e7a 0x31c4f5826911a5 0x1dec36684190fa2)) (q (w 0x62c24f877f0eea 0x36540c4831f0626 0x143c23e844f0522 0x386c46f40c789fa) (w 0x59c08c811f05b2 0x30e0bd80c284d3 0x237c061886d0fb9 0xa5c134809b011e)))) (q (q (q (w 0x1a7c0d488871542 0x17543ee417b9276 0x5ec344868d0cc6 0x6a449d869f0ada) (w 0x9a60a7847282f7 0x6a449d81f702f5 0x21047908b6e82f7 0x14d46c4894883ef)) (q (w 0xc3c7908c90889f 0xa4440f44739082 0x3c4c14a821e90db 0x3aea10fc1d3103e) (w 0x1cbc4d786e51462 0x14e476242958e52 0xcc412e857c9b2b 0x74c16f8bed056a))) (q (q (w 0x26c46f43318cd6 0xb8a6e3cdc702ce 0x8a2198c1d30662 0x1dfc0478747146e) (w 0xcc408f8be311be 0x74c09588610646 0x356a198cbaf08fa 0x249a51bc41906ee)) (q (w 0x87c01881dd1abe 0x6a44438aa1103e 0x2c42c0403184d2 0xc406280c706a6) (w 0x9a46e38f2b0136 0xb8c09588610352 0x19046f8893717da 0x2c627981d305be))))) (q (q (q (q (w 0x24dc3da87ff1d59 0xdec0bd87871462 0x249c1348f2b1c1e 0x47c46f808f1e2e) (w 0x74c23e84f30162 0x1272058c12b1276 0x26bc4a48eff1b2a 0x1cf439f89550832)) (q (w 0x26c01882910676 0x6a41348dc71e56 0xc3c095886108fa 0x2fb46bc893705c6) (w 0x383c493403183a6 0x23c4aa8f1704d2 0x47c24e88df0eea 0x11f4058803101e6))) (q (q (w 0x1c095893b03a6 0xba415482da8063 0x3c84420829508e6 0xc60e980070062) (w 0x218428285351341 0x141443040b188fa 0xc4058891c818f 0x47c6dd88de8063)) (q (w 0x2c609581a91b8e 0x1e6c2c089af0d79 0x1144693855b0b86 0x266c6bc881f126e) (w 0x74c430850517da 0x87e5ab824082f7 0x164c55085731b0a 0x12ec11281dd03de)))) (q (q (q (w 0x1e6c78b8557124e 0x1dd44d7808f141a 0x3cc08f849d11be 0x4ac443847d02f6) (w 0x4b4058891d0a0a 0x4dc42081d310c2 0xc6198893b0062 0x2a846c28beb043d)) (q (w 0x2c6112822904da 0xf2a0bdc1d3014e 0xdd410fc7a5160e 0x602134c6e706a6) (w 0x100c2f041818a06 0x399a198c57f0afa 0x1d1c3eb433b8d5e 0x266e2f1859e8d7b))) (q (q (w 0x8ea4d8c9b10475 0x216448a89250a0a 0x2e365c6823a960f 0x2c60e98a090161) (w 0x1a4c03c85ed0dfd 0x25544bf81551dfe 0x4dc3bf87750dce 0x2f8e73e878a9413)) (q (w 0x2822693c1031e61 0x306c17482ed0c66 0x28263bf8731026e 0x15fc2be80411111) (w 0xc632880309113 0x1e226adccd912d5 0x1a4a6c2c38503d6 0x386e1748dc78c66)))))) (q (q (q (q (q (w 0x3a1c0ab4e7d92fe 0x10f41c087ea9d0f 0x7a42c847eb8a66 0x17142e34f138bd2) (w 0xbbe17788428b8f 0xcf2018c0311e49 0x178c61e4f178d7a 0x212a61ecd531a8a)) (q (w 0x113a792c7a115ae 0x18436d4f33826e 0x3bfc0378b868db7 0x3cc47608a62970f) (w 0x3cd62d189269e63 0xc3c17080f31c99 0x1d1c17482a90672 0x4dc4a4878b0e62))) (q (q (w 0x3ce666c81569e6f 0x2eba79dc07f0522 0x1e6c67b4baf85e6 0x1dd44d786e712aa) (w 0x2e1c7354cf78efe 0x26842998cf70932 0x3cc25c3c13708fa 0x33de09b82951836)) (q (w 0xcf2798c4d71082 0x1bbc49b8f3d850a 0xc4c18f8c430e8a 0x11cc20a83d70dca) (w 0x2dfc28781531922 0x210409b84d710c2 0x13cc49d891d1e42 0x178c741892688e7)))) (q (q (q (w 0x3cdc23981f69887 0x74c420813708fa 0x14bc07b8b8688e7 0x210409b847d1342) (w 0x1b9c1d38cd2970f 0x2e1c0a98a63118a 0x2e1e4208137018e 0x54c53182691189)) (q (w 0x2e1c47980c71e42 0x210409b8baf08e6 0xc44e6800705e6 0x19c5b9426983f6) (w 0x2e1e1b98a9a88e7 0x3c1c5d7c0ed1179 0x324613488bb1162 0x4dc23e8b0516dd))) (q (q (w 0xc40fd89cd1056 0x9a45bd8c9104d2 0x2c147768b6e960b 0x2734415813708fa) (w 0xc613481fb0062 0x28c43da87ff0d31 0x14ec2f784bd0f0e 0x23c1a842698702)) (q (w 0x4ac0588d790136 0xd842c1412b83a6 0xbc409546998ba2 0x2c1626f85248257) (w 0x1cc43da8e7f05d1 0x3246707878b0f0e 0xddc4a38a8715cd 0x4fc3b64a878a76))))) (q (q (q (q (w 0x39fe1428f1c99a7 0x38c44f583830979 0xb1c1568e7f0fa6 0x1f4e03781548707) (w 0x20fc4a989ad1ce1 0xf5421183a29d07 0xa547384f0787a2 0xda42c14f1d826e)) (q (w 0x14ec7354f3783aa 0x1d1c36282429e7f 0x3d064d487ce8487 0xb1c2ba8bdb1b4d) (w 0x3abc3da8a310e2e 0x14e44fb8ebf0ec6 0x1ca4396872f0a76 0x11f432c82e910fe))) (q (q (w 0x3aea2bac2ab063a 0x1c8c4aa86e5140e 0x28bc43047638e36 0x2f6e018893b0556) (w 0x8c46b86df02a9 0x15d275dce51005a 0x1cd43b34575800e 0x1bf409d82431b4e)) (q (w 0xc7423e80fd0556 0x2c0239ac659000e 0x27dc3f988010e7e 0x4ec09c82c70486) (w 0x1cd432c831d0556 0x7ec5d08e830aea 0x1a840038031063a 0x42478e457597b6)))) (q (q (q (w 0x15d44708ba11086 0x21822bac03117b6 0x14d45544735821e 0x3a0e0878f229603) (w 0x2b4c4fdc9fb1b51 0x2d6c0184ebf8556 0x9b40fc4b5b8aea 0x3d0e11482251e3b)) (q (w 0x208a7a2c2550bc1 0x2cd45d08f479d7e 0x2f6c018847d16b6 0x247c75f886296b7) (w 0x2d6c23e80310aea 0x36a45108ef28aeb 0x17ac4f54b5b8a22 0x25e64bc85ca9e93))) (q (q (w 0x139e0b384e71df1 0x10823a9c5eb0ea5 0x21741bd893d0c5e 0x156a210c5e50a6a) (w 0x27ec6024ef988a2 0x2182602c2ab13f7 0x3d3623e8f4b9d7e 0x119c2b84f4f8062)) (q (w 0x324e64983389ea3 0x2f6a7a9cc051045 0x257a2bac5750c96 0x6ec1104bdb826e) (w 0x28bc4114f558372 0xe141c08e509eaf 0x2aee1ba8aba9eb3 0xefa55ecabd0785)))))))) (q (q (q (q (q (q (q (w 0x1cc45a781b10046 0x1dfc3bd83190622 0xaac4ff849f1b0e 0x14e432f885c9eb7) (w 0x4ec09c8f5b1cd6 0xdec2f282691922 0x1bec1334f5b88fa 0x1c6c355895912fe)) (q (w 0xaac4ff82c906b2 0x3d766d4886093ff 0x3c3e4fb89af1e1d 0x1bca7afc2910679) (w 0x71c27a81750dd2 0x4e406f83190622 0xb1c164849d0006 0xaac4fb89af1e1e))) (q (q (w 0x352001c47d1d7e 0x1f4471040bb8176 0x2b3413386ff0ffa 0x127206fc6ab0df6) (w 0x306477f8e6b09fa 0x25644aa8419140e 0x36a46c3871b0e46 0x24dc430810f0636)) (q (w 0x15d423e891d0d3e 0x23cc01882ab11ba 0xb2418c81c682eb 0x3d2c0ba4267858e) (w 0xd6a0bac03108fa 0x127c24e84c1005a 0x26bc5188da90592 0xba4394872f13ee)))) (q (q (q (w 0x361a1adc2ab08fa 0x1ba615586ab9282 0xcdc30b83191989 0x10dc237881f0522) (w 0x1f34374835307aa 0x4ec09c8f0f0e7e 0x14ec29c873506b6 0x23742ba866b08fa)) (q (w 0x29c1d280310556 0x77462146e9923a 0x2b345738d350d2e 0x3c3c39487830ff2) (w 0x21fc09d81390e6a 0x247434f89370dd2 0xaac46e857508fa 0x21040ba83a50062))) (q (q (w 0x5d623e80311e96 0x126455f8501082d 0x1cc44d78a311002 0x105e23e87290e5e) (w 0x1ba622889bb1ebd 0x1b7c3c18ef502a9 0x143c75d4c43826a 0x36a40fb82cd055e)) (q (w 0x4240a788dd0636 0x127c388849c83ef 0x1d8c0fb8860998b 0x5d408488dd08fa) (w 0x7de29c853b0062 0x4241638e4115b1 0x5d409b81f69c43 0xb347868b2e83ef))))) (q (q (q (q (w 0x1c441eb831b0df2 0x26bc24f849d07e6 0x409a8c430ec6 0x24dc29d853903ee) (w 0x7ec23e891d0d3e 0x15d408488dd0cd6 0x7de29a803102ea 0x1be609b810912e5)) (q (w 0x5d60ba81f70062 0x7de28c85210fb9 0x15ac68385190fb9 0x2d12388c8f317a6) (w 0x23ca3b1c1eb070a 0x1f724b9c91d17a6 0x37a5e9cd070a82 0x283c2f58e45151a))) (q (q (w 0xc40fd84f51c02 0x1cd40184c438d6e 0xd6e29c835a9a0f 0x237433580311a0e) (w 0x119c64f4e418aea 0x1c422b6c56d1be2 0x1c4648e88410352 0x1c8c50384db1e7d)) (q (w 0xd6435a86f704ce 0x4e468386ab0e22 0x14b472082ab0276 0x237401881fb08fa) (w 0x35e2133c57502ea 0x1aae6f884db8c7a 0x3d725f9c29117e5 0xaac4a4878b0d8a)))) (q (q (q (w 0x18b43328f0a993f 0x221c2e7856d1be2 0x1c444b98bd28adb 0x247442081a911e6) (w 0x25ce1a98d868e23 0x15dc0e0831b0afe 0x3d6c49389ff10c2 0x11f42b689371a0e)) (q (w 0x4ec15588dd03f6 0x327c38881a90272 0xc41338841123a 0x36a20bac57502ea) (w 0x13cc430810f1bf6 0x11f4155817504cf 0x19146bc41758062 0x5d67a7817497a7))) (q (q (w 0xaac6d48b491a29 0x5d4683c861193f 0x3b4401841758062 0x34560ba85750d3a) (w 0xaac68a8de110ad 0x5d42ba869d0062 0x217a6f0c5351a2b 0x3a0c42f4dfb8d36)) (q (w 0x1e2c3988d189c83 0x39160188de11292 0x34547418dfb0ae9 0x105a2bac1750062) (w 0x28dc06f87291bee 0xaac23e844b0842 0x1aa436480851b4e 0x391409d80070272)))))) (q (q (q (q (q (w 0x7ec68a8de10dd2 0x3cc27380310222 0x20140ba82f7025a 0x3a0c6f085750dd2) (w 0x21672280311a2a 0xc4401187310361 0x361c55e877f0632 0x10844ff82ab093e)) (q (w 0x378409c85751a2a 0x1c722813b010a 0x6c623e81fb0062 0x37c62186550e51) (w 0x112c21081b106b2 0x378468a81fb08fa 0x391409c813b000e 0x21604285750062))) (q (q (w 0x214206fcbc31aa5 0x1ba4402816f010a 0x37840ba82f70aea 0x34547418e45025a) (w 0x3a0c41140858062 0x21604280311a2a 0x3c3c6a987f91971 0x1be404241b1800e)) (q (w 0x3b4a018c0311bc2 0x2166c38b1d06b2 0xc60ba80310c95 0x8e4331832f0d11) (w 0x37ac1cd8bc3002e 0x176c1098bb70b3e 0x13cc6a2857f0bba 0x12d424f849d06a6)))) (q (q (q (w 0x139e2bb864d08fa 0xdca2bac1c114e1 0x374c5648deb0016 0x3b3a326c1c103ba) (w 0x4ec3b14655838a 0x1d8e13c88988d93 0x197c4aa8ec11571 0xb1c6c380850e36)) (q (w 0x3b0c32a49ff88fa 0x3b4c3bf87750e62 0x1b1416382c9038a 0xcca51bc2ab0efe) (w 0x29c62fd84310866 0x9ec13e8a65176d 0x1d4a532c5ff04ee 0x26c424e405180a2))) (q (q (w 0x108445c475388fa 0x2992210c8b31162 0x377466b49b194e2 0x2af613b8bb694cb) (w 0x2522621c7d11c91 0x7745db4be397c6 0x12f410683751973 0x1c6c39089550e6e)) (q (w 0x37761a18e6a9a2b 0x255e1df895715cd 0x378609d81e31465 0x37ee2bd8edb0afd) (w 0x39161b481d90afd 0x374a75dc05f0b41 0x1caa761c36903aa 0x279c5ef84f30c7a))))) (q (q (q (q (w 0x3c7c2d0472b8b9e 0x1dfc72a87749d9f 0x11b472b4e55893a 0x4400b87609caf) (w 0x169c4934ed18036 0x2b161b08ac49da7 0x363276dc5d50c59 0x17d46cd4d8d86ea)) (q (w 0x3bd62fc86229b37 0x2d620b3c86502cd 0x294c19c886593a2 0x2d6600581da93a3) (w 0x218475f8c9f0e21 0x327e5b488bb08fa 0x247275fc1dd1575 0x22ec64f869f1e9a))) (q (q (w 0xdec4e34c9f96d2 0xcdc1018c129e17 0x1e1c3a389af169e 0xb9c55c878b0f06) (w 0x125c700841706ee 0x4e478589ff1b4e 0x14d41558de1089e 0x1a9c434420388fa)) (q (w 0x2f7c31e857b0afa 0x17ca20bc5cf0d36 0x3d3445d437786ee 0x27fe5b48869923a) (w 0x1dfc3628a810599 0x2184087831b093a 0x2f7c4f3863d09e6 0x304e34f85cf08fa)))) (q (q (q (w 0x249c2d5837b0e49 0x70c0e28a0d1a86 0xab434287750382 0x19ec24e8637055e) (w 0x24bc23e84f304ce 0x304c34f85cf11ba 0xcbc12b857c855f 0xabc4b7863d0cca)) (q (w 0x43c609869f0b9e 0x228c4ff88bb10c2 0x12212bcc9f16d2 0xabe6d3870912aa) (w 0x2022197c5ed1e91 0x113c374812d145a 0x103412f89ea8cf7 0xd144cc8d8e8d0b))) (q (q (w 0x354c41c472588fa 0x215a4ccc5e30bca 0x2a3456649ff8636 0x397c2f681df0d2e) (w 0x19ee33d88289827 0x327e73b8a8d1a69 0x27dc63d86550589 0x26c46a945158a2a)) (q (w 0xa342f28c968cab 0x1bbc700849c9b1f 0xc440ef8a370bd6 0x2b3463086970632) (w 0x1cfc39487f9066e 0x378464f81391e1e 0x390414682ab089e 0x2124392853508fa))))))) (q (q (q (q (q (q (w 0x7c6fd4f0d9d06 0x15dc24f879106a6 0x327c09c8915146e 0x11f4155887f1bc2) (w 0x3c7e48b88cb1132 0x184c79fc3ef0b99 0x28dc6624f49860e 0x1ca419b8e770636)) (q (w 0x4e409d8f0f0e7e 0x14ec29c82ab06b6 0x232c48b828d1e3e 0x11f4786891b1132) (w 0x304a51bc69d0cd6 0x1c07e81110d6a 0x14d46f04c138a6a 0x16dc0cf8c60998b))) (q (q (w 0xafc6628c130b72 0x1420cfc53508fa 0x2ae44a486971a6a 0xcdc39e895512fe) (w 0x3f4088847d033e 0x1461468535000e 0x3bbc028867b1125 0x28dc08480f30a6a)) (q (w 0x2741e38dfa80a3 0x26c40b485770b3a 0x21fc64f812d122a 0x67e44c891b096a) (w 0x397c0ef89cb1599 0x335a15fc28d0d6a 0x24545a2857706ea 0x11c364813b03c6)))) (q (q (q (w 0x25fc28a467b9132 0xcdc39e873f12b2 0x67c33d86b5057e 0x245c14682ab1e06) (w 0x246c44c8efd11d2 0x44407e800700a2 0x1a7451b80f3021e 0x14612b847d0c96)) (q (w 0x3382036c06d02ad 0x28b4405419f851a 0x3c2467442bf825a 0x1a74458853508fa) (w 0x19ee0d386548a2b 0x14d422786e9057d 0x1454079819f1056 0x1a7445888b91156))) (q (q (w 0x95c028888d0c96 0x1f447648f4880a3 0xa343bf877b0d8a 0x14561b98dfa857f) (w 0x252615583351b51 0x1dfa51bc00d0a29 0x2482609c28d1b72 0x16d42db8b3307be)) (q (w 0x327e1558da887bf 0x26bc24c82ab1cc1 0x2e343cd879906fa 0x8ee003847d0476) (w 0x13d46788e531c79 0x2cb25c6c4970a02 0x14bc7358ec100e2 0x2e3424c85530a66))))) (q (q (q (q (w 0x1f544d78a570f42 0x16b423e87cd0f9e 0x246a038c0fd0896 0x3316325869d1c82) (w 0x2ec614685ad1761 0x80a678c44b0a6a 0x17b42f587171cbe 0x140427a8cf10b6a)) (q (w 0xb32101c7250ea6 0xed42bf81c11a2a 0x38ba392c57706a6 0x127c46b82bf0ff2) (w 0x19ac5d8843b0e4a 0xb32392c47d0b5a 0x170c0e086131e82 0x127c1a98d450afe))) (q (q (w 0x1c9429d8539057e 0x16b433588570636 0x80c2bb88cb051a 0x15d410542bf88fa) (w 0x1e2c3c18709135e 0x3b242e683828aeb 0x27dc3e8850f06b2 0x1cfc3a1897d093e)) (q (w 0x215c18d83371826 0x7742ba84bd0a72 0x17ac2ce859f06ea 0x19ac2bb82bf0bc6) (w 0x245c465828d0b5a 0xafe23e869d0406 0x24521c1c6bd066d 0x232c48b82bf1eb6)))) (q (q (q (w 0x80e2d6869d0406 0x1d7c3aa81c3055d 0x2e342f585cd07ae 0xc1c30b850109ea) (w 0x19ac23e80710476 0x112c003828d0b5a 0x31844f18b3280e3 0xa342d6853500e2)) (q (w 0x10642f58bcc80e3 0x289c5db423b8876 0x12f41838375075e 0x1ff438487850fa2) (w 0x16b471788010ff6 0x110c1dc42af851a 0x43c0388856857f 0x192c34e8cc50406))) (q (q (w 0x80e1428e5e80e3 0x1a7444c8e831091 0x1f52038c0710c96 0x354c2f18e491e4a) (w 0x16b42a78421051a 0xf0a1d7c47d1172 0x3b4458442195fa 0x1c444683af0aeb)) (q (w 0x325a038c25700a2 0xebe29a8db717ba 0x1af603889411175 0xa3435e894910c1) (w 0x95c45d88a3126e 0x2194574425780e2 0x3bc27684928d7b 0xaac19a82c681df)))))) (q (q (q (q (q (w 0x124e01e8c26866b 0x5ba0d6c1ad13c9 0x1a7c72b416f85ee 0xd1e1a388c089db) (w 0x1372089c0070225 0x19ac77044dd8686 0x30e00980c28e4b 0x2c220bdc2f102f5)) (q (w 0xd141c442f18a22 0x1d4e1a28ec08713 0x171a05fc013017d 0xd147ac45c78b66) (w 0x1f5609d8d84868b 0x2172432c1e91c09 0xd0c6fb485d8b4e 0x2fe1f180be9183))) (q (q (w 0x2f7a4a0c0831c11 0x32aa4a4c5cf1b5e 0x35146a1866306c2 0x35442e789491b36) (w 0x356a4a4c5770d36 0x252448d89e3851a 0x279609b844f01da 0x245c0f2829505d9)) (q (w 0x3b409b844f122a 0xe2214ac00713ca 0x27960f1838987e6 0xbb46938b6f03ca) (w 0x105436e853912b2 0x21445bf896b1c9a 0x11f409b829511da 0x20fc14683ae852b)))) (q (q (q (w 0x1de441b85771292 0x14d46c743af81da 0x200431b8942944f 0x22062f28d351102) (w 0xbd4096894f1031 0x249429a844f0dd2 0x20da4a1c9151072 0x250c3bc883f144e)) (q (w 0xebc5b4864b0d3a 0x35421d7c071052a 0xebc418894385ea 0x20c257ec071052a) (w 0xebc03882951b3a 0x4b425a86549613 0x1ba440881a7089e 0x23c434e88e90a6a))) (q (q (w 0x195451388ea8cab 0x23c4584869d11d2 0xa541d7883115fa 0x256473e429580e2) (w 0x19560768898875f 0x2022513c137089e 0x113c374812d129e 0x367434e88990a6a)) (q (w 0x20a417a89431142 0x1c414a8893144e 0x105c16a8d42852b 0xe9424a8d510b9e) (w 0x1d4c5db89209287 0x35940ee849f06ea 0x25644aa82ed1832 0x1b7c36e8539135e))))) (q (q (q (q (w 0x4dc4a08bbd17c6 0x217a4a7c47d0106 0x289e23e891b19ce 0x110c57ec07b1ca1) (w 0x14d45ec8e468887 0x167c38488da9613 0x70434a85e31002 0x37742bf865f055e)) (q (w 0x8ec2bb847d06a6 0x4e409d828d0b5a 0x13f457e42af90fe 0xdd424d89570a1e) (w 0xabc64b85e30b3a 0x15dc43f813b0272 0xabe14685ad0476 0x255460c80491bb9))) (q (q (w 0x1f5c3e587310e12 0x3bfc6ee404988fa 0x1c044ac89551832 0x12476e83b50422) (w 0x15ec2bf85c30382 0xa342d6847d06a6 0x126e79f86148093 0x236e19e8cb50e7d)) (q (w 0xabc024c5390092 0x8ec584891710ae 0x15dc51385ad051a 0x255e5b4800708fa) (w 0x289e48d8f0b1249 0xa3478589f1160d 0x377446d49f1944e 0x2efc29c813915fb)))) (q (q (q (w 0x2c1e0f287d51a22 0x8ec1ef89f1122a 0x255c513828d0b5a 0x1ec21efc47d16d2) (w 0x25bc2c984f3142a 0x16ac31e857306a6 0x15f42c181e506f6 0x105c17a82d51072)) (q (w 0x12544a18d510b9e 0xf7c34e894f074a 0x1c15788229287 0x8ec02487791076) (w 0x20ec41f85ad051a 0x253c23e85770ef2 0x8ec58340499286 0x20fc41c85ad051a))) (q (q (w 0x1246ce847d1076 0x253c1ef869d1286 0x16b42d589248093 0x34446a888a0855f) (w 0x20221efc47d0a6a 0x354445086e90cf6 0x3934096882905ea 0x12d444c8535089e)) (q (w 0x2564758467b8092 0x25ac1ba86dd176e 0x12409b884916fe 0x20a417a87629287) (w 0x12433d854f1286 0x393417a88288cf7 0x19ec44d853507be 0xdec53143df8092))))))))) (q (q (q (q (q (q (q (q (w 0x19ee024867b1136 0x19ec41482f504f1 0xa5402483df1132 0x3d1c41b404980e2) (w 0x16dc3b342959056 0x39c41ad87310b72 0x1c23e82ab0df2 0x113c2ba8137089e)) (q (w 0x20e21efc66b026e 0x6c45668ab90b12 0xc400187290f06 0x1c0fd847d1076) (w 0x4e409d85350556 0x1ba442f4003889e 0x16640b7869b100a 0x3a0c096800310a2))) (q (q (w 0x20da001c535089e 0xc17b816f81da 0xe02483df0ca2 0xc0d8cba11055) (w 0x1244c8804907be 0x162603f81588007 0xf7c23e82f70529 0x25ca14ac6510092)) (q (w 0x173c20b8d45061e 0x193416445b7892a 0x1dfc39886c5159a 0xaac2bb85b709ce) (w 0x12542cc882b1072 0x139e34e847d096a 0x281c34784f312f9 0xb1c6c3872306a6)))) (q (q (q (w 0x20fc1558417061e 0xe9423e84951056 0x20ec01884e70b4e 0xf7c14a869d0b32) (w 0x26440248003074a 0x26c42cf40038092 0x3464566812d03ba 0x26b473b40498aee)) (q (w 0xf7e18d8334852b 0x341a273c5411325 0xc45d88410006 0x193600188688b6f) (w 0x17fa2b6c69f0ad9 0x2f41e985a30852 0x2f61ca81f300ca 0x198414482850d7d))) (q (q (w 0x218418d8b1d066a 0x16142d887bb0692 0x24dc15581fb125e 0xd6c43f4429874a) (w 0x6b4436833486b7 0x34d4430852d0636 0x249c3648f0f0ff2 0x4e40ba83a50852)) (q (w 0x99c2b6893706b6 0x16dc0d4847d0556 0x22ec326854f04ae 0xc335892f11ba) (w 0x198420c89ea8853 0xd5414482850cbe 0x361c19a80850e36 0x169c430831b1b52))))) (q (q (q (q (w 0x4e4214813b11e6 0x5d446e866b06b6 0x15b449b854f125e 0x11f445d82ab04ce) (w 0x95c32685b70352 0x10b473740858006 0xc791886084cf 0x378a1adc003123a)) (q (w 0x32945ef82410c7a 0x173c31182711542 0xc443846d09da 0x10661ad869f010a) (w 0xc420813710fd 0x26bc550872a8853 0x25ac31186df04e2 0x1a7c23684ed0b9e))) (q (q (w 0x2474042888708fa 0xc4208137089e 0x24dc4f188a28adb 0x16c600188410ada) (w 0x356c36e8609075d 0x16c40ba813712d6 0x24bc420856d126e 0x9bc0cd43af8006)) (q (w 0x94c15281ad0472 0x2d406a803901a2 0x11bc08c811f11be 0xe60d480a3145a) (w 0x127c24e84d90711 0x25fc4d78ae70d2a 0x1cfc2f585e512aa 0x4ec19e8c970e7a)))) (q (q (q (w 0xe94497847d10fe 0x66e4518937051a 0x13cc0138d9f0195 0x127c24e8791004a) (w 0x1cfc3a189af0d96 0x4ec01c881f067a 0x237423e812d0272 0x228c49b828d074a)) (q (w 0x279424e40278352 0x26bc17684c1093e 0x1cf439f895912aa 0xe94497847d067a) (w 0xe64518937051a 0x143c3e88f190ad1 0xbb472a872d09e6 0xe40f285e50b52))) (q (q (w 0x14b429d8539004e 0x6a446e847d0336 0xd6c43088a3126e 0x19ac1d7817b0832) (w 0x9e0018085110e 0x3c140588ac90279 0x33da01cc57703a6 0x24bc42084290a72)) (q (w 0xc01388f311ba 0x188c2fb8aa0827b 0x7641b984670d4e 0x1a7c2bb8d430af6) (w 0x3a8c3ba417b8b9e 0x13f46ee419b8efe 0x66c09c849f093a 0x7943ea82690f12)))))) (q (q (q (q (q (w 0x2184493837b0b56 0x1254095817b1146 0x214443892f08fa 0x4f41ad802711e6) (w 0x164a09ec003126e 0xeac107417b995a 0x23043c282e515ce 0x20043fc87fb0e12)) (q (w 0x11f46ee865f0d2a 0x236c43f813b0272 0xa3411d892f08fa 0x9c09e88f30b5a) (w 0xafc1eb41ad8006 0x1ec3bd86b7169e 0x12ec6ee8bf9093e 0x16b423e81390276))) (q (q (w 0xbb40f18afc80f7 0x14e403d89cb1832 0x2374497847d035a 0x4f42d6828d0476) (w 0x6b6001802711e6 0x79429c807b0f11 0x11f40d6837b1a22 0xa3411d88dd125e)) (q (w 0x9c479813d0b5a 0x110c1df407b8006 0x128a0d6c5ad0772 0x21042148f311412) (w 0xdcc01b80b1134e 0x15dc7828ac906a6 0x5d40e985a7124e 0x125409e807b1146)))) (q (q (q (w 0x21446e892f08fa 0xe001802711e6 0x249a013cab10db9 0xe61d285a70072) (w 0x113a03dc6bd0671 0x40c08380071c3e 0xfa472c4085857a 0x1adc60b830f07ae)) (q (w 0x271c08689d10702 0x173c41c882303ca 0x113c06d813b1292 0x21441d88290a6a) (w 0x3bac34d8007092a 0x26ac31b8b44827b 0x7d45db4253826e 0x266464b4269872a))) (q (q (w 0x14d441f826f851a 0x4f40428829057f 0xe9400180511dd6 0x4f603e8f3880a3) (w 0x20fc14685ad1611 0x20a4785883916d2 0x1c477580851062 0xf42028c00300a2)) (q (w 0x1de4038408586d2 0x3c84001405180a2 0xb96642833c80e3 0x1e9457087470626) (w 0x43456b85050d6a 0x36c09d88610a6a 0x228c48e853510fe 0xc028892f11ba))))) (q (q (q (q (w 0x436081884680a3 0x8421adcebd1051 0x26e47af42118842 0x2540b4438988a2) (w 0xebe6ee81ac82d3 0x280220cca8d05d9 0x21fa210c1e50b56 0x10a6003847d1b2a)) (q (w 0x2162221c0ed00a1 0x17b464b44d9821e 0x7dc27389968adb 0x119c27341f78a42) (w 0x6a40fb85710ad6 0x16c6221807083ef 0x1e1c39887b518b1 0x7dc02845b78f16))) (q (q (w 0x3b120fbc5b10886 0x12ec1d745ed8cbe 0x10a42f686950a72 0x25fc4d78a571dfe) (w 0x1cf439f874112aa 0x218407d83af867a 0x24dc14685ad0476 0xc23e871103ee)) (q (w 0x237449780510a9e 0x16c40a784431146 0xc39a88ba83ef 0x12ee3e8872c8853) (w 0x10d42d180c10db1 0x6c22a8a71071a 0x28b42b188df0186 0x39145628f2b09ce)))) (q (q (q (w 0x25b2060c1a90aee 0x10d60f280c39d66 0x30449385e50b52 0xcf439e8a0d12fe) (w 0x306451828d01e6 0x23cc2d6823b075d 0x2374497847d0182 0x1a7c49b88a3051a)) (q (w 0x16c412b805103ee 0xc221886101f6 0x25543708e8680a3 0x30639e874112b2) (w 0x3ee2f8880d19fd 0x1445d08eed0005 0xda4049834a83ef 0x8ee69f88070162))) (q (q (w 0x7de028899103ed 0x269c79042578852 0x1440fd8003075f 0x1c2214c25703ee) (w 0x10a411d407183ee 0x144443800301e6 0x8ee12b81f711e6 0x10a614482850ddd)) (q (w 0x110e0fb87350005 0x22ec028812b00e1 0xe2038c1f70886 0x1c449b8257075e) (w 0x7ec00184950476 0x7dc497805102ea 0xe614383288007 0x14629a8c61081d))))))) (q (q (q (q (q (q (w 0x1c61e283fb06e5 0x902095c17d09e1 0xd420bacaa1184a 0x5f600b801b0022) (w 0x217a0fbc12d1a31 0x2a6441f423b8a0a 0xebe4ba815284af 0xeba207c56d0e25)) (q (w 0x23e21d7c4850262 0x3b448d444381da 0x35322b1c93709e3 0x15ec6fd867d007e) (w 0x15b61b28a690c96 0x3bc22d8c3751951 0x54a2f6c51b0a46 0xfc2594609928a))) (q (q (w 0x1562326c371047e 0x80c19e467b9bf2 0x15dc53442038672 0x146c29187dc8d1f) (w 0x56413f8cfc8d2b 0x75411f46a7867e 0xc7c38946bd8aee 0x22c76a46f98626)) (q (w 0x1fd475f89c48e23 0x2564738472b9232 0x1caa39ac96b0dba 0x14d409b895512fe) (w 0x22c40a986dd0e57 0x4dc39a88bb01da 0xc6414483348ec7 0x1e1e3b188408f0b)))) (q (q (q (w 0x1e1a3c4c4f30aad 0x266434b47918c96 0x2b7441b47bb8a6a 0x122c25547f5907e) (w 0x3b0c1b28bb7069a 0x29405e8789104e 0x4b40ee87f51062 0x1cc43d08d19159a)) (q (w 0x200c3dd88010ffe 0x14d400188330dd2 0x20a205ec83f106e 0x1a6c41f80bd04de) (w 0x20dc29a882b0f22 0x2f63b1878701da 0xf9c00b801b0695 0x2182137c37106d6))) (q (q (w 0xdf44a847638202 0xb0c19b478780de 0x32c36687a48587 0x1d8e3b180bc8d9b) (w 0x1e1a036c13500d9 0x1d8c45d4787826a 0x2f40768b228ec7 0xf9c1a640bd8ec6)) (q (w 0xd9c1af848b0912 0xf54256838d072a 0x6ec1a7478987a6 0x190c24585a117ca) (w 0x12b42598037078e 0x2e2c67047898f12 0x286a3c8c5351d56 0x14d468c8d89151a))))) (q (q (q (q (w 0x2f609b80bd0f77 0x22c439587990f21 0x2da445c479181da 0x2f43b187910feb) (w 0x1d8e244826e817b 0x55a3c8c06f0dfd 0x148c7714807997a 0x211e3218ac4901b)) (q (w 0x12fa406c51b1019 0x1b4408a44bf8906 0x1c5a368c0070d52 0xfb42ac8c1d087a) (w 0x3a2a434c8230406 0x307462f486d890a 0x2102460c3ed0ab2 0x1e6443448db817a))) (q (q (w 0x2aec55c48698e7a 0xb9c4a6869703ba 0x14d44ac895512fe 0x1c41f82ab10d2) (w 0x20dc29a883b1056 0x2da405e88db01da 0x77c566486991b6 0xa34148880891b7)) (q (w 0x24645fd88a09233 0x169421980649287 0x2d406840658736 0x198c2448dce9293) (w 0x1984182827502e6 0x207c35f80b501aa 0x9fc14882890df6 0x2b3419b826103da)))) (q (q (q (w 0x27dc4d489590e7e 0x147c2c28a790e36 0x11c49b892f03f6 0x237c4ec831b0556) (w 0x46c090816502c6 0xbec0fd886901e6 0x6a46f98dea81ab 0x190c25a834f0376)) (q (w 0x23c032826e82cb 0x343c1b8816503e6 0x1f8c244848b0c86 0x19617d80d510d2) (w 0x36ec451828d0669 0x24dc46f88610636 0x31f4079811b0242 0x19645d886900ca))) (q (q (w 0x35608d81211e51 0x122c687837111bd 0x35643480d50fc6 0x5961fd8427002d) (w 0x194434814301a9 0xd2c62e4065923a 0x4400d83e7069e 0x37d44b88467002e)) (q (w 0x6a434f851f0ae2 0x196434806501ab 0x24720f6c6ef1901 0x2564024406580ca) (w 0x12d44ff83370e7a 0x246c5d08899051a 0x16b4469404996d2 0x15b42cf88e90bc6)))))) (q (q (q (q (q (w 0x7740d388170aee 0x1d0c4ac87d1159a 0xa34024833d0e7a 0x22c448d8ba11132) (w 0x21a40328b6901da 0x3b400189030093 0x126001804911f2 0x173c1b28adf1451)) (q (w 0xbee24484aa80cb 0x46c3b643058a36 0xaac09b8d6c8df7 0x207c03f88f2929b) (w 0x175c1288628929f 0x175e31e8bde84a3 0xf024a8c2f71aa1 0x18d40bd4957970a))) (q (q (w 0x18e40bdcb4505d6 0xac471b425384a6 0x94e09b825292e7 0xdec129497583ca) (w 0xe6c2d2499383ca 0x49a4ccc5fb03ea 0x18f46d749a781c2 0x25bc6a889e71b46)) (q (w 0xf9c1a749a98b9e 0x23c42d488ea9357 0x169c44d42af855e 0x26b615788a11126) (w 0x308a4d8c6391c1d 0x168c4ac895506ea 0x2dcc0ab81dd0dba 0x382c0ba49b9826e)))) (q (q (q (w 0x27162d5899282eb 0x156a4ecc6f90671 0x279622089e38a12 0x27644f3c2810679) (w 0x304416c84b093e3 0xa6614c824085b3 0x12c642e86311a21 0x278a42ec38f07a1)) (q (w 0x1dc54a4445888a 0x25fc4aa867a93c7 0xc7c143833e8cf7 0x282604a87609403) (w 0x15642ab84f9141d 0x1bee09086fa9437 0x1be2513c0290da1 0x1c5c531c3391e7a))) (q (q (w 0x2a661b28c52952b 0x2a52558c1391d69 0x116405d4ab9888a 0x2aee1b283ce8177) (w 0x12de31a84b70b1d 0x30ba56ec8691071 0xe8c00b8847908e 0x2a6418283d10846)) (q (w 0xd3a57ec365014e 0x6fc5344b078022 0x17c43494b098372 0x2c8e18d8858963b) (w 0xf2a599cc370df1 0x425a2c3d500b2 0x38325c2c45708c6 0x30dc4ec4485890a))))) (q (q (q (q (w 0xe145d14b8b82a6 0x25fc7034b8d826a 0xf525d1c5e5141a 0x126c73f4bb1843a) (w 0x1ad224dc22b050a 0x36825c0cc371702 0x36c3684bbd8cfe 0x15e62bc82e0977f)) (q (w 0x29325e6c2710445 0x1acc38c4bdd8636 0x32b417442938526 0x347225bc639096e) (w 0x14d409b88ef1b12 0x5ac04a8cd28e33 0x69c69886fb02e2 0x23be2438a3a812b))) (q (q (w 0x301a5efc4870995 0x9bc2554be38bea 0x304653b849c97f3 0xf642318601049d) (w 0x171c3374c13845e 0x4b41394c238562 0x77403182ed0db2 0x178c2bb859d0b3e)) (q (w 0x25fc4a386930a5a 0xcdc459873d12b2 0x22e432c828d11aa 0x2bfc45886a10352) (w 0x212c45e888d0646 0x2c0a139c2f505ee 0x1b3c17388d583be 0x256400386710306)))) (q (q (q (w 0x7140e189610e7a 0xaac16380f9058a 0xa3419b873f13ee 0x197446a8acc9607) (w 0x256400380f91606 0x7140e182c70e7a 0x1cfc4fb82ab058a 0x340a581c28d066e)) (q (w 0x15dc2be86590b86 0x311c0e08b0310b2 0x25844fb82ab058a 0x1cf44ac8e770e7e) (w 0x2c0e3e2828d066e 0x1a5c13d827d17cd 0x2edc2cf85e31786 0x3464566812d03ba))) (q (q (w 0x247c49485770352 0x39dc4bf86031606 0xa3419b873d12b2 0x1b42581c2730f8a) (w 0x1abc3b2874d09fe 0x1a8442f46d1800e 0x1a8449c474d90ae 0x70c46a4be7923e)) (q (w 0x1cf45268a530d9e 0x3e415581831dbe 0x2ba432c8a1f0216 0xaac350892b0307) (w 0x70c48b81828387 0x1c581874d17ce 0x60e13982ab0f8a 0x1fcc34986071a05)))))))) (q (q (q (q (q (q (q (w 0xcd438d86c512fe 0x70e32c82ab058e 0x170c52685771501 0x1bfa303c6591a06) (w 0x34645668f15009e 0x1fcc3f4873112fe 0x70c07c810b0c0e 0x228432c86fd1136)) (q (w 0x229442488990d42 0x1f1417b80070306 0x39220c1c2730556 0x15cc2be46078b5a) (w 0x1ed410585910382 0xfd42e546cf8e6e 0x167c4e4859c8b97 0xf8c4b884768e9b))) (q (q (w 0x25c628c8b9507ba 0x15ac6d68193154d 0x12244b841938a32 0x64c48849719206) (w 0x6ac2b389710006 0x64e32585190ad6 0x25c60de81bf0c91 0x27264568003115d)) (q (w 0x2a06409807f11c9 0x321a581c38b0995 0x150c5814c258bb6 0x309e66e834e9607) (w 0x30de5a58a931125 0x314e64380031af9 0x132a62cc0031221 0xd462fc57f0c86)))) (q (q (q (w 0x108c00b83a098c3 0xc362a1830c98fb 0x1a5a640c53f0325 0x128a654c5370bd6) (w 0x1b9c0838159004a 0x32ae3cd89af0f4a 0x3a02656c3650b05 0xc9c4a64cb58b4e)) (q (w 0x55c0108152929b 0x7ac1c28252998b 0xa1c190889e84a7 0xc8418a8e30913f) (w 0x306c66286b699a7 0x1cf43a089590dc2 0x914626870e99c3 0x15fc01b822299cf))) (q (q (w 0x4fc3d44cf183aa 0x282267bc0a3013a 0x34ec67b8811027e 0x12aa408c17102d6) (w 0x652504c26f0a3a 0x191c2654cf78c8e 0xd341a784ca99fb 0x34462f186929a0f)) (q (w 0xb7268ac50b0039 0xaf4187832313b6 0x326e64d873c93b7 0xcda68ecd1f10a5) (w 0xc741634d27863a 0x120c29c893c9a77 0x144423e8b6e8907 0x6ec0df85a09a7f))))) (q (q (q (q (w 0x35b643b83911ab7 0x543bc8af90f4d 0x2da44458019001e 0x3c00c85e50eda) (w 0x8c474d4d85802a 0x8f611e81b9037a 0x18ec3c681e51b09 0x3c00c82f70e66)) (q (w 0x361632881bf002a 0x1e9c3c688851ced 0xbdc17a87330c76 0x640df86590ca2) (w 0x22166c28015001e 0x220c4b685a91d65 0x1cc43da880116d2 0x1e340f28e770e5a))) (q (q (w 0x6fc17a87a70c76 0x540078ba10e66 0x221444586510032 0x28415348859b0a) (w 0x5411882211e86 0x361611b81bb0372 0x6e4118866b0661 0xa437f4331837e)) (q (w 0x7f4130804f01b6 0xcdc68c8ab5058e 0x20043a387310d8a 0x21bc1558af91a22) (w 0x21ec2cf831d0cb2 0x219a37fc1bf0376 0x361e57c81e51742 0x643bc87a70dfe)))) (q (q (q (w 0x2eda37fc015001e 0x37e11b81bb01be 0x179473b84bb060d 0x6422580df0f1a) (w 0x220c2d68015001e 0x37c076887881bf 0xbdc39987790f4e 0x2da400c8015001e)) (q (w 0x1d8437f888b0ca2 0x540078019110a 0x8f4001874881bf 0x540de82f505be) (w 0x37e06f88770372 0x167c11ec6190c95 0x6fc0dc857d0376 0xaac0f28a528977))) (q (q (w 0x173c6c3888a8dff 0x1e340df81b90afa 0x221c06f87a70976 0x12ee00c800f002a) (w 0x221c2c282f71b09 0x200406148858976 0x16a439687310f6a 0x221439981e51cee)) (q (w 0x5406f87a70bca 0x12ec4418019001e 0x21ea061c827110e 0x6ec25d80c31d9e) (w 0x30e4138237037e 0x15a206fc4c90a79 0x6e42be44bb88d2 0xe2c66a44c9837e)))))) (q (q (q (q (q (w 0x209e00a800f0032 0xd842c0c5db0b01 0xf9a442c1bf0372 0x22141c58827091a) (w 0x12342a583e6904f 0x221441384cf09a2 0x3f40888008904f 0xdfc2ca4cd58556)) (q (w 0x28845124d8583d6 0x33ee2968cfa944b 0x28d60df81b91469 0x2ece6998bb31951) (w 0x2ae41948b831a01 0x31ec73c82890c66 0xce460d896d12ca 0x1b8c3fe879f067a))) (q (q (w 0x21f443787430e5a 0x170c2644b838186 0x17945c187d10c22 0x39225c1c5a70896) (w 0x18bc7124d879e2e 0xa145c185371766 0x169c22585e51b0e 0x15f451a85e09707)) (q (w 0x6400788de9767 0x6e42bf4d89802a 0x3c5c1878c9b2b 0x167a5c1c0150032) (w 0x356a6cdc1bf0376 0x180c5c18d9b1786 0x264c3994b83846e 0x6e41188bb29327)))) (q (q (q (w 0x356e3018bb3837e 0x33064358cc105c1 0xe1e2c883870b1d 0x8947aa80a5054d) (w 0xcc63018330854f 0x1b7c62d86a710cd 0x21d41a988d70e7e 0x6ec0dc8a690afe)) (q (w 0x3ada353c105037e 0x10343e8879b0936 0x127c1f3877b135e 0x25c460b847b091a) (w 0x1e3432586770bca 0xd4c001876f1ada 0x29a42be857f10ea 0x540078019110a))) (q (q (w 0x21f443781bf0372 0x36244458b8310e6 0x21cc35383110632 0xf9e08283311706) (w 0x79403b828d1911 0x19443c682f30e66 0x29a443a80031ada 0x6e400a800f0032)) (q (w 0x222c5c18873037e 0xf9c4358d890662 0xbcc0cf8732837f 0x5400c800f0ca2) (w 0x8c415343319b12 0x8c611b81bb0372 0x1ea211bc8691ad9 0x9fc1488223014a))))) (q (q (q (q (w 0x6e400a800f0032 0x272c17441bb8376 0xa340dd8866854f 0x286a0ddcb8310e6) (w 0x1abc39c84451962 0xa9c6708c1b0556 0x54c0ab804b021a 0x256437087a105da)) (q (w 0xcf439e87410e8a 0x4360dd887d10de 0x21cc11b83311ad9 0x332211bc14f1706) (w 0x21f443789650bca 0x4cc4bf87d10d6e 0x43439e8743025e 0x6ec0df886f067a))) (q (q (w 0x646ad82370f1a 0x4360618015001e 0x6ee5c18b0910e5 0x222c4af812d104d) (w 0x21d45ed8b350ede 0x8c417987a70376 0x30c00a800f0032 0x180c5c188731b12)) (q (w 0x21ec11b8bb28377 0x640dd87330b52 0x180c0618015001e 0xff42b5410d821a) (w 0xc741918cc08377 0x6e400a81bd061e 0x21e40768d5a837f 0x145c2b5410d821a)))) (q (q (q (w 0x3c08688de8463 0xcfa086c0150032 0x11bc4cf42378522 0x7742d2878c8663) (w 0x126e0a28a0a87cf 0xf422d2c4fb0ce1 0xaac37846a7814a 0xf6c1a88a9a8de3)) (q (w 0x209e086834b0c06 0x2d7469a85e307cd 0x4341a68351192e 0xf9e19e873d12fe) (w 0xf9c437c52d1a0d 0x1e42439c10d051a 0x3c541768157198a 0x25644bf86e112da))) (q (q (w 0x1cf43a086330566 0x25ca153c33d054e 0x331460d82e900de 0x1e463708a8502ae) (w 0x1e32437c10d10dd 0x1a5c69a85e30b3a 0x21d6086834d06a2 0x1e46267812d0f21)) (q (w 0x1fec3c886a71da1 0xa2414287a910ea 0x1ccc43783e70522 0xf941a0873b10e6) (w 0xf6c1f0834d0696 0x133a1f3c10d069e 0xd3c1a686a7828a 0xf841ed83e71b56))))))) (q (q (q (w 0x1ad21f3c10d07ca 0x17fa3c8c0f7020e 0x1ea62d0859d04ee 0xd2c1a886031535) (w 0xe1e3a8838690df 0x151426547518eca 0x21d6782873290e7 0xd44301866b1535)) (q (w 0x21ee086834b07b6 0x21f643d8dfb0ed5 0x7ec15e834b06a2 0x4c40434885821a) (w 0xf4405284788263 0x29c1e848d78796 0xd341a584af024e 0x1ccc15e8ed1069e))) (q (q (w 0xf941ed83e1110a 0x314c4374885821a 0xf6c1f283e7110a 0x87a437c10d07c2) (w 0x1e5c727896b0dce 0x2fa462e80f309e6 0x1dac62984af0956 0xd3c1a6834b10f6)) (w 0xf9476883e7190e 0x1e9c08683db07c2 0x21f90de 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,16979255381),(3,67),(4,767548818697252895871090081796),(8,119860593524869),(11,119860593524871),(13,119860593524883),(14,80273342496796),(19,154484739457046),(23,128450877253388956818538501),(24,761166618121920597),(28,2515281252579394438837504741548060),(29,98967322140813),(36,1139537711398125655),(40,129671387903038291399876629),(45,136901278630040),(50,1139543211171717268),(54,1261055727171215367),(56,954878033323925636),(61,51681073471508),(66,110514207260805),(67,178283314408939000453610389508),(74,8855396523266553290864),(85,1121523314164293729),(88,1139511872942579848),(91,539804728798110070748749037703),(93,7637857366808617689224),(94,9335092931777203462169),(95,999912927468396679),(96,1445703310819639303),(97,1335320),(99,136345952165973),(106,1139543211977121945),(111,262472306053458114634320543810),(118,16980582625),(119,117661972979867),(120,968373436022988947),(125,56631157473327),(134,1335409),(137,15717068780756244143063044),(148,116560313385109),(149,9224371956933029675195),(152,14456814951072598404406563834676953092),(158,216195323780055057),(175,828761849185075333),(178,1076480171736342663),(179,49185168203596018723410627093334376484),(180,5903647236803349586053),(183,1139547605123727384),(186,77380587593326032837787810),(189,31435871731111196553953302),(190,124809201172684),(191,8191336241416805433486),(192,563003285574426697),(193,9482761497894420947040),(198,29319587378408007435190284),(199,122060220809351),(200,1153060609606950973),(201,1153060607929073883),(202,117112082899092),(203,7674638251220450508936),(205,1535784654450769958),(207,508960090045620249),(214,3657476037802967013552518815928230494878187526),(216,1121495274603577368),(217,421967749017640905964050751747907429482500),(218,4612122914324513988628),(219,26643054691),(221,9445746397715266904224),(223,117108928127037),(225,563012079855247380),(227,1315075283132653572),(228,732948758678933967724783665156),(230,779215655408902277),(237,810742502202318980),(246,277332120402588641210264829996),(251,20804984885),(252,126455515504774),(255,1085485721992159433),(256,11438242360536372289558),(257,1819630178902294581),(264,2292169806059954773563903186337800),(266,15790975927630359339028),(271,657599221734449224),(278,1806001728584532012),(280,9445746397715938058400),(282,1040433780048076967),(283,175929444237329),(285,1080925489730396245),(286,136905372852461),(287,124259109470341),(288,102266259734690),(289,1072076023511010966559896256518),(290,1711543788650594349),(295,1085498366040055973),(296,77380587593335930254500013),(297,468430991934038023),(299,1080947480969519125),(306,170427658133519),(307,1076477972109123735),(308,127007083323527),(309,15680227885003563122702),(311,119861063303365),(313,9482761497894420946996),(314,1117016417277452433),(316,139104932864184),(329,277330607474187983474303238160),(330,169881459138601),(332,8892168410377017901201),(333,1022440824767094985),(339,34154847926012002150064150),(343,1080990367828746281),(349,102266662445202),(351,75264487392766522223304728),(353,1441181021038223381),(364,5192923327529446914987331302170805),(370,1819630178432139305),(375,138548666146840),(376,4612068857384486019092),(381,120960977641668),(386,139102919499972),(387,13577312605488242360361),(388,1013429776953188487),(389,4026941462),(390,9445746393866841620625),(395,1711436584052023325),(402,11363433064927097757716),(404,307041168527758110209454997532),(407,279808000481105357465559973932),(408,8302025743298309914769),(409,999894785526513806),(410,32988905996308),(413,2150175607069896720337864199553028),(416,80273342496835),(418,262474421489161483201370275844),(419,32039670540121858879045636),(420,26374619235),(421,887298196832829572),(422,896305396087570564),(423,950348591616016516),(424,124804368744580),(429,756688305986535445),(430,1459212463857246212),(433,936861435924906117),(441,954875284611965060),(443,906205962775484170202218291246),(449,24763662384),(451,8053003010967138916678163885572168),(452,62128917282833),(460,999917328669024391),(463,963883583378350214),(464,1035941177416278150),(465,1035945575865442438),(471,423386195406520339),(478,8228180212511533465736),(481,99136086640987943144554504),(491,15053020595190753755202),(493,923326993851793540),(495,29140279599124),(496,932334193106534532),(498,986377388634980484),(499,968354193227153521),(502,193520556818509),(508,126034501605920164077404172),(519,122105677222671446444474412),(520,13577312602189103489072),(521,108211847831768195333365839),(523,9335174030109628235964),(524,25703006230),(527,7933005284632488460420),(528,3800421137436624887830),(532,1842034377115516977),(538,115465624150921100235956265),(545,1139547609150259284),(546,1585329197751574557),(551,53332153114646),(569,75319096844310),(570,8855446076609772716231),(577,1540287703517159497),(578,1540282755445891091),(585,13221855373),(589,123709488152729),(592,3579051193655401619481),(600,508963389050642505),(603,33249297426092628151787542),(605,8302034753246612160657),(607,1540282755714834454),(610,136904231067761),(612,1933475),(617,999917328870719511),(620,1035883995092918293),(621,139105067212964),(622,2804229396311381688324),(627,136354543165644),(630,1139543211977023664),(631,1139528917520589001),(632,1139547611029438560),(635,563003285842878486),(650,626465972009548977187404972164),(659,138553499295956),(661,756673463116800040),(689,139104327958624),(694,76473745587104629921317032),(698,1139547607002775604),(700,8744644003431160627348),(704,1139534964297597092),(708,1261048029516038161),(716,140754199847065),(717,175925887311889),(722,14020088513048997437500),(728,12101960436988187844616),(731,1544791853705510950),(733,4026966052),(734,76170591758968490735272132),(735,20805214246),(736,122414069709922598360596484),(739,309519165997544756919495245870),(740,1639378441600868396),(741,1639371844329447468),(742,37480722203628425615786028),(745,132506319233197),(747,1153060609002856636),(751,8744680027829260558468),(752,1135039063399170220),(758,9335047913926496157736),(761,13503521126143398363182),(766,131957436235982),(767,131957436039342),(768,131407076245678),(771,111225344864155832655675433),(772,194065480204308),(797,1040455773166575784),(806,124259579633797),(810,1139547606197469224),(820,138555311210682),(825,37783433354946641343717405),(829,15238595925285546942543),(834,512560070679870683213390626860),(839,127007888842916),(842,1139547059999383758),(844,132504910110884),(851,118211594469529),(852,1751936540138848260),(853,1139543211977179300),(854,3221536790),(855,1787965337157812228),(856,101716705206406),(857,1751958533056086060),(858,1823994134176776196),(859,1842008532686258180),(860,7748447747163028619411),(861,15385147558008749203476),(862,127007888580741),(863,1769972931565568044),(864,153934379556871),(865,391859901523345433),(866,3547445),(867,187468410421256),(868,463918595878305799),(869,3481873),(870,13023761630398553096200),(871,1052320364074682623990981533734),(872,20771337599837721755763337266649415684),(874,3318037),(875,3350805),(876,95668787273862),(877,999908529421893767),(880,3449113),(882,3514649),(883,3547417),(884,62128917299217),(886,29319845686868234897358860),(887,1842030525603495980),(888,8389042198),(890,9482747966750479745108),(892,1819512527667970077),(893,8855396506223854534768),(894,563012082741035061),(895,56628875796521),(897,13023869716791220813832),(898,163279154610184),(900,3547433),(901,14352044320389790793794),(902,14499618272979467206722),(903,1783483730447679532),(904,7305671852795540676743),(905,1819512527466643500),(906,120960709206164),(907,14942340130748496445506),(908,56631359103001),(910,3407932),(911,11400650838089163833364),(914,9334935305787561263156),(915,2548009),(917,1860113646207295513),(920,3547447),(921,756685010740740136),(922,47832312782868),(923,3481897),(924,207993875794555023565875363844),(925,80273342496875),(931,3547457),(932,815235655193903188),(933,391858252255797268),(934,1071983720075215016),(936,3991983132392807325053002641501041516159238210),(937,262470492369558262365773406226),(939,8486502191235465855176),(940,3023177),(941,1481734860644696132),(942,3514697),(944,900800198816596040),(945,117112150016197),(946,14610298737421724516418),(947,1945622115810689074),(948,954843394345042004),(949,1134987379439861884),(950,1080944183911415920),(951,963850593599782998),(952,2271892346101135253292025345753104),(955,34154847844943360432480276),(956,16711590041),(958,4612100396326377136148),(960,31433842382079911780335624),(962,62125964107796),(963,423386198627786759),(964,8523386671083783004308),(966,1035908187637710950),(967,139104395755684),(968,14942245541958624911366),(970,1580821747216007212),(971,684627416702812184),(976,3514721),(977,1008886589873487968),(979,810728206269186100),(980,1080990919330218182),(981,4169450589554852831249),(982,12081062043),(983,2941225),(985,3449191),(986,3481959),(989,53332152852502),(994,16911933493),(1000,3481969),(1001,10330505457795518857223),(1002,468430991934504967),(1004,1860053722890649650),(1005,1085491219550249096),(1006,136354073264332),(1007,114362699284613),(1008,1085491218744549509),(1009,1139534415078768788),(1010,11843372695856515293204),(1011,562996686222655517),(1013,4169428084752130891798),(1014,68725785681942),(1018,1139547607002906676),(1019,77380587593326034649776297),(1026,88520953921552),(1027,3579091732646768853000),(1030,9335047913926496256052),(1031,7859069664260307075112),(1032,6789122479188066500624),(1037,981897982155816976),(1042,1441235452031270936),(1043,1134987379439861873),(1046,990910129817165977),(1047,1080990366486618164),(1054,68725785681945),(1058,1040449724912705683),(1059,139102516781257),(1063,12080619581),(1070,932355636938735751),(1074,13209264929842041069615),(1076,1139537711398584407),(1078,188022797295635),(1080,66498779207020608142491780),(1081,123709488251078),(1082,69822698021653534880071720),(1086,559608141763737552630144073841),(1087,51682885672982),(1088,508963939410493478),(1092,1017930077441392789),(1096,118211593429015),(1103,4612154417530397818888),(1108,118211594543254),(1115,34155733486834873408847880),(1120,980554900497293909559706402845),(1122,3394583752915957235732),(1123,120960709206217),(1124,3394583752915957219336),(1126,3394583752916225695752),(1127,14698602646),(1128,3579051193653321211912),(1129,13577312605488242302993),(1130,262463237744544753136515039236),(1131,594278926303858354391889772713),(1133,170427859460137),(1135,136349240836228),(1137,1787965337627713540),(1143,118211795386501),(1151,1035941177416278159),(1158,810742502202318997),(1164,92368641335345),(1169,153933305774099),(1174,20804231206),(1176,14094852772111974023247),(1178,1720442134777831503),(1182,12618036868861838114889),(1183,12618036870511105556559),(1184,10330568534579856220180),(1185,131952670801969),(1186,2892057),(1187,25636610142),(1188,7674566190327542120583),(1189,114860497212369227316109380),(1190,562997785734127641),(1191,1117002668414541833),(1192,1139547611097014425),(1193,1387155418501259289),(1194,3383639),(1195,31435023117833409453539336),(1196,3383607),(1197,2547993),(1198,29138736037908),(1199,46732801155094),(1200,3416445),(1201,4612172460519632535612),(1202,25636380763),(1203,131401304367238),(1204,130857387319462),(1205,153937466564628),(1206,210014909112423),(1207,1153060609606951132),(1210,3837386685926659661849),(1211,27716730902),(1212,33853944816841031409844268),(1213,14610298740171107565634),(1214,1531274456680013844),(1215,3383679),(1216,3137917),(1217,1013428127551529110),(1218,959382182841196677),(1219,37783101313563761341857872),(1220,11363464594523139842073),(1221,1387154318519672857),(1222,1067452076055724084),(1223,1067469668241768532),(1224,16711590057),(1225,3407806332408837328219937369038873),(1226,990909030104211609),(1227,9445818456959444705440),(1228,1040455772629491847),(1229,127008760971375),(1230,2793793),(1232,3579091739247999860758),(1233,549499634189058140),(1234,210562987049040),(1235,810731505945059460),(1236,9445872513350387859624),(1237,65894242622850078675615876),(1238,1080990367829262441),(1239,3416405),(1240,12618036865012607639574),(1241,139104396001476),(1242,1544788004811014224),(1243,1040455773166575782),(1244,1071983710745862152),(1245,176478126587984),(1246,2531388),(1247,127008023060648),(1248,3449173),(1249,123709488251030),(1250,463918595274252313),(1251,463924093772152873),(1252,1139528367697461300),(1254,101715093651496),(1255,122060220735623),(1256,6308724774),(1257,2629943),(1258,2793753),(1259,3355836454),(1260,1819630178432040989),(1261,55617266225352479594938429),(1262,25994340200031293565616132),(1263,1387155418031357977),(1264,6198795141428650868776),(1265,1261030437598470149),(1266,1585320400316342301),(1267,21475221545),(1268,1855545175393943625),(1269,262470492037476332793191841836),(1270,959370087072440467),(1271,176473294159880),(1272,1819630178432000029),(1273,53332622835760),(1274,112713432350856),(1275,3416373),(1276,9445872508950931939516),(1277,4612068869479248314397),(1278,25692699239112873404039188),(1279,123151745261621),(1280,175924880678941),(1281,3579082728199984545812),(1282,118211594494087),(1283,3514709),(1284,8302016735000147902669),(1286,3383655),(1287,123314603042287727034376258),(1288,1139543212849635536),(1289,9335052421375286984858),(1290,1878051627853185044),(1291,1531270607113969684),(1292,270242367599198216),(1293,1010265461698437987236542169117),(1294,2547772),(1295,8389361724),(1296,3121461),(1297,1391681012522254396),(1298,1391681010844213277),(1299,25388807397082652290990086),(1300,117112082866324),(1301,124258572869796),(1302,905307647808536721),(1303,562996686222671901),(1304,3514711),(1305,3468379744108309430294),(1306,1679523),(1307,626465972009548977187404972179),(1308,7416419867933875028113),(1309,117112082432133),(1310,138555311251631),(1311,3579091739247999860806),(1312,68725986787357),(1313,25568886822),(1314,563000534983131174),(1315,124258841370820),(1316,8855455092055700259016),(1317,9187433413538822389784),(1318,32988906012708),(1319,20737048614),(1320,3375164),(1321,4026941478),(1322,10957834394281592782856),(1323,3449161),(1324,3121473),(1325,68727664812061),(1326,32039854985043498058162180),(1327,2629929),(1328,27917778992),(1329,1819630178902294557),(1330,72241841135667323954593926),(1331,122060220833942),(1332,124259109773476),(1333,83566977785880),(1334,1017933926403367090),(1335,2271904730338006202848682145497134),(1336,1076487318427402390),(1337,31435650401713008532832264),(1338,1017930627264094341),(1339,1387154318989631508),(1340,169328817643540),(1341,209460992057364),(1342,60479649857616),(1343,10921215642752396894246),(1344,7822320286348798533641),(1345,175930249445405),(1347,562997787882020937),(1348,1724930340168548422),(1349,2292174757820739162940200808988716),(1350,3137847),(1351,25703104550),(1352,67076517937190),(1353,900803498021822473),(1354,792315781208162599688567537693),(1355,1711498158918287452),(1356,959381083329470617),(1357,1135039062660972740),(1358,76171182140342292813521032),(1359,684615869347373080),(1360,1139514621721690274),(1361,3449129),(1362,515044718053547153251739172996),(1363,122060489285782),(1364,68725785722940),(1365,563017030140936221),(1366,4612235510914415722556),(1367,8191336262859966857351),(1368,1787976885251268612),(1369,9298240001319292731525),(1370,169328817643556),(1371,1878069772278399036),(1372,7140200496266596183360915615793181),(1373,959381083329708168),(1374,131407143289007),(1375,1540284404713824326),(1376,684600475916083224),(1377,562996688168976413),(1378,139103389196489),(1379,67076719624284),(1380,139103389196452),(1381,3440688),(1382,20804182054),(1383,1540278906014556182),(1384,1139534965237235890),(1385,12544222866021097578525),(1386,21475172369),(1387,1585320400987529245),(1388,11363577184513824161817),(1389,208915598639164),(1390,9334863232799689334808),(1391,15839420612),(1392,53332622934076),(1393,12545182136590219640870),(1394,1017921280006226052),(1395,1540282755446382662),(1396,32988906012692),(1397,1585329197751697481),(1398,175929444237353),(1399,954831846989602900),(1400,21475762217),(1401,1080925486777049109),(1402,68727664902204),(1403,563017030878797872),(1404,8389042214),(1405,1135039063399170237),(1406,76473044556786633429819545),(1407,8389402653),(1408,563003285909987388),(1409,1013428127752904905),(1410,1008928926910283980),(1411,65894242622850079749456006),(1412,14295834787),(1413,68310359903299754909147156),(1414,114860497212360430753120276),(1415,950367285595668612),(1416,936859236566245509),(1417,13154230309),(1418,117111478493331),(1419,563000536660877337),(1420,15385147574503101579341),(1421,1261048030589820948),(1422,210014909030447),(1423,1261030437330010129),(1424,1017933926738911410),(1425,126450682798133),(1426,12544222866021097775172),(1427,277331515939624790701357154348),(1428,1531305793096949828),(1429,1860055372158091323),(1430,99136086609449551411879944),(1431,270242367599198228),(1432,118211795779732),(1433,262463237855234218180017823750),(1434,563003285439946777),(1435,7416419867933875028103),(1436,13209264933140643504166),(1437,1445724207111176252),(1438,1711436584052219964),(1439,15385147560759206117436),(1440,34156213156237184021954608),(1441,34156139369260889183748144),(1442,114362699776135),(1443,3579051200253008257044),(1444,2531609),(1445,756683907134595081),(1446,3023129),(1447,3481929),(1448,2695449),(1449,6641507992001781465140),(1450,180871340654600),(1451,139103388934308),(1452,810742502202318983),(1453,4612172453919945277469),(1454,27716730918),(1455,436896997980028950),(1456,900799097895395409),(1457,34155733401264832295149588),(1458,154487894016080),(1459,3579082725447514095624),(1460,16980582641),(1461,1139547608345083976),(1462,2629913),(1463,3394583760612538630164),(1464,1134975282328608853),(1465,20892398829576),(1466,117653516034101),(1467,37783433282889047305846804),(1468,26389956968468),(1469,810701265482457140),(1470,122060220784775),(1471,391859901523271705),(1472,1002816059322052934992117514246),(1474,1085487370991116421),(1475,76171182090807096301387908),(1476,117112081981461),(1477,6491064351629503745803994167164934),(1478,124825649627337670323806215),(1479,120960574455941),(1480,117111948648584),(1481,562997787881807901),(1482,120960574963913),(1483,963862685744357416),(1484,89464347903039054343880729),(1485,8389361693),(1486,1071983720074371111),(1487,89464679944432381115809817),(1488,16711491737),(1489,15237519568823500070985),(1490,12544348967910376710169),(1491,9445872477612233072813),(1492,4612077878328240087065),(1493,7674633757517434462344),(1494,1720442135448969310),(1495,1121520014353989684),(1496,7674750865952830988453),(1498,136905372737720),(1499,15503769766),(1500,1013428127752904902),(1501,123709756727494),(1502,9482765988849933254824),(1503,25388475337674377253666820),(1504,4612068869479717904409),(1505,131957435981998),(1506,33551491928950896100589612),(1507,124825428261900238379884582),(1508,968371786755506323),(1509,279807698323500495343442067494),(1510,8818331890087829471368),(1511,6789217068524942598277),(1512,115465624150921100235956294),(1513,139104395616420),(1514,1153045214095081632),(1515,238051851206697),(1516,136904700715105),(1517,47834460495897),(1518,29140413874205),(1519,122060220833990),(1520,1080990368634101844),(1521,132506654990534),(1522,127008760733831),(1523,9482761497890326970464),(1524,959382182505652377),(1525,1022420481855627428),(1526,1022418282630906004),(1527,968391031027835033),(1528,21542846558),(1529,508963389050421265),(1530,34155954825245761330159633),(1531,1040445876621869191),(1532,990911779084845262),(1533,131951059410985),(1534,1080995314088083621),(1535,8855121781692070961176),(1536,1720497661390233703),(1537,132506319429833),(1538,562996688168853533),(1539,15973802182),(1540,959382179284066437),(1541,25636610158),(1542,138553900974141),(1543,138551887462461),(1544,102770058275970783923052564),(1545,8892366584155731239077),(1546,68725987065948),(1547,6510305365),(1548,20804460563),(1549,20803952659),(1550,193520556793885),(1551,193520556793941),(1552,436900847076155412),(1553,63140865403075485482535979445863735342),(1554,9335119974269850337366),(1555,63778511735538739764674694),(1556,13208337187768711561257),(1557,9187519004481194483847),(1558,7674777890300112208007),(1559,1139527817807634633),(1560,990909030104211589),(1561,136354408882380),(1562,1117010919182401686),(1563,7379454317793766481929),(1564,210027525054511),(1565,1441220607818833937),(1566,911199133069589422702045438032),(1567,1585329197751640141),(1568,1261048030589820950),(1569,128452537793668148296753200),(1570,1585335794821406800),(1571,208924121587772),(1572,208915598762076),(1573,118211393142934),(1574,208915598639163),(1575,136353871487108),(1576,210014908588079),(1577,9335034403677772824780),(1578,1040453574143418569),(1579,1139542110049312935),(1580,139104865665109),(1581,1261054627659587589),(1582,1139534415078768836),(1583,999917328065396900),(1584,8191322751511731183749),(1585,7748142940296344128765738736795692),(1586,130857387614409),(1587,2621629),(1588,99135754491495030974652441),(1589,1720568579890094159),(1590,108312969494662),(1591,10920940888539839766533),(1592,940944446718709459338985570348),(1593,1040449725718405270),(1594,76170185763930494244798588),(1595,31433842382078812268691464),(1596,118207567093831),(1597,25636487227),(1598,8486484173537817460935),(1599,65894390187793823386845316),(1600,1153060607929049303),(1601,21475860539),(1602,1819512527466668073),(1603,981902380337037398),(1604,468400752277372936),(1605,16644022333),(1606,3547196),(1607,1531274456948449348),(1608,33249297426088229769650198),(1609,32987026718728),(1610,23690330206),(1611,7382745136),(1612,1139540462862303419),(1613,21542944862),(1614,10920940922624901677064),(1615,169330495365149),(1616,1117025213370474697),(1617,138553499295951),(1618,1153060609002537147),(1619,26389956952072),(1620,210014305001551),(1621,1589821251701121029),(1622,129756667912356),(1623,14942340134597927993410),(1624,14610298741271156064322),(1625,436900846605934617),(1626,99136086636478846428848196),(1627,1117003217700716560),(1628,15503769639),(1629,1585335794821480477),(1630,154487894032464),(1631,8523395679381877997718),(1633,1878068121400131637),(1634,153933305790469),(1635,7859209291242790887558),(1637,968391031363379333),(1638,68727060791341),(1639,118211594543302),(1640,118211594543305),(1641,309517049860838085356178350126),(1642,767548819398301244209412349958),(1643,1040455772025454726),(1644,2302000),(1645,968389381893922896),(1646,114362699792517),(1647,12544348973408069525524),(1648,15090882344060360769542),(1649,959382182505652371),(1650,468430989316923400),(1651,119697677108564914904727598),(1652,3579091739247865643028),(1653,16712081633),(1654,138555311235258),(1655,8523395679379461947524),(1656,1017910284151734405),(1657,1135044011402985656),(1658,131957436063918),(1659,117111747141780),(1660,21475860533),(1661,118211593625671),(1662,122060220711091),(1663,170431214927919),(1664,421967749342159459622477478531062644752388),(1665,1711436586065690677),(1666,557137400726875964603970633879),(1667,8191322731717166416004),(1668,1035950524204638342),(1669,7416419879479216906373),(1670,9335178533710866424028),(1671,1139534415078654100),(1672,25637544058),(1673,68727060586549),(1674,5387052824449413554269),(1675,123709488251033),(1676,20804182038),(1677,132504910069924),(1678,7821982490538894065717),(1679,563003286043926557),(1680,6789217058628868120709),(1681,7342560826347343609896),(1682,63778253305456582278062212),(1683,175930249486384),(1684,69521167673658758919274630),(1685,8486470663288422318214),(1686,1035946125218201747),(1687,828750302635163783),(1688,101165338599559),(1689,13208377720165357969481),(1690,210014305050718),(1691,118210989973599),(1692,7932928701997742358663),(1693,1387177408264028180),(1694,4538335942979625869334),(1695,37782141979247900094545940),(1696,1121527164602957921),(1697,15839584420),(1698,15839584452),(1699,15385624957713340080188),(1700,15503507527),(1701,118211795796118),(1702,120960574890132),(1703,7859128219301800099880),(1704,139104932995256),(1705,136905171460193),(1706,10810269458237556883522),(1707,14130714927699797540944),(1708,120960709206212),(1710,1860034480363323414),(1711,34155954825252360077754390),(1712,3579091739248268337174),(1713,1585320401322975249),(1714,1540278906820018201),(1715,122060220833927),(1716,137454457340082),(1717,995412079304810661),(1718,127007083225174),(1719,3579051193653321211926),(1720,120960574963845),(1721,68725181480989),(1722,124258304163973),(1723,8389304349),(1724,139104396001444),(1725,7268863942938726662278),(1726,981901280825409620),(1727,1153060607123661005),(1728,131957436039345),(1729,12544222866020157857817),(1730,13208364209916567166983),(1731,4169459613798484222000),(1733,8818579612809165349060),(1734,1860096054021251154),(1735,62129319952425),(1736,9445818456959444811977),(1737,1013431976714698897),(1738,15168209059),(1739,15053034108739421585474),(1740,1062973768954380456),(1742,140754199945369),(1745,9335174030110164943016),(1746,563010433071169621),(1747,15089819494550180372486),(1748,1387155418031472669),(1749,981897982155882520),(1752,1040449724913057928),(1753,1013427027905642644),(1754,9187325324955051303045),(1758,227055460081689),(1759,102266997989525),(1760,210015110307927),(1761,1040442027995627655),(1762,1013428127148482695),(1763,25636487219),(1764,2793783),(1765,235846922043400),(1766,22541666254865),(1768,117111478452371),(1769,15503753380),(1770,1261030437329993745),(1771,139104396042404),(1772,950360688592978068),(1773,117111948648646),(1774,262470492295739760873408970758),(1775,9150490364358582894632),(1776,3468379744108309454855),(1777,139103388999853),(1778,118211795820692),(1779,117112149975204),(1780,1139534964297474181),(1782,990909030104375444),(1783,1067465825119142024),(1784,1139548160853287132),(1786,1153045214430617760),(1790,237502900961340),(1791,1139534415213011092),(1792,123314344747336099095494722),(1793,170428396429350),(1800,66498779337645340180627590),(1801,170430141087763),(1802,7932928713543084351635),(1803,1080943081916342345),(1804,1134986277444886544),(1805,210027525554198),(1806,1080973868241920017),(1808,51177002013391246151768800441105793030),(1809,61147003104704681136571173945312116802),(1811,1711436586065559597),(1812,122060220457095),(1813,122060220211335),(1814,127008694263955),(1817,1013429776952729733),(1818,1022438075987951764),(1819,262463237744553761983627837444),(1820,382838957232504857),(1821,9298059812248247607377),(1823,3137596),(1825,3434695890949053640360909298373685142750380038),(1826,124258304303237),(1827,34156213156237184156114992),(1828,111225344864159682557190192),(1829,210014103674967),(1831,1008926177124515936),(1832,262470492037476332790507159556),(1836,77380587570810235804811452),(1837,116551789518869),(1838,549710364806472495737670254724),(1839,1819512527668027438),(1841,12685050031),(1842,1040455773166313607),(1843,119687567288493311217205314),(1844,13503521126143398363185),(1846,990909029500002437),(1849,130857387704455),(1850,1720443784716410974),(1851,170431214952489),(1852,210015110439015),(1853,175930249977901),(1858,1585320400853270605),(1860,616566079173800146065191190732),(1862,123709488275609),(1863,56494056017969720086977076164397555733),(1864,53332152991766),(1865,1139534415213011140),(1866,1139534415213011077),(1867,1842030525804879918),(1868,1860043277261791305),(1870,262472608284849956897687650308),(1871,3837251556495415623705),(1872,309517049676330112222436499502),(1874,89464347903039054343864345),(1875,262474118076930293647676858374),(1876,508963389251969097),(1877,60479649800217),(1878,14094924823110083207238),(1879,15385147574503235821645),(1881,13208422760010325221414),(1884,1950091627557437481),(1885,1040455772025315463),(1886,756651469326983189),(1891,15089819494548301324294),(1892,1387137825308483604),(1893,83568588398613),(1894,210014304976943),(1895,1080990919329956006),(1897,1117019159009239113),(1899,1134975281522974741),(1900,13208364209916567142441),(1901,9445872508950126633136),(1903,175928101806101),(1905,981897982156111924),(1906,1135026966690889852),(1907,9298172442926567202940),(1908,1035947774888738918),(1910,98966247743509),(1912,981897982156013608),(1913,1711436585126035509),(1914,9445818463005819134127),(1915,114859316620739711664037924),(1916,1585329197751697425),(1917,92367365840936),(1918,8264952076524132671509),(1920,8855247886883912065045),(1921,88520954478620),(1923,8486466154740724072582),(1925,463924093772177449),(1927,69287733488148979809861342941117825030),(1928,119860593524764),(1929,13208377720715449483311),(1930,210014909112367),(1933,1720550987703746607),(1934,126455716831366),(1936,136349643087893),(1939,139103388934313),(1942,1085494518957334694),(1943,187472571211796),(1945,53332153114649),(1946,1117023562760503398),(1947,129755862343813),(1949,508946891745181713),(1950,21475762223),(1954,1135039063399170225),(1960,9445818456959310471328),(1961,5608373195095872544792),(1963,5608373195093926363160),(1967,21475762193)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2588912 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x169c2d688750f19 0x21be10f810d0696 0xd444c98cd70f19 0x1e5c4c8886f069a) (w 0x87c1a5834f17d2 0xf6c1f083e7190e 0x335a437c10d07ca 0x26441a6887586a2)) (q (w 0x1444788487b821a 0x21bc3b48c530ed6 0xf941f083db07ce 0x1d6c0d64885821a) (w 0x11f409d81391bba 0x12c46af853b0a72 0x1e341bd81e5110a 0x1ccc437876910f6))) (q (q (w 0x321c1a0873b1322 0xf941ed83e107ce 0x3c420d6c21f021a 0x1dac0d687a71726) (w 0xf841f38c870006 0x1d6e08683e507b6 0x393a437cba110d1 0x3aa43c6487b98ba)) (q (w 0x321c0d6882710de 0xf941ed83e107ce 0x209c43d821f021a 0xf6c1f0834b07ca) (w 0x1d6c3b4810d069e 0xd2c1a881ad10fa 0x2fa10fc8df021a 0x63a05fc5470352)))) (q (q (q (w 0x14fc0c7475b8a86 0x21ee31884c0904f 0x21f63a386e71715 0x12ba442ca471535) (w 0x43c50b49718242 0x25ce4d789f71b52 0x264e33a8a5915d9 0xb2c319863916ed)) (q (w 0x258477b42cb8e3e 0x2e044ec471f93ee 0xc8c338499f825e 0x1104283855a9397) (w 0x201e04188068a0f 0x2e52505c39717c5 0x353401f8365161e 0x291e1b28b0e942f))) (q (q (w 0x4dc55a8b4902ad 0x2d262e8857a950b 0x2932523ca471451 0x16b46c34a4d863a) (w 0xdec0bd4b77851a 0x60c325417b83ca 0x2ece1468d269707 0x1bc0f5802702ad)) (q (w 0x10c01f84ae9983 0x8bc2ff4cc9890e 0xef61de84d09a4f 0x133c26f842b04dd) (w 0x132a215c48719de 0x13426a6c59d0862 0x32726adc42d0862 0x3aec66b4c9d8106))))) (q (q (q (q (w 0x2ee61cb8bb89abf 0x666069819901ad 0xb326c4c51d1ea1 0x338a6cdc101064e) (w 0xfac1ae4ce38916 0x367e29f8aa686bb 0x368622d86a10acd 0x25c26d4c54904dd)) (q (w 0x187c325497186ce 0x28a4321857e9b5b 0x4742564daf86ca 0x18e43394db78916) (w 0xd32339cb5b0c66 0x2ba25adc03f01ca 0x1a4a6dcc2ab0202 0x25fc36889470836))) (q (q (w 0x1cf401480f9009e 0x2934574830b0a26 0xaac5298a1f0672 0x29361918db90cb2) (w 0x2cc249840b0b05 0x124e42789928167 0x264e4f38caf0e25 0x2d7a052c0a51015)) (q (w 0x30bc63f88af026e 0xf1c3d383050916 0xdd4415886b00b2 0xe4443488ae96bf) (w 0xf5404f8b5e9b77 0x22cc2d4888d06ca 0x2d7e2288ddb1b76 0x11e461783ff15bd)))) (q (q (q (w 0xf163018423078a 0x4dc29a8d3d1345 0x235c2128a67115e 0x12ac61780e109e6) (w 0x24c3d3848b1ba2 0xd941e8882f013e 0x180c45985a9111a 0x109423c48d78a9e)) (q (w 0x22bc2778c551347 0x180c1e288d710d2 0x2d7c41580c50a9e 0x14b472e43c59156) (w 0x6bc0968c9714e2 0x22bc1488e65054e 0x15dc35e88690bc6 0x223445d88b31aa6))) (q (q (w 0xf141d285ad0b4e 0x153c453886b018a 0x52453340c59056 0x39943d38a7d0a5a) (w 0x1af443485e3115e 0x22ec4598d530aee 0x112c2d685a7111a 0x31fc1c58010878b)) (q (w 0xd94265830511af 0x2d7e435848709de 0xd9406280a507a9 0x22cc2d4888d1532) (w 0x202a052c38d0846 0x2bf46ed80c508b2 0x29445985a9111a 0x2e842bb856c814b)))))) (q (q (q (q (q (w 0x3b8a062c8bb10d2 0x2941b28305108e 0x22ac5af88af018a 0x17c0758c26814b) (w 0x1ea46ad8d4d084e 0xe446a98577176e 0x22ec301886b00bf 0x29f43078c96818b)) (q (w 0x11405686ec81d7 0x4a477681730a0a 0x10dc46b8a131096 0x7541ea85db0cfa) (w 0xf9c1b4809f1e6e 0x132c266818f0292 0x11645689c910d6 0xda40ea88d718bd))) (q (q (w 0x1234247834f158a 0x14b402289cf0c86 0x16a444689cd01d6 0x22c406288b3105e) (w 0x22ec328864b0d3a 0x2b6301886b1392 0x22ca052c3c50149 0x16b42d488ab0d1e)) (q (w 0x22cc2bb823e818b 0x7e40e640eb8b4e 0x29423c85e1045e 0x29600586030a9e) (w 0x3cdc0528d051161 0x299c2658c5519a2 0xf541fe8ba110d6 0x3ac4558367013e)))) (q (q (q (w 0x2962438d711992 0x2941e884df11ad 0xd9c04f83d507fa 0x35c466480eb1156) (w 0x3b8a052c48710d6 0x3ae26f842507fa 0x235c10e84071959 0x137c07583cb07aa)) (q (w 0x1944243886b0956 0x3846f240eb86ca 0x359c5338d070253 0x96c6a2417390d6) (w 0x31445981db06ca 0x5cc075888d0b52 0x3ae1b58db2818b 0x2aa20b9c0811911))) (q (q (w 0x16a459c41cd909e 0x19420fcc5e503ca 0x9ce325869d04e6 0x1bb60a381410f4d) (w 0x122c6af80610f4d 0x28a413348478c86 0x354c2bb88471abe 0x2e8413988b10dda)) (q (w 0xf52423ca3b04cf 0xe7c1b68e6d07fa 0x357c6a0842d1dc6 0x211c32184870912) (w 0x9cc458865102c2 0x99e133800b1742 0x2d021b6c08311a1 0x190c3534847851a))))) (q (q (q (q (w 0xe44328863b05f2 0x22cc41784348d4f 0x1cf4506897f0d4e 0xa340fd80ad067a) (w 0x22f44e48b691172 0xca221ac4951156 0x32a41448285152a 0xcf419c8c3f18f6)) (q (w 0x1ed43a387a10ffa 0x22d445387b90f6e 0x123402246a7982e 0x15cc56288d70a92) (w 0x272443583750b1e 0xf9a022c495015a 0x33c42678711091e 0xba413f880b025a))) (q (q (w 0x1d1c398833d1ebe 0x15cc0ee86931002 0x163c2ca86370c5e 0x162c54786928e23) (w 0x1d422c5c6370c5e 0x1c3a209cc3f0826 0x31ec6548289070e 0x1e643a3897f067a)) (q (w 0x305c78984130f4a 0xe1c2c58710870f 0x22cc41786a7008a 0x2b400188b5114e) (w 0x2e843258b691172 0x27244558435111a 0x21ac02f88bd092a 0x22ac24a89c916d2)))) (q (q (q (w 0x11645e8575117a 0x299c2a488d7099d 0x299a02fc48709de 0x14b429a88af028a) (w 0x22c445c85a91102 0x2da445981e504e6 0x223402288ad117a 0x2f6464b40ad85f2)) (q (w 0xa3413988b10a6a 0xe1e45e8b691172 0x22bc639815b04cd 0x22ac17c80ad070e) (w 0x19444468045115a 0x20346b887a6815b 0x17c5028cd10292 0x22b445e848710d6))) (q (q (w 0x20aa02fc8ab008a 0x20aa0adceab15fa 0x22cc4a882678e32 0x22f402f88af10de) (w 0xe1e5d788b1015a 0x99e0fd89cd04cd 0x22c41c3882f02b5 0x17c457886f175e)) (q (w 0x22ac02288ad015a 0x3aa43fa4045917a 0x391a02fc045117a 0x1a6c45c85ad051a) (w 0x22cc6a9864b0bc6 0x14d4022888d00be 0x99c459405f917a 0x22f4328805f10de))))))) (q (q (q (q (q (q (w 0x1bc43e87a480bf 0x255c575884b050a 0xd346b884f3054e 0x132c096814906ea) (w 0x29f4296818f14ce 0x121c45a88a710d6 0x114225805f115e 0x20bc0fd81b1015b)) (q (w 0x2da445c85a70b0a 0x12620adc8bd008a 0x31ec31889eb06aa 0x1e644d7897f12da) (w 0x156c14482850f36 0x14dc60b85a71682 0x6c622585e514fa 0x22b445a88a716f6))) (q (q (w 0x105a133c04502b6 0x14943fb42a7861e 0xe1e2a783d908be 0x3b8a209c46b1db5) (w 0xe1e1508413070e 0x189421ace630c01 0x104c1c383e31cb2 0xe1e2c2854f0542)) (q (w 0x202c2268b650b11 0x3bb4282898d070e 0x1a6c2cc882b1096 0x22b445e82671172) (w 0x30f20adc04502b6 0x5646c18353076e 0x1e7c37389af0fa2 0x141457587a50f36)))) (q (q (q (w 0x112c0ad88b31dda 0x99e0a7884b008a 0x12ac4068397199d 0x2ae21c3c487117a) (w 0x1d1c4bf879f12ca 0xee43af8755169e 0xe1c1a98cdb06ea 0x121c1e280ad0bd6)) (q (w 0x229c0a78267115a 0x56c45981fb116a 0x112c02f88af117a 0x2e84415884b008a) (w 0x52468340ad9172 0x1c920adccef0296 0x2b2133cd8306a6 0x99a056c8bd16d2))) (q (q (w 0x11404188bd0d8e 0x1b1a133c0ad111a 0x2b444683878106 0x109c21a43b7808a) (w 0x31dc13f86250c5a 0xd4c20b85830382 0x16ac4c683b71b06 0x180c34d82670b0a)) (q (w 0x11404183a5117a 0x3bb424a80ad111a 0x22e2133c84b029e 0x3bb42828267116e) (w 0x22340228083029e 0x255a133c84b015a 0x299c265812d06ea 0x224453943b7890e))))) (q (q (q (q (w 0x112c1db852d100e 0x11404188b90b5a 0x22bc056888d090e 0x2c09343b780be) (w 0x22b45b483b68773 0x23ba133c8bd04ce 0x20ac37683b78242 0x99e02f88af04ce)) (q (w 0x22a44068da90955 0x22f4243826714ce 0x22f202fc05f115e 0x112c423426796d2) (w 0x16ac13388b9105e 0x114056888d1166 0x212c02f88ad0a0a 0xa345ec8b4084cf))) (q (q (w 0x2da445c85ad0896 0x17c456850504ce 0x223402288bd1096 0x1ecc59c4045815a) (w 0x51417c405f8e62 0x1145d788b0815b 0x1d1c541884a808b 0x22cc0228e751002)) (q (w 0x2b6a133c88d051a 0x10442e280df09fe 0x1d0c4b087d10c26 0x212c4278a830e7e) (w 0x1142a788b5114e 0x16a4301882f096a 0x99c446828d1166 0x2c7c2288cbc84cf)))) (q (q (q (w 0x10462a58da8878b 0x1a4c400805f0ff5 0x104e29a883c80bf 0x16742cf80630d61) (w 0x25044ea897c886b 0x11ae5048ee288bf 0x39426684e90c91 0x3a432440e581c2)) (q (w 0x12b425784e30856 0x10ae2bb848701ca 0x9bc274c5d11a89 0x162e304855a8aeb) (w 0x2d4a2ccc53f08d5 0x367c41384ad1ae2 0x121c5dc846b0a2e 0x1896006842a88d7))) (q (q (w 0x18b603c806f0d5d 0x2a9a353c3fd0a51 0x213c50f46b1828a 0x190c54d46c789e6) (w 0x1c4651483650ddb 0x1794506897f17a1 0x1d4631886928e4b 0x1d7e2a4854b1dc5)) (q (w 0xf2a015c02b14b9 0x1e7e277836511ae 0x1e9e24c802b0939 0x18d426583750b1d) (w 0xe4455e47b788f6 0x34922fec5fd0bfe 0xd5459247f5813a 0x22604489488fef)))))) (q (q (q (q (q (w 0x154e29b84390aa5 0x1262405c5771cc9 0x1262406c107068e 0xe7426748479bba) (w 0x11f429787a690df 0x21f60908c088f4f 0x29ca2ccc5430b31 0x133c26683750a5a)) (q (w 0x2236352864a9103 0x19ac325846b0d49 0x314455446b808a 0x18dc2c785a7014a) (w 0x1fec39887b305d2 0xdd409686931002 0x121c2658a6704ce 0x192c35288b90cb2))) (q (q (w 0x22cc41780450cd6 0x121c352859908d6 0x29632580450cd6 0x359c53380e10699) (w 0x305402240c597be 0x299c0a4834c84cf 0x1d7c4358bdf1ace 0x11ae0ca84af06e2)) (q (w 0x114425850b04cd 0x29432586a11162 0x13cc50f40a58a5a 0x3143638d7084cf) (w 0x114243886b014a 0x2f22052c48708d6 0x29445d417982f2 0xee600983b8814b)))) (q (q (q (w 0xefa235ccb11181 0x1c521aec3c106ba 0x16662438d71018a 0x1b140878a7715a5) (w 0x1b1e3cd89af0f4a 0x179402f862f1795 0x20be13d85fe8ebf 0xdca435c5771e4d)) (q (w 0x210a448c03d080a 0x374a459c8a505ee 0x86410e85a1078e 0x18647a243c78aee) (w 0x19ea45bc59f0446 0x30dc0aa467b8a6a 0x1acc3df85c89283 0x12741f984dc8b93))) (q (q (w 0x124453643f3893e 0x252619188528d67 0x75c2be825d05c1 0x15fc11f834a84bb) (w 0x87e10f876c92a3 0x220a3b6c95103b2 0x1234568410d821a 0x441b785809107)) (q (w 0x27bc576458183b2 0xcb417049518106 0xc41a432d83ae 0xc44b497d9066) (w 0x43c178498d912a 0x9bc2bd42f1945e 0x243c23e89fa9393 0x2756480893910be))))) (q (q (q (q (w 0x12ba4f7cc591205 0x374a517c4890772 0x15dc13789c90bbe 0x102c2028d448bbf) (w 0x2cb43ac86068817 0x20c441f8a9317fe 0x1d645fe80d28eb3 0x19a23acc5e31052)) (q (w 0x334a51dcbc30472 0x3abc3ff83371e2a 0x1e2c3c18a310e8e 0x14747784a6d8cb2) (w 0x2c440ed4a738a2e 0xd341a583d094ef 0x2a3e23183d49507 0x2a664f1806d0d5d))) (q (q (w 0x173c6a28d6b1bad 0x203640684a29553 0xc8419b82470cdd 0x145c28e87dc957b) (w 0xcdc52c8ada95a3 0x6e45ad4a598646 0x1ac62a486b095a7 0x209a0bcc2b902f1)) (q (w 0x6ac1984827891a 0x1bf668986fc8663 0x172257ec3971a99 0xc9c17845c98b66) (w 0x7b62da81ec85e3 0x3b3a588c5a71745 0x16ac64e4b1f8aee 0x4f6145813c964b)))) (q (q (q (w 0x5ea16cc2d90d19 0x53c4a0417b8b56 0x2cb60818d3e9283 0x388259cc1331981) (w 0x312467343438686 0x2d6e0038cd496a7 0x2d7e42181091179 0x125c7798b130e3d)) (q (w 0x125e18e896106a6 0x126424e8c490055 0x2c4e1b084e88057 0x189c2cf826d0e99) (w 0xae757802a84db 0x19c25bdc011043d 0x31c25d1c65b09ae 0x1d1c2818659157a))) (q (q (w 0x2ebe3fc89611002 0x5640ab81331d8d 0x32c41eb862d1793 0x11047424bcb8a6e) (w 0x1adc763892297a3 0x248e5e4807900de 0x26225ecc1371341 0x51c3d14989864e)) (q (w 0xbfc1744bfd8282 0x26de2bb89b685ff 0x2a6c5f1c39b17c5 0x101c244834f002e) (w 0x15dc25984af19c6 0x2d245f1801697ff 0x1de44554b498aee 0x2f8e71f86929157)))))))) (q (q (q (q (q (q (q (w 0x7640e9807104d9 0x35146a185770b3a 0x9b63c882e480e3 0x55603b810702a9) (w 0xac43198abd11a9 0x6ec5ea42e58566 0x150c2b441bb8a8a 0xb941764c0988ba)) (q (w 0x8c2172c00705d2 0x15142cc42318a82 0x2a9c096830a8a83 0xa6c71c8904984f) (w 0xd841ea821d0afe 0x123c04983e08537 0x235c5818cdd07a6 0x309c773829b1dca))) (q (q (w 0xaf417c82ab1116 0x151432887c5029e 0x15ac1fe856e8537 0xa6e14d88b29607) (w 0x386a25bc4b71921 0x1ee43da87310ffa 0x30de3e2830a984f 0x15141558a67025a)) (q (w 0x229432882f3117a 0x1dd41a1849e987b 0x11ec1ba87250e36 0x4bc09984cd09a2) (w 0xaac2d3895f025a 0x315645e8b5f11ea 0x3b9421a840901ad 0xe5c2b48bab0bfe)))) (q (q (q (w 0x13342688e330c86 0x56c04b81ab1b3e 0x4b44af40d79116 0x241462a892901ae) (w 0xa6c17b8603187a 0x22cc17988bd0a8a 0x329a06bc8a50ca2 0x241403f829116be)) (q (w 0x24e406b8c3d1042 0x22cc14d88f519d6 0x194417988bd05ee 0xaac61b407f914a) (w 0x22cc09b82f3117a 0x2294328807f1226 0x35e2038d4480ff 0xba431c8d491ac9))) (q (q (w 0x1b740ee895912aa 0x20c09b815716e6 0x210c03f89c51252 0xa6c2a78b828537) (w 0x34442cf429b8ca2 0x2e0e28e8ee4886b 0x1b3a3efc09d0fbd 0x794146875f0b86)) (q (w 0x1b3e39685a90bca 0x60e32581830ca1 0x1224773475f8a9e 0x371a3c4c789095a) (w 0x25fc2d182e90bc6 0x1ab439e81dd12b2 0x1474772838d067a 0x4dc03f828d0a2e))))) (q (q (q (q (w 0xa6c47a875f1086 0x30de16b868e9757 0x7ec17c8bab0f12 0xa6c47a875f00fe) (w 0x79436782ec8f13 0x4dc3c489291757 0x1e263af884300fe 0x2e0a4e1c12d1385)) (q (w 0x25dc29685990a2e 0x7e44948bb91386 0xcf439e8959141a 0xa343c48913090e) (w 0x24e20fcc07f1116 0x2f9c325478999d6 0x19442a781f91387 0xe44321887283f3))) (q (q (w 0x1fc0fd863b8c76 0x18cc36782e690e7 0x1b3e2f285a900be 0x39c0d04b8383ca) (w 0x2e413d876b0346 0x168458f859f072a 0x29c205cc5770356 0x1ea42ce80e79abe)) (q (w 0x2e40ee86c306ea 0x1fc0fd85771c8a 0x7e4482875f1086 0x21fc410852d0356) (w 0xbe44898137027a 0x2e0c494865110e6 0x24143af884303f6 0x270c03f860303f2)))) (q (q (q (w 0x76417c40b98a9e 0x686328815b1ba6 0x68e0f285e500bd 0x377432f81a11252) (w 0x31a41df843b06a6 0x4bc2a284d106ea 0x222c499812d0266 0x1e242d6808303f6)) (q (w 0x1d7403f875f1086 0x2e447a829b1226 0xbb20fcc1f9120a 0x2eda1dfcb9f0e4e) (w 0x79449481a10b62 0x7e42a283bf03ba 0x1d743c4828d0b5a 0x244c04181fb1116))) (q (q (w 0x210c05c88f50536 0x24e205cc07f0ebe 0x2e43a28ceb15e2 0x145c5ca407f80fe) (w 0x190c66b40b98912 0x1b9c3d2867a8343 0x941f941f98dba 0x14d45b88ce88537)) (q (w 0x1fc49d45a188fa 0x1e8456b88628e4f 0x1d7e328893a8ebb 0x2afc72583770b5d) (w 0x25544bf8e7711b6 0xdde3e487bd12b2 0x16bc1d88a31157d 0x236c07d82090e5e)))))) (q (q (q (q (q (w 0xc6472f8c8511aa 0x1ad43de82c50622 0x1c6c38080fd0222 0xaac6f08da706ee) (w 0xb0a1d8c53508fa 0xddc39e83b1040e 0x11f41558de11b4e 0x247c47089330a6a)) (q (w 0x22942d088bd0e4e 0x1ffa161c727123e 0x354c2f186970eba 0x24ec393891f0a6a) (w 0x20844028a3886ef 0x1d1c3d08ad515ae 0x23d434b88010ffe 0x24a44e385ab0b0e))) (q (q (w 0x210c09682f506ee 0x14d449d8f33089e 0x22941618727123e 0x24ec393888c8587) (w 0xb0e16183b18c06 0x335c1ec800b170d 0x335a2c3c5770f52 0xa6c10645af873e)) (q (w 0x256439b8a071c26 0xb2438d87210e46 0xaac36481e513fa 0x14d4519429b88fa) (w 0x794393891f08fa 0x3c3c3948e768ebb 0x1d7409c847d0d92 0x24f23c4c2ab11c2)))) (q (q (q (w 0x26bc51887f71cce 0x1e2473b87290e5e 0x2384499875d1562 0x11f4393891f0556) (w 0x36b41e541c5838a 0xdd41bd88f50ebb 0x15fc2c185730b26 0x24fc700849906a6)) (q (w 0x1cbc4d787b51462 0x369c73b87290e5a 0x238449981c1038a 0xec449c82c31276) (w 0xaac36488a503ca 0x11f4393891f117a 0xd5419d8bc6838b 0xb2438d829b06b2))) (q (q (w 0x23844998ed713fa 0x1b2445281e50586 0x1c9c48f88bd0556 0xa6a19dc1c508fa) (w 0xcec09c80fd02f6 0xaac16188a5038a 0x14d443641c5917a 0x3f4164871b12aa)) (q (w 0xa6e1558727123e 0xcee3938535123d 0xf2c3c4c61b0c95 0xdd43a985a311ea) (w 0x281c24e84f515ce 0xd4c38d872312aa 0x11f449989fd0592 0x24ec1558727123e))))) (q (q (q (q (w 0xa6e494829b0676 0x1d4e45e81dd1dae 0x19c1d583d111e9 0x255439b8ae7041a) (w 0xd4c38d87210156 0x3b5c4fe82c90536 0x11f449d82c30ea6 0x714494833b0556)) (q (w 0x229445e83b11272 0x350a106c727123e 0x8340e08d53047a 0xec449c81c51252) (w 0x71649d8727123e 0x247a106c3771251 0x168211ec7271e66 0x1de4421429b81e6))) (q (q (w 0x7160e2893b047a 0x155211ecb711341 0x25543cd8abf075a 0xb0e29a8775135e) (w 0xea41d989b5157d 0x14d423e82c30932 0x71449980308587 0x23d45b882c28063)) (q (w 0x5b2161c727123e 0x1c9c48f812d0536 0x7140fd88b31086 0xb0c053823d1276) (w 0x247c23e85350062 0x2f6c42181c50e4e 0xc44c880448063 0x2f3a018c1c51276)))) (q (q (q (w 0x24320e2c87d0c8e 0x286a11ecded1c22 0x1ce435786b71cce 0x51c0a0876a8537) (w 0xcee17a893a8587 0xdde24485171329 0x377219dc33b0ebd 0x128c24e847f0902)) (q (w 0xeb60a38b368757 0x2e621d8cb711209 0x16421d9cc8511aa 0xc2a23fc5e903c2) (w 0x3022aac3150562 0x1b0c08b40c1826e 0x55c0a9804b009a 0x12e0008005026e))) (q (q (w 0xbb41748053159d 0x12c36e895912aa 0xa14191822d0da6 0x30473d833d0672) (w 0xba2025c1370aaa 0x14e4ac8955159e 0xf5a060c84f0089 0x25842e284151746)) (q (w 0x338457a8dbd00a6 0xce4319873d0e7e 0x22d402580c10616 0x12e09b8045114e) (w 0x11f441e8a6d0981 0x16c46e940c1826e 0x3a940ee81c1176e 0x20c52b8aa3041e))))))) (q (q (q (q (q (q (w 0x9cc025882a845b 0x12c67588b88097 0xa6614f82988097 0x35ca14fc51114b1) (w 0x294456884b109e 0x12e022804b115e 0x11432c8a5b1095 0x2d4a022c04b1162)) (q (w 0x55c07b862d1e7a 0x1d1c373896102a6 0x12e57587a50f36 0x2962558a171bcd) (w 0x16863218a75161d 0x19ea2d8c5030095 0x17a639e87450f42 0x2a6c12d83ff14ed))) (q (q (w 0x211a33dcdd31a8a 0x1eb432446c3935e 0x8b43e740ef81de 0x112c6a985e3060e) (w 0x2eba324c5ad051a 0x3cf438746d38f82 0x3334655804b11c6 0x258462687a50e8e)) (q (w 0x2c9a025caeb0f36 0x281c3f8866d1c4e 0xe9c60a880d0a62 0x19641bc837f0882) (w 0x1e4458e87128e43 0xc844d7897f0756 0x2ab43cd8799062a 0x1c82389c659188a)))) (q (q (q (w 0xde41bf87130896 0x1e6461f87a68e27 0x14cc3c18955135e 0x1c9e21c85588e43) (w 0xd1239cc3230671 0x1f4a3a9c4c3198a 0x11445d475f8266 0x1e0e21788fe808b)) (q (w 0xffc3d3c423190d 0x1f0603183d08f7b 0x5a3e4c11d18e9 0x174a3adc8270eb6) (w 0x306408a47cf8aee 0xa40e386f70daa 0x1b5609b87ba822b 0x1bde4f58285164d))) (q (q (w 0x7123e9c14710dd 0x244697415d82ba 0x201609f821e838b 0xc4482480d838a) (w 0x140c24e482b9226 0x6d608481b4908f 0x28a4534803f15c9 0x2f140f6484b86ca)) (q (w 0x26843188ac6909f 0x28946cd486d8a6a 0x7a4432826a90e7 0x87a132c2650be2) (w 0x9ae6858e15075a 0x2cc2432c38f0795 0x14fc6c8487d9af6 0x222e19d884290ff))))) (q (q (q (q (w 0xf82453c50315dd 0x42447d48ad8066 0x15f41b585e0915f 0x1372458c5771ba6) (w 0x1b462d8c3f01ee 0x1b843d08cdf0932 0x1cfc3a08745135e 0x351226ec50308fa)) (q (w 0xd9472282d717fe 0x22d632885770d1e 0xe761ce8d5f10dd 0x21be2ff822f1b31) (w 0xdcc2be81d91b31 0xe7c1ec8a9b0bc2 0x167c2ce822f03ea 0x6a45cc5770e9a))) (q (q (w 0xbc441146b38d66 0x2acc1b880d69177 0x35a206bc5770c9a 0x122442548bd8922) (w 0x235632c8af69097 0x4246dc69d1901 0x1a7448348e186de 0x8cc33448ff90d2)) (q (w 0x1fc48f42339ad2 0x1eae3d58816921b 0x35a249ec003120d 0x2a62270c66709c2) (w 0x190c6af493f890a 0xe5c2a18bb909a2 0x270e2348ef0936b 0x285e429800310a9)))) (q (q (q (w 0x255a466c5111199 0x2204096880719f6 0x220622588078106 0x168e2fa83970b45) (w 0x15c1e9861b19e9 0x15dc5db8cd704ee 0x1e441d483b284ef 0x3134122810701ee)) (q (w 0x11f4003845f0932 0x26bc1be80030062 0x1b8c39b86df12c2 0x34ea1bec6e50e8a) (w 0x337c01843a98556 0x1de402243b38006 0xadc08e82e088bf 0x12cc09282f88f23))) (q (q (w 0x14bc25f49579cda 0x4dc1878a18897f 0x254619189509437 0x5aa519c9910089) (w 0xa2408a4805900a 0x296c41141158e62 0x2da44594a398cb2 0x277252cc1fb1472)) (q (w 0x2f74574802901f2 0x208c529830b009e 0x21a453582ab000e 0x153c4464869808a) (w 0xbdc52c886914d7 0x25fc21a486985e6 0x2b6c52287e903ba 0x45416244358cb2)))))) (q (q (q (q (q (w 0x1d1c36283371dbe 0x17144bd41158556 0x1d9c3378947036e 0x10d408a87f31002) (w 0x1c2c2847b0c86 0xc740e186590556 0x1f6425c8d18822b 0x1fcc3f485730e62)) (q (w 0x13cc56d8435039a 0x19641558115095a 0x11418e81c301e6 0x65428b8daa822b) (w 0x20d42438bb90e2a 0xc740e180f3022a 0x192c34e883f121a 0x114434883719d6))) (q (q (w 0xbdc179883b1066 0x2d6a08ac65103f6 0x2b34164804f809e 0xaac39886c51a32) (w 0xc6618c832e8973 0x26bc2278e8f19bd 0x370458087f9063a 0xcbe281847d000e)) (q (w 0x11f44118c051465 0x2e844be88351086 0x3462227c115092a 0x14b40968697151a) (w 0x20022e2c4cb099e 0x25fc34947678972 0x25ee560811490d3 0x20dc0768f571219)))) (q (q (q (w 0x114155811512f6 0x15dc21a497b9322 0x2644022831d0556 0x13c68c4a4592f6) (w 0x2be456d87f30e62 0x13c1734a59863a 0x35a2027c2ab05d2 0x126215cc6650572)) (q (w 0x12e43bf88010ea2 0xae411a859f0bc6 0x7041a98c6d091e 0x12d42ed8ac91a8a) (w 0x25ec08a8991008a 0x21ac227880b0aee 0x6923a8ca451086 0x1a5c3d680e90a5a))) (q (q (w 0x12e46d588011106 0x9ec13e85fb0bc6 0xae411a82410b3e 0x7040ea8797091e) (w 0x15dc02284b5022a 0x30c435844f1016 0xae411a89b6834b 0x21ac006848f06e6)) (q (w 0x9045e6859e801b 0x25cc4114235846a 0x3b3c0ee8acd0e52 0x1e5c01b82350472) (w 0x6946e98353001a 0x15dc405886b0ea2 0x454061844f092a 0x29144218991008a))))) (q (q (q (q (w 0x4b40ee8cbe822b 0x4520d2cd19159a 0x2da441f41158c06 0x2e845228843022a) (w 0x8d649e88f8822b 0x8bc0ee8a7f1161 0x1a4c2f1874d0b3e 0x1cf43a0897f1546)) (q (w 0x20c42d688250aee 0x194417c88b50cb2 0x20fc14680ed1086 0x45441480c319d6) (w 0x1d345e1827684f7 0x2982227c64b0aee 0x20cc41185111a8e 0x454414828d04f6))) (q (q (w 0x9ee41b82ef1086 0x8ae537822b164d 0x20dc13d8ceb107d 0x1d3213dc83701da) (w 0x112177c22f0bfe 0xc8c42b44b99b3a 0x1eb61558eb88ea3 0x135c1fb841b0455)) (q (w 0x19bc115c9470d26 0x1eb43f9880115b6 0x1c2c28779008a 0x45444c891704f6) (w 0xfde3a884c50cb2 0x13163bc89ff0089 0xba402282a91b69 0x1d460968bfd1a32)))) (q (q (q (w 0x238472785db1a89 0x1d441cb8aa719de 0x192c0228bbd034a 0x1a5a3a8c5770ef2) (w 0x122412c1dd1336 0x2094566493d8ef2 0x1de43a880450a5a 0x25642bb893d120e)) (q (w 0xa3419b873d12fe 0x22642628b691236 0x30c08a83f7121a 0xf9c62943f784f6) (w 0x147c00880170036 0x8ac68143e78a42 0x1fcc4008adb188e 0xc7400386590f5a))) (q (q (w 0xfdc07681828457 0x1f4c1a5418384f6 0x1c546ac8d710236 0x21f4022427b890e) (w 0x15dc3bc867a87ef 0x51462544c586ca 0x1d4611c8aae8cf7 0x1452412c12d1151)) (q (w 0x3941a5487d8022 0x19341ce8afd04de 0x4542438d590e2a 0x28e40c140e58aee) (w 0x2260d38088927b 0x192c4b9c6190d49 0x354c2bb854f0afa 0x25fc6e0497b8306))))))))) (q (q (q (q (q (q (q (q (w 0xaac18e82c50e36 0x7040c181d7008a 0x75c3bc81da83af 0x75e335811512f6) (w 0x24f24ffca2b1ba5 0x2f945fb41d783ae 0x2c3ef8a649457 0x4542bb8d5303ae)) (q (w 0x354a0ebc93d0306 0x75c44681830f12 0x75e33581830a9e 0x1f5a3c4c7791279) (w 0x178c473860717ae 0x11418e81831aa6 0x225c487828d0f12 0x2152303c11503ae))) (q (q (w 0x181c26288f70fce 0x24f4335890f051a 0x1e240228115112e 0x180c11544c583ae) (w 0x114262866b0b0a 0x4540eb88970f12 0x34c4690880483af 0x29ac0c144c5834e)) (q (w 0x19ac11546078cd6 0x1f7e5bb88308f13 0x186428189c91129 0x354c32586b1086a) (w 0x8ac0ee85a30aee 0x114155831d15f2 0x19ac08a85850ef2 0x181c30181d70306)))) (q (q (q (w 0x154c6478716886b 0x15d41a988330da6 0x26bc3d083e909d2 0x2c843fc87ff1b56) (w 0x2a7c1208693056a 0x174c2f185f71062 0x354c50589bf008a 0x20ec414822b0aee)) (q (w 0x1c2c28659086a 0x60c33581150186 0x75e303860303ae 0x16b410880670eb1) (w 0x70413e837506a6 0x1ea46a288311492 0x2b14564840b0bfe 0x15dc2a783d90bb6))) (q (q (w 0x20fc14681831aa6 0x75c421864b0d36 0x1a2a108c1151052 0x146c2448d6905a6) (w 0x26fc1b9422b8cc6 0x75c421811512fa 0xb4c1b287de85a7 0x178c08a88290086)) (q (w 0x25f2169c1831aa6 0x2ddc41889bf14d2 0x1a6c41f857705a6 0x20a40eb88430c96) (w 0x60c6a985e3022a 0x122411e42d38422 0x20c44df826912fa 0xf8c2ff87a916ee))))) (q (q (q (q (w 0x1a6c41f85770186 0x354c2f181151052 0x192c33e8dd30306 0x210c1698d450bba) (w 0xf3c3ef423d83ae 0x109c7678cd700ae 0x8f46d585fb085a 0x1a6c41f821105a6)) (q (w 0x15dc6a985e30c96 0x4540c188291086 0x32e4173421183ae 0x1cc44bf86930c66) (w 0x16b472487d70f96 0x178c0c1828d085a 0x14d40ad88e6847b 0x15dc66b800b192e))) (q (q (w 0x454061828d047a 0x10b421885e30306 0x325c33d8b96847b 0x60c53881a71232) (w 0x15dc6af85e30422 0x8f611e8115085a 0x34c552825916ad 0x243a12cc27f17f6)) (q (w 0x96464b85350cf6 0x2edc66b80570016 0x8f449c88a10aee 0x17d4219842d084e) (w 0x60c0eb81150bc6 0x60c6a983d90422 0x19f420385bc847b 0x39413789c9090e)))) (q (q (q (w 0x15dc06181830a9e 0x2da443740e58c96 0x35f448285db04b3 0x75c08a877901ca) (w 0x354c2bb823d0422 0x2b5440940e58306 0x20041fd87470112 0x26342ed8e4b1a8a)) (q (w 0x8440eb882b11ee 0x16bc0c18d530bc6 0x102c11e81150aee 0xb4c3bc85de85a7) (w 0x3942d7800b002e 0x15dc11e8211022a 0x15dc3bc825881cb 0x36646d18d2684b3))) (q (q (w 0x20bc3a887a885a7 0xb4c17a8d510bfe 0x314c2ed8d450802 0x153c2a685af1056) (w 0x8f410881d7022a 0x12540c18d530aee 0x176c12c42d381ca 0x14b43b38696879f)) (q (w 0x15f416181c119de 0x1a94274861906de 0x30c2a78115079e 0x354c2f1857703ae) (w 0x11432584b50306 0x3b92161c2110ef2 0xb4c3bc82c310fa 0x8f42bb80e5092a)))))) (q (q (q (q (q (w 0x39610881d7022a 0x8f6772856d18a5 0x8f45628b130d49 0x26fc3258277085a) (w 0x153c08a85771aa6 0x3943bc81d70306 0x2fec64b40e58422 0x3a46df852d145a)) (q (w 0x178c6b48a130576 0x198c077898d0ca2 0x192c1f182590cfa 0x20ac5b4844f0472) (w 0x3942bb87791096 0x354c08a821103ae 0x2f7450b40ef8306 0x12441a78d750382))) (q (q (w 0xaac425882b01de 0x9dc3bc8395008a 0x75c08a80c30c96 0x354c2bb80e50422) (w 0xaec6b440ef8306 0x14542ff84890472 0xf741f18b690cc6 0x224410423d8aee)) (q (w 0xec400874715aa 0x1a944bd8e4b0c36 0x1de411e8913114a 0x8440eb854f0c96) (w 0x4c0c18d530bc6 0x15dc07785af0016 0xee08a80e507c6 0x8e413d8a370575)))) (q (q (q (w 0x96444185ff0cfa 0xf741f180c316d2 0x60c6a9857701ca 0x192c3bc8115137e) (w 0xdca044c2110076 0x35140218c6d0856 0x22435286190afa 0x26fc246864b073a)) (q (w 0xf742bb8d530076 0x60c2a7811501ca 0x26444df403b8186 0x198c15b88bc8087) (w 0x9a42fd8c53043e 0x354c722844f158a 0x8d45b489910aee 0x226325869d0086))) (q (q (w 0x902072c4130075 0x1f3c58985f70d66 0x335c15b842d0d4a 0x15dc72288770ede) (w 0x3bc1ca827681df 0x26442a780e51aa6 0x114044882b0c96 0x3be13b8c0681cb)) (q (w 0x243c146829f10a9 0x241c47b889719d6 0x456044882b1322 0x60e325899101dd) (w 0x3c5461141d7808a 0x25644bf896105d2 0x1c19b873d0e7e 0x216c06042118cb2))))) (q (q (q (q (w 0xdd410883231292 0x20f429c853b03ae 0x2244158007051a 0x1140728115026e) (w 0x2dfc42f40c18076 0x30448080ef06ea 0xec07281151322 0x2ea2060c0450c96)) (q (w 0x22540ebc8490646 0x22441589910182 0xec02280e5022a 0x5560aa82e48183) (w 0x1cf43f486dd0e62 0x4dc6b280530f16 0xdd4077421188fa 0x23e448b88990422))) (q (q (w 0x192c4c880c10d42 0x39408a80891056 0x215a044c03b008a 0x10c04440c1965a) (w 0x250c3564043808a 0x3961918be28113 0x33ac08680ed1169 0x2c1a077c0450086)) (q (w 0x45623084550612 0x43424586430ed9 0xe545f283d0847b 0x118c30d8e8884b3) (w 0x9de00889aa84d3 0x2640d789670665 0x1dba13dc03b029e 0x17dc13d876b0826)))) (q (q (q (w 0xec0a7814d1a82 0x24345cd8856829b 0x9a41ea814d04f7 0x8f41c68b690a9a) (w 0x122c252825919ae 0x26443218489090e 0x3a420a6c4f30c96 0x8f63d1876f026e)) (q (w 0x8f212cc37519c6 0xd9412c423d86ea 0x261401d8391072a 0x3bec452414d829a) (w 0xff4046847884b3 0x60a134c3cb07a2 0x11402180ef029a 0x60e1b38956829b))) (q (q (w 0x190c24481650b39 0x194461b84ad0966 0x60c6db88751bb6 0x8f20b2c9910ca2) (w 0x60c0b28391072a 0x10c077814d1b6e 0x1144c8803b0ca2 0x3be30c84c88087)) (q (w 0xd34055864b0b3e 0x5363d18351043e 0x36dc0a68125171d 0x26440d08c30829b) (w 0x26440a68875029a 0x19dc4b9414d9b6e 0xb4416b8d690afa 0x15dc328864b095a))))))) (q (q (q (q (q (q (w 0x17d41378b4882cb 0x191c25385788307 0x12cc16b8dd28343 0xcac0d0868a847b) (w 0x129c12e82410d4a 0x191c2448183047a 0x2edc0fa81650c7e 0x19443258577180e)) (q (w 0x8f20c1c14d002a 0xe6c244865104de 0x167a0fac14d0306 0x18c0fa857702ca) (w 0x22c20a6c14d0306 0x122411784ad05ae 0xe6c031826f163e 0x4346db85770eda))) (q (q (w 0x3b4328823d19d6 0xb4411988b082cb 0x60e32884ad05ae 0x39632c80e510a9) (w 0x2dc07281370111 0x191c253825d054a 0x109c2f181dd0306 0x301c5db83e31332)) (q (w 0x3b448681650f52 0x8f41b58c2b17ca 0xec2bb876d0ca2 0x4344c8854f1b6e) (w 0x2152044c14d19d6 0x22402240b78646 0x35a411c8cec8113 0x87c53282b70e9a)))) (q (q (q (w 0xe6c073414d8aee 0x9bc5dc814d1ce6 0x15dc06b8a9b094a 0x145c67589910aca) (w 0x2dea06bc51f0a3a 0x35c32540e7802e 0x5364bb86dc81af 0x15f425282cf1ad1)) (q (w 0x15dc33c867d1a8a 0x59606b864b0d4a 0x272412082cf09c1 0x17dc30c84c91a86) (w 0x9ea0c1c7cf0aee 0x328c27981831aa6 0x19440b28b690c96 0x114021808901ae))) (q (q (w 0x35e09b886c8113 0xea073c01b01cd 0x225444b820d03ae 0x12a0b2c98d0b0a) (w 0x16c442b404b8a06 0x20ac09b8951000e 0x264404481650076 0x192447c4183808a)) (q (w 0x2240b2803b0306 0x241a0c1c0451322 0x59401d81830c92 0x60e02289910112) (w 0x310436e837d1ab9 0x243c281847d026e 0x60c48d892b1202 0x1144c881650076))))) (q (q (q (q (w 0xcf20c1c0891056 0x239c472828d09ba 0x20ac0c188e911e2 0x10c04481650076) (w 0x23920c1c0451322 0x243a0ebc8e71e66 0x24020fac03b0c92 0x75c0fa80030c92)) (q (w 0x59401d8183046a 0x1144c880430112 0x4dc4a888528307 0x59401d890111ee) (w 0x224076882b1322 0x1a4a0ebc0450306 0x22e411685e30ff6 0x16b441586590076))) (q (q (w 0x10c0b281f5851a 0x60c04480ed1322 0xdd42c3420d808a 0x83449582118422) (w 0x1144c8804302ca 0x2240c180ed1056 0x243a0ebc1d70076 0x2240b281d703ea)) (q (w 0x60c07689910086 0x84447241d7808a 0x20ac0eb88ed11ce 0x10c0b2818301da) (w 0x1144c8803b0112 0x60e6af84d082cb 0x75e0ec88e11ba5 0x1b8c5a78e170775)))) (q (q (q (w 0x1eac48d41f582ae 0x7d65a581f51132 0x35a451e8a3b0e99 0x87c72e82b7091e) (w 0x26d40868d9f03ae 0x8362bb8c2b1322 0x28ec33482390e99 0x2e1c15b83dd1ad2)) (q (w 0x8462c38577043e 0x15f41ee82ef0bc1 0x131c10881d903ae 0x161c4da8c2b041a) (w 0x192c4c885770d4a 0x59402280890086 0x8462f58a7c841b 0x316c3608c3f1ca1))) (q (q (w 0x1e8429b8c1b0467 0x1d1464b89590dc2 0xcf42f1873d0e82 0x23a41468d53182e) (w 0x23b444988f111ca 0x29f211ac03b000e 0x248c5e583d70872 0x264a11ecc17000e)) (q (w 0x31ec34b833d050e 0x1b74372897f0e8a 0x4bc11e427b800e 0xe211ec27b1882) (w 0xcf419c89e718f6 0x1e641b6874712fe 0x8f45e883550f4a 0x19242f1892b1202)))))) (q (q (q (q (q (w 0x8d4335803b1aa6 0x10c044864b0d3a 0xe610680451322 0x16b4146822d1595) (w 0x8d401d80391236 0x10c044864b0d3a 0xe610680451322 0x2a9c069812d03e9)) (q (w 0x170c1a98891006e 0x11d42c08d8104fa 0xe5c5e1857d1ba6 0x60c0ec8de906ea) (w 0x178c53e852d02b6 0x228444c844b1aa6 0x59401d810d0072 0x83434e82350aee))) (q (q (w 0x264402180890c96 0x7640ad4039808a 0x354c30c8d430372 0x205a0b2c52d0c96) (w 0xdc0968197027a 0x2a9c30f86211122 0x7640eb857d1ba6 0x14b4505857702b6)) (q (w 0x33ac0b2889910f2 0x4f632589910076 0x13a41a988cd10ad 0x55409688cf1c9e) (w 0x1d1c39886e712c2 0x20c4a388010ff2 0x243447c89171132 0xec5b48ceb11d2)))) (q (q (q (w 0x55609e8a0b1322 0xd2c70c8be50331 0x4b4100416582f2 0x1e842ab816519de) (w 0x1ffc14587310dce 0x224434b8c971002 0x22546d288a482cb 0x76416b824102ca)) (q (w 0x18646a28d430372 0x178c30e85f70c36 0x2da409e81551aa6 0x192c4c8803b0ca2) (w 0x39209ec7cf0aee 0xec2098d530bc6 0x114021813d1056 0x39601c8b690112))) (q (q (w 0x241c47c81370181 0x2da409e882b01ca 0x10c044803919d6 0x27fa01cc0450076) (w 0x134c5b940438aee 0x1b0462d8e368113 0x1b9c64189e71836 0x30600387470e62)) (q (w 0x2b8a072ce1d1039 0x1b7c36e89af12b2 0x12e003804a827b 0x35820aac01704ed) (w 0x27aa0b2c52f09f2 0xa24142860b18f6 0x30fc2ad833d1952 0x1e6c39f8007183e))))) (q (q (q (q (w 0x32542ab41798ff2 0x27dc3728e428307 0x65e394872f13ae 0x1b620ebc31b1b71) (w 0x17ec5db821316b2 0x7d601c82bd085a 0x80624486631ad1 0xaec1008c251391)) (q (w 0x83624582b88403 0x215a109c9af0755 0x372424f422d83ae 0x8f61888ae8846b) (w 0x9de28d852301cd 0x9ba13dc1d710a9 0x35643d1827d8856 0xbe413b880b0d7a))) (q (q (w 0x121c2bb865115fa 0x53c325869d11fe 0x43401c82bd0076 0x14b453342a596d2) (w 0xec0eb80388573 0xc146d88c868577 0xd9456283c703ea 0xe415e80bd0d1e)) (q (w 0x19442bb803b029e 0x4c10042c390d6 0x1ea42ff839f0472 0x8343b740138aee) (w 0x17ec767824103e6 0xe415e80bd0026 0x2da4086803b029e 0xb0c35e886b0aee)))) (q (q (q (w 0x87c13e8d588027 0x121c57e880b04ee 0x354c17c86bd0026 0x53c15285770ca2) (w 0x43401c82bd0076 0x14b40ad401396d2 0x33c4472844b14fa 0x1ea46c085fd0156)) (q (w 0x240405e88f7021a 0xaf417c857716d2 0xec0a786510072 0x3b447c8d530bc6) (w 0x2a040ab42018026 0xf41e986e501a6 0x86410b872f043e 0x694247812d1ba6))) (q (q (w 0x109c21981f5176e 0xe5c57e8d5b0862 0x354c435880b0402 0x194407688f905f2) (w 0x2f400988f70aee 0xec0a78039057a 0xd4c11a401396d2 0x4b46e981dd05d6)) (q (w 0x356c0fa8bb708f6 0x424155839715fa 0xbe443585770026 0x53c3288039057a) (w 0x21a438d403d8076 0x7044fe89df0c62 0xaac1a9800d0086 0x87c2f18109092a)))))))) (q (q (q (q (q (q (w 0x1ea40558d8119e2 0x15dc0098d53007a 0xe415e82f91016 0x2da401d814f0ca2) (w 0x35a407488ce801b 0x35142ed867701ce 0x33c410f848f001a 0xf43d48d810156)) (q (w 0x354c2bb8b691016 0xe415e864b05f2 0x3601d814f0ca2 0x774753825f1d9d) (w 0x65c566403d8b0a 0xc440978133007a 0x243c3c28e3912be 0xbe40fd800d1216))) (q (q (w 0xaac00385770ca2 0x2da40a782bd017a 0xec00980390212 0xec1168038801b) (w 0x36325869d001a 0x156a009c46101cd 0xf60ac84a3076a 0x3112055c00d10c5)) (q (w 0x2cd401d40d38c12 0x432055c0ab0072 0x101c6ac40e981de 0x10ac1378f111392) (w 0x192c57e80e9003a 0x202c2bb84870d7a 0x16c6a980ab10a6 0xec01c82bd029e)))) (q (q (q (w 0x251477c405b8576 0xc740e140ab9baa 0x33ac716821e81d3 0x290a077c5771856) (w 0x170c45b866f03ba 0x374c021857d006e 0xaac18e80ef03aa 0x192c2bb8039001a)) (q (w 0x215c32882f90cb2 0xec0a7805b121a 0xaec0068039057a 0x10c15d88548087) (w 0xc9c53d866e8087 0x1eec486405b8202 0x10c09b800d0072 0x1bc401c400d8076))) (q (q (w 0xec021800d026e 0xe61798044801b 0x133201dc69d0325 0x192a021c48f0292) (w 0xaac57440ef8aca 0xf5424581148327 0x4561b280b9172a 0x118c1b08bb10d31)) (q (w 0x3ec5458a7c832f 0x30ec45041a58bca 0x7d6237846d1012 0xbfc19481eb1715) (w 0x346417682850512 0x1cc4373833d0672 0x2e2c42442018e8e 0x7ac0f486e50e7a))))) (q (q (q (q (w 0xba42cb872f12b2 0x200434986330c5e 0x22744478c270402 0x22842f2812d06ea) (w 0x2294006889b0d36 0x8040a288288403 0x836335864b0403 0x85e40087b91d59)) (q (w 0x4ae24685490255 0x2fe210ccd710e65 0x1b6c1d1422d94e6 0x8e62588892846b) (w 0x166212fc2f11091 0x9bc6ac427d8822 0x25844d7802a854b 0x142c424402b88fa))) (q (q (w 0x32ec42442bb914a 0xb3e1c5867a8587 0x18343028b8d1135 0x1544451866d001a) (w 0x25844aa887b0986 0x228a168c6df0dba 0xb9644d82d3801a 0x1c845ec425384a6)) (q (w 0x45c23e85030982 0x4d4002889d0646 0x258443d866e800b 0xcfc39e873f12aa) (w 0x45c18e8004822f 0x1b5c22582d102a6 0x223c09a84f7141e 0x2284306860f113a)))) (q (q (q (w 0xe141724005809a 0x94c002815705a2 0x63018001026a 0xf2c1ea864d1a45) (w 0xd94255848b0c86 0x212412c8d72800b 0xdc4399404d8cd6 0x1794006889a822f)) (q (w 0x3682129c8a10d46 0x9bc6a242d18a86 0xc740c942eb8b9e 0x121c0ca80f3114a) (w 0x22542818a1e85df 0xbbe452831d05de 0xc5436e8bc510d1 0xf5c50f89230642))) (q (q (w 0x140c60a85310a6e 0x226c44e888f112a 0xbce4498659001a 0x1d5c2968aab1091) (w 0x341f483d905e6 0x1143bc88290cb2 0x2814671873285e7 0xbfe243835f1996)) (q (w 0xbcc17f804d1129 0x1b4c34942f3808a 0x287c1908315178a 0xbca17fc5030cb2) (w 0xce2177c8a505de 0x1b844b542f384b2 0x20a419c88970e82 0x12540798efb13c2)))))) (q (q (q (q (w 0x255424287528667 0xb0c3d287990dce 0xfa409b84f7113a 0x2e5c44b800d1136) (w 0xce2161c8a505de 0x20a44e68cf713b6 0xccc02284950586 0x20a2161c8a505de)) (q (w 0x19c21afc0450ef2 0x142c07a834510f6 0xfa444e884904b2 0x2294006889b09ee) (w 0x54c66282ef112e 0x2584370835f026e 0x1cf439f874112aa 0xb0e17788970586))) (q (q (w 0xd7e372874519f1 0xd9e28586bb0e39 0xdbe424836d863a 0x399c35782ab0d91) (w 0x226c44e888f147e 0x14bc555437d801a 0x42c1be83450cb6 0x226c44e850b01f2)) (q (w 0x65423d8849001a 0x225c1b783e901e6 0xb0e17788a50586 0x2254452825f08bd) (w 0x4229425f8586 0x55c622862d00d2 0x25543b986e70f32 0x1abc260870d0f16)))) (q (w 0x3dc1a285331cce 0x2dbc27b89a1020e 0x223c12f8829026e 0x3444d83e9113a) (w 0x2254452850308fa 0x617788970586 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,9298280522168046198824),(1,16979255381),(2,8117526773515532173352),(3,67),(4,767548818697252895871090081796),(6,2040039),(8,119860593524869),(9,8855450585157538005193),(11,119860593524871),(13,119860593524883),(14,80273342496796),(19,154484739457046),(21,8458074326608200016382281877405768),(23,128450877253388956818538501),(24,138546787311701),(28,136901614182452),(29,1139547610023706843),(30,7140250064340488503568605601013780),(33,14899929235),(34,1474612),(36,1139537711398125655),(37,37783101304552712588304409),(38,92367366037544),(39,11437368682000677011477),(40,129671387903038291399876629),(41,227054990180374),(45,4612235516959112011801),(47,549499634658893862),(50,1139543211171717268),(54,1261055727171215367),(56,8892402629997194018997),(61,51681073471508),(63,138555177050236),(66,110514207260805),(67,178283314408939000453610389508),(68,67103316034428390252683272),(74,8855396523266553290864),(82,8117526769666906030248),(85,34155733486817281222803473),(86,968375636791197847),(88,1139511872942579848),(89,94569006997636),(91,117656133484605),(92,123709756711113),(93,7637857366808617689224),(94,9335092931777203462169),(95,123708950913159),(96,130870832136730328248426521),(97,1335320),(98,8191322759755786788996),(99,136345952165973),(105,37782510914157411832086548),(106,1139543211977121945),(107,53332488675353),(111,262472306053458114634320543810),(114,8855337954478413062225),(115,131956026753228),(116,68727060471828),(117,123709353992340),(118,16980582625),(119,136904298963105),(120,968373436022988947),(125,56631157473327),(134,1966243),(137,15717068780756244143063044),(138,8302025742198798303368),(139,7859200276895636701224),(148,968391031363133587),(149,1126020867820282043),(152,14456814951072598404406563834676953092),(158,1265562078530797606),(166,18858360854),(170,981900731069595794),(173,1040453574143000708),(174,64382089111533783996244101),(175,828761849185075333),(178,436899197472710678),(179,49185168203596018723410627093334376484),(180,5903647236803349586053),(183,1139547605123727384),(185,3837251556495415623697),(186,77380587593326032837787810),(188,15348200034364866396245),(189,3800421132487279058966),(190,124809201172684),(191,8191336241416805433486),(192,563003285574426697),(193,60479649857628),(198,29319587378408007435190284),(199,122060220809351),(200,1153060609606950973),(201,4026966036),(202,117112082899092),(203,1085480223628533929),(204,8228184702363708260488),(205,1535784654450769958),(207,508960090045620249),(208,8744716073670656098485),(209,549501283926335529),(210,18777495630924891794138450633437888556),(214,9187293780513253261425),(216,279806489213181908731594088514),(217,421967749017640905964050751747907429482500),(218,4612122914324513988633),(219,26643054691),(221,1153045214095057056),(223,117108928127037),(225,563012079855247380),(226,905324690909896839),(227,1315075283132653572),(228,732948758678933967724783665156),(230,98964435877980),(235,3557007385),(237,810742502202318980),(246,33854018585804027250196524),(250,792349634931641037529576439837),(251,20804984885),(252,154487893975119),(255,1085485721992159433),(256,636376443757952732354340421672),(257,1819630178902294581),(262,76473745537557335224016936),(264,508960090515701839),(265,1032474032692810695355735900166),(266,15790975927630359339028),(267,1945617168411189318),(268,66498779337628295401357352),(271,131951194325124),(277,76473265994280010950025381),(278,68010121093121211618361384),(280,1153045214363558048),(281,3925312289969836740056860765980560415600615442),(282,69521425946093487897444506),(283,175929444237329),(284,60452489595703614195294248),(285,1080925489730396245),(286,32439150198804),(287,124259109470341),(288,102266259734690),(289,1072076023511010966559896256518),(290,1711543788650594349),(295,1085498366040055973),(296,77380587593335930254500013),(297,9482761492945477427240),(299,1080947480969519125),(300,138549739888680),(302,1017913033534840980),(306,128461577598984191853609007),(307,14832083004),(308,594278926857269683802431062151),(309,72543482182154137908805785),(310,6490633542148971934541318702931974),(311,119861063303365),(313,136904298405940),(314,1117016417277452433),(315,1139542661952872654),(316,139104932864184),(317,117653515968537),(318,990910129817297058),(329,277330607474187983474303238160),(330,169881459138601),(332,1085469776657268881),(333,32154296157679423409392996117591471140535823024132),(335,68725181382685),(338,990911779219087566),(339,9335174030109628235837),(343,1080990367828746281),(348,118211795402847),(349,1134999471584419880),(351,75264487392766522223304728),(357,37782326446705681499455508),(359,118211393167513),(360,9187564039927376830671),(361,15503523880),(364,633901773380059437864664465589),(370,11275124776),(373,9335137995815453892814),(376,68725181423645),(377,175938773254184),(381,120960977641668),(383,8194402998738819611730862943076418),(386,139102919499972),(387,13577312605488242360361),(388,1013429776953188487),(389,4026941462),(390,9445746393866841620625),(395,1711436584052023325),(396,2292187139941215088357867507892277),(402,11363433064927097757716),(404,307041168527758110209454997532),(406,1139510223473844372),(407,563003285574426652),(408,1013430876867469457),(409,64685390419044720519315496),(410,32988905996308),(413,138550613057660),(416,80273342496835),(417,6247192628587318973648626002313222),(419,32039670540121858879045636),(420,26374619235),(421,887298196832829572),(422,896305396087570564),(423,950348591616016516),(424,124804368744580),(429,756688305986535445),(430,812186592599899355134134648836),(431,18858614837),(433,936861435924906117),(435,4612122900580148682772),(438,563003283292266516),(439,6198669012049701699604),(441,954875284611965060),(443,1013430326977274009),(449,24763662384),(451,1535767607859421204),(452,62128917282833),(460,999917328669024391),(464,1035941177416278150),(465,1035945575865442438),(468,169333179719700),(469,841831266642862133021270769670),(470,7933005276386017091719),(471,423386195406520339),(472,1135023662652203101),(473,1531277205459083284),(475,118211795427461),(476,98966248267911),(478,64987400661665223802011784),(479,34154847844943360432480278),(481,99136086640987943144554504),(482,34155733495824480477560849),(491,15053020595190753755202),(493,923326993851793540),(495,29140279599124),(496,932334193106534532),(498,986377388634980484),(499,9335065932723857768561),(502,193520556818509),(505,841824919413315696059228405764),(507,64987621964039613358063668),(508,126034501605920164077404172),(519,122105677222671446444474412),(520,122609976647877),(521,68725987008537),(523,9335174030109628235964),(524,25703006230),(527,7933005284632488460420),(528,3800421137436624887830),(532,1842034377115516977),(545,1139547609150259284),(546,1585329197751574557),(559,16711360564),(565,980554900497293899664101752861),(569,75319096844310),(575,108203030288100962167283753),(577,1540287703517159497),(585,6641390878618515374121),(587,15385147554161062486037),(589,123709488152729),(592,3579051193655401619481),(600,508963389050642505),(603,33249297426092628151705622),(604,140754199715892),(605,8302034753246612160657),(607,1540284404982276118),(610,8855265917228092129425),(612,1933475),(620,1035883995092918293),(621,139105067212964),(627,136354543165644),(630,1139543211977023664),(631,1139528917520589001),(632,1139547611029438560),(643,1585335794821341257),(659,138553499295956),(661,756673463116800040),(672,1013430876867567778),(681,1585320401323024457),(682,8389091350),(689,139104327958624),(698,8892371094902989766861),(704,9335070434673412186245),(708,1261048029516038161),(709,3579082725447514112020),(716,999920077985456290),(717,175925887311889),(720,64383085325809398305849481),(722,14020088513048997437500),(731,1544791853705510950),(733,4026966052),(734,76170591758968490735272132),(735,20805214246),(736,122414069709922598360596484),(738,968389381894029365),(739,309519165997544756919495245870),(740,4575296993365510701100),(741,1639371844329447468),(742,37480722203628425615786028),(747,1153060609002856636),(752,1135039063399170220),(756,176478126530639),(758,9335047913926496157736),(761,13503521126143398363182),(766,1080995316638531785),(768,131407076245678),(786,8523382168584002486419),(790,14647043593583743614985),(797,1040455223410761896),(806,124259579633797),(810,1139547606197469224),(825,563009332753899549),(829,118211393142937),(834,512560070679870683213390626860),(839,127007888842916),(842,1139547059999383758),(844,132504910110884),(851,1135030266232520913),(852,1751936540138848260),(853,1139543211977179300),(854,3221536790),(856,14698602649),(858,1823994134176776196),(859,1842008532686258180),(860,7748447747163028619411),(861,15385147558008749203476),(863,1769972931565568044),(864,153934379556871),(865,69288159443514898147943011749539758086),(866,3547445),(867,13023838211936069525533),(868,463918595878305799),(869,3481873),(870,13023761630398553096200),(871,62129319518246),(872,20771337599837721755763337266649415684),(874,53332152852505),(880,3449113),(882,3514649),(883,3547417),(884,62128917299217),(886,1135039061654339780),(887,1842030525603495980),(888,8389042198),(890,9482747966750479745108),(891,2211045117290069552543043582042156),(892,1819512527667970077),(893,8855396506223854534768),(894,68727060881461),(895,56628875796521),(897,13023869716791220813832),(898,163279154610184),(900,3547433),(901,14352044320389790793794),(903,1783483730447679532),(904,9298239994171863146644),(905,20771337624602265529684670780046589977),(906,120960709206164),(907,14942340130748496445506),(908,56631359103001),(910,3407932),(911,15385147558008749203492),(914,1860048775491149894),(915,1585320401457242185),(917,1860113646207295513),(920,3547447),(921,756685010740740136),(922,47832312782868),(923,3481897),(924,21475860509),(925,80273342496875),(931,3547457),(932,815235655193903188),(933,391858252255797268),(941,1013428127752880263),(942,9187564046523171389636),(943,1261048029516038151),(944,900800198816596040),(945,117112150016197),(946,14610298737421724516418),(948,954843394345042004),(949,1134987379439861884),(950,72543888064565304504762502),(951,963850593599782998),(952,2271892346101135253292025345753104),(955,34154847844943360432480276),(958,4612100396326377136148),(960,31433842382079911780335624),(961,126457260597391),(962,62125964107796),(963,423386198627786759),(964,563011532918005801),(966,1035908187637710950),(967,139104395755684),(968,959370086870974611),(970,1580821747216007212),(971,684627416702812184),(975,76472601839432464497975458),(976,3514721),(977,1008886589873487968),(979,8043744301370278731862),(982,238048294379561),(983,2941225),(985,3449191),(986,3481959),(987,108207052178212438181470291),(989,53332152852502),(990,8744738593318865789014),(992,905331288449286279),(994,16911933493),(996,9298118379386046562428),(999,132506654777517),(1000,3481969),(1001,1040449725516685447),(1002,468430991934504967),(1004,1860053722890649650),(1005,1085491219550249096),(1006,136354073264332),(1008,1085491218744549509),(1009,1139534415078768788),(1010,11843372695856515293204),(1011,562996686222655517),(1013,4169428084752130891798),(1014,68725785681942),(1018,7785431311701242953865),(1019,12544222866021097775177),(1027,532377689335602946719101558809),(1030,72542965596745684357406852),(1031,7859069664260307075112),(1032,6789122479188066500624),(1037,981897982155816976),(1042,118211594543127),(1043,123709756727431),(1045,138552828133500),(1046,990910129817165977),(1058,1040449724912705683),(1059,12544348973407935283220),(1063,2271904725501417417617634327117868),(1070,932355636938735751),(1074,936862535437025415),(1076,27716960366),(1080,66498779207020608142491780),(1081,4612122896730717134873),(1087,77380144799410672321093833),(1088,532377689667675874589113917465),(1090,1135039062661013700),(1092,1017930077441392789),(1093,138550612819992),(1094,138555177173216),(1103,4612154417530397818888),(1107,116556621946973),(1108,118211594543254),(1109,1121506268646277172),(1110,7637681711578803675270),(1111,8486457093106046279701),(1113,9298280511169976664088),(1117,684615868541739032),(1120,980554900497293909559706402845),(1122,3394583752915957235732),(1123,120960709206217),(1124,3394583752915957219336),(1127,14698602646),(1128,3579051193653321211912),(1129,13577312605488242302993),(1130,68726724927536),(1131,8043748802220925706402),(1133,1139547610023682263),(1135,136349240836228),(1136,119860593467525),(1137,1787965337627713540),(1143,118211795386501),(1158,138555176222816),(1164,92368641335345),(1169,15090697706924220629017),(1174,20804231206),(1176,14094852772111974023247),(1178,1720442134777831503),(1183,8052963448264860111174443603304473),(1184,84632186827337429963423764),(1187,25636610142),(1189,114860497212369227316109380),(1190,562997785734127641),(1191,1117002668414541833),(1192,37783101155903134801010710),(1193,1387155418501259289),(1194,3383639),(1196,3383607),(1197,2547993),(1198,29138736037908),(1199,46732801155094),(1200,3416445),(1201,4612172460519632535612),(1202,25636380763),(1204,130857387319462),(1205,153937466564628),(1206,210014909112423),(1207,1153060609606951132),(1208,959382182840967301),(1210,3837386685926659661849),(1212,33853944816841031409844268),(1215,3383679),(1216,3137917),(1217,1013428127551529110),(1218,959382182841196677),(1219,37783101313563761341857872),(1220,11363757328498918924313),(1221,1387154318519672857),(1222,1139528367697362984),(1223,1067469668241768532),(1226,990909030104211609),(1227,9445818456959444705440),(1229,127008760971375),(1230,2793793),(1231,53174799168551011043756972159742959622),(1233,8855446084306689687696),(1234,210562987049040),(1235,810731505945059460),(1236,9445872513350387859624),(1238,1080990367829262441),(1239,3416405),(1240,12618036865012607639574),(1241,139104396001476),(1243,127008023060646),(1244,1071983710745862152),(1245,176478126587984),(1246,2531388),(1248,3449173),(1249,68010121075104611535298600),(1250,463918595274252313),(1251,463924093772152873),(1252,1062973771504853198),(1253,1711436586065559581),(1254,101715093651496),(1255,122060220735623),(1256,6308724774),(1257,2629943),(1258,76171182036763894597722162),(1259,3355836454),(1260,1819630178432040989),(1262,25994340200031293565616132),(1263,1387155418031357977),(1264,6198795141428650868776),(1265,1261030437598470149),(1266,1585320400316342301),(1267,21475221545),(1268,1855545175393943625),(1269,262470492037476332793191841836),(1270,959370087072440467),(1271,139104865665236),(1272,1819630178432000029),(1273,53332622835760),(1274,112713432350856),(1275,3416373),(1276,9445872508950931939516),(1277,4612068869479248314397),(1280,175924880678941),(1281,3579082728199984545812),(1282,118211594494087),(1283,3514709),(1284,8302016735000147902669),(1285,132506655056079),(1286,3383655),(1288,1139543212849635536),(1290,1878051627853185044),(1292,270242367599198216),(1293,851228161550262280),(1294,2547772),(1295,8389361724),(1296,3121461),(1297,1391681012522254396),(1298,1391681010844213277),(1299,25388807397082652290990086),(1300,117112082866324),(1301,1040455772696813703),(1303,8080633278769633886343),(1304,3514711),(1305,16711491636),(1306,1679523),(1308,83571273113624),(1311,3579091739247999860806),(1312,68725986787357),(1315,7859218297892692459652),(1317,9187433413538822389784),(1318,68726590709789),(1319,20737048614),(1320,3375164),(1321,4026941478),(1322,10957834394281592782856),(1323,3449161),(1324,37782326451223025022074901),(1325,68727664812061),(1326,32039854985043498058162180),(1327,2629929),(1329,1819630178902294557),(1331,122060220833942),(1332,124259109773476),(1333,138555177173089),(1340,169328817643540),(1341,209460992057364),(1342,60479649857616),(1345,7416320781044350500996),(1346,3210003713942578470920),(1347,562997787882020937),(1348,1724930340168548422),(1351,1085480223628624008),(1352,67076517937190),(1353,900803498021822473),(1354,792315781208162599688567537693),(1355,1711498158918287452),(1356,983009019209995691254937231378),(1358,76171182140342292813521032),(1360,1139514621721690274),(1361,3449129),(1364,9335137995815655211208),(1365,563017030140936221),(1366,4612235510914415722556),(1370,169328817643556),(1371,1878069772278399036),(1372,7140200496266596183360915615793181),(1373,959381083329708168),(1374,1711543788650840109),(1377,562996688168976413),(1379,67076719624284),(1382,20804182054),(1384,1117016417478811854),(1385,896314743211597958),(1386,21475172369),(1388,11363577184513824161817),(1389,208915598639164),(1390,9334863232799689334808),(1391,15839420612),(1392,53332622934076),(1394,1017921280006226052),(1397,1585329197751697481),(1398,175929444237353),(1400,21475762217),(1401,1080925486777049109),(1402,68727664902204),(1404,8389042214),(1405,1135039063399170237),(1407,8389402653),(1408,563003285909987388),(1409,1153045214564819104),(1410,1008928926910283980),(1412,14295834787),(1413,68310359903299754909147156),(1414,114860497212360430753120276),(1416,1860048775423909961),(1417,132506654974153),(1418,117111478493331),(1419,563000536660877337),(1420,15385147574503101579341),(1421,1261048030589820948),(1424,1017933926738911410),(1425,126450682798133),(1426,10920936402532599889945),(1427,277331515939624790701357154348),(1428,1531305793096949828),(1429,1860055372158091323),(1431,270242367599198228),(1432,118211795779732),(1433,262463237855234218180017823750),(1434,563003285439946777),(1436,463910897149222919),(1437,1445724207111176252),(1438,1711436584052219964),(1439,15385147560759206117436),(1440,34156213156237184021954608),(1441,34156139369260889183748144),(1442,114362699776135),(1443,3579051200253008257044),(1445,756683907134595081),(1446,3023129),(1447,3481929),(1448,2695449),(1449,14611532850166615474222),(1450,180871340654600),(1454,27716730918),(1455,9297969744653746610197),(1456,900799097895395409),(1457,34155733401264832295149588),(1458,154487894016080),(1459,3579082725447514095624),(1460,16980582641),(1461,1139547608345083976),(1462,2629913),(1463,3394583760612538630164),(1465,20892398829576),(1466,117653516034101),(1467,508967237542551593),(1468,26389956968468),(1470,122060220784775),(1472,1002816059322052934992117514246),(1473,7584145449),(1474,1085487370991116421),(1476,117112081981461),(1477,6491064351629503745803994167164934),(1479,120960574455941),(1480,117111948648584),(1481,562997787881807901),(1482,120960574963913),(1483,963862685744357416),(1485,8389361693),(1486,1071983720074371111),(1487,89464679944432381115809817),(1488,16711491737),(1490,12544348967910376710169),(1491,9445872477612233072813),(1493,62129319518230),(1494,1720442135448969310),(1497,1441220607819030569),(1498,136905372737720),(1500,1040455223410835663),(1501,123709756727494),(1503,25388475337674377253666820),(1504,4612068869479717904409),(1506,33551491928950896100589612),(1508,15090697706923750531080),(1512,1585320400853246025),(1513,139104395616420),(1514,1153045214095081632),(1519,122060220833990),(1520,1080990368634101844),(1521,8188182588),(1524,959382182505652377),(1525,1022420481855627428),(1526,1022418282630906004),(1527,968391031027835033),(1528,21542846558),(1529,508963389050421265),(1530,34155954825245761330159633),(1532,990911779084845262),(1533,131951059410985),(1536,1720497661390233703),(1537,132506319429833),(1540,8302025743298712567953),(1541,25636610158),(1542,138553900974141),(1543,138551887462461),(1544,102770058275970783923052564),(1545,8892366584155731239077),(1546,68725987065948),(1547,6510305365),(1549,20803952659),(1550,193520556793885),(1551,193520556793941),(1552,436900847076155412),(1556,13208337187768711561257),(1558,7674777890300112208007),(1559,1139527817807634633),(1561,136354408882380),(1562,1117010919182401686),(1564,210027525054511),(1565,1441220607818833937),(1567,1585329197751640141),(1568,1261048030589820950),(1569,128452537793668148296753200),(1570,1585335794821406800),(1572,208915598762076),(1573,118211393142934),(1575,136353871487108),(1576,210014908588079),(1579,1139542110049312935),(1581,1261054627659587589),(1582,1139534415078768836),(1584,8191322751511731183749),(1585,7748142940296344128765738736795692),(1586,130857387614409),(1587,2621629),(1589,1720568579890094159),(1590,108312969494662),(1591,10920940888539839766533),(1596,118207567093831),(1597,25636487227),(1598,8486484173537817460935),(1600,1153060607929049303),(1602,1819512527466668073),(1604,468400752277372936),(1605,16644022333),(1606,3547196),(1609,32987026718728),(1611,7382745136),(1612,1139540462862303419),(1613,21542944862),(1615,169330495365149),(1616,1117025213370474697),(1617,138553499295951),(1618,1153060609002537147),(1620,210014305001551),(1621,1589821251701121029),(1622,129756667912356),(1623,14942340134597927993410),(1624,14610298741271156064322),(1625,436900846605934617),(1626,99136086636478846428848196),(1627,1117003217700716560),(1629,1585335794821480477),(1633,1878068121400131637),(1635,7859209291242790887558),(1637,968391031363379333),(1638,68727060791341),(1640,118211594543305),(1643,1040455772025454726),(1644,2302000),(1646,114362699792517),(1649,117111143178387),(1650,468430989316923400),(1653,16712081633),(1657,1135044011402985656),(1662,122060220711091),(1663,170431214927919),(1664,421967749342159459622477478531062644752388),(1665,1711436586065690677),(1668,1035950524204638342),(1669,7416419879479216906373),(1670,9335178533710866424028),(1671,1139534415078654100),(1674,5387052824449413554269),(1675,123709488251033),(1676,20804182038),(1677,132504910069924),(1678,7821982490538894065717),(1679,563003286043926557),(1684,69521167673658758919274630),(1685,8486470663288422318214),(1686,1035946125218201747),(1688,101165338599559),(1689,13208377720165357969481),(1690,210014305050718),(1691,118210989973599),(1692,7932928701997742358663),(1697,15839584420),(1698,15839584452),(1701,118211795796118),(1703,7859128219301800099880),(1704,139104932995256),(1706,10810269458237556883522),(1707,14130714927699797540944),(1708,120960709206212),(1713,1585320401322975249),(1715,122060220833927),(1716,137454457340082),(1718,127007083225174),(1719,3579051193653321211926),(1720,120960574963845),(1723,8389304349),(1724,139104396001444),(1727,1153060607123661005),(1729,12544222866020157857817),(1730,13208364209916567166983),(1731,4169459613798484222000),(1732,9445818456958840709280),(1733,8818579612809165349060),(1734,1860096054021251154),(1735,62129319952425),(1736,9445818456959444811977),(1737,1013431976714698897),(1738,15168209059),(1739,15053034108739421585474),(1741,11363757328497979400217),(1744,9187564039927511089359),(1751,117111478583444),(1760,210015110307927),(1761,1040442027995627655),(1762,1013428127148482695),(1765,235846922043400),(1766,22541666254865),(1770,1261030437329993745),(1771,139104396042404),(1772,950360688592978068),(1773,117111948648646),(1774,262470492295739760873408970758),(1775,9150490364358582894632),(1777,139103388999853),(1778,118211795820692),(1783,1067465825119142024),(1784,1139548160853287132),(1786,1153045214430617760),(1790,237502900961340),(1791,1139534415213011092),(1792,123314344747336099095494722),(1793,170428396429350),(1800,66498779337645340180627590),(1802,7932928713543084351635),(1809,61147003104704681136571173945312116802),(1812,122060220457095),(1813,122060220211335),(1814,127008694263955),(1818,1022438075987951764),(1820,382838957232504857),(1821,9298059812248247607377),(1826,124258304303237),(1828,111225344864159682557190192),(1831,1008926177124515936),(1832,262470492037476332790507159556),(1837,116551789518869),(1839,1819512527668027438),(1841,12685050031),(1844,13503521126143398363185),(1849,130857387704455),(1850,1720443784716410974),(1851,170431214952489),(1852,210015110439015),(1862,123709488275609),(1865,1139534415213011140),(1866,1139534415213011077),(1867,1842030525804879918),(1868,1860043277261791305),(1870,262472608284849956897687650308),(1871,3837251556495415623705),(1872,309517049676330112222436499502),(1876,508963389251969097),(1879,15385147574503235821645),(1881,13208422760010325221414),(1886,756651469326983189),(1892,1387137825308483604),(1893,83568588398613),(1894,210014304976943),(1895,1080990919329956006),(1897,1117019159009239113),(1900,13208364209916567142441),(1908,1035947774888738918),(1912,981897982156013608),(1913,1711436585126035509),(1914,9445818463005819134127),(1916,1585329197751697425),(1917,92367365840936),(1918,8264952076524132671509),(1920,8855247886883912065045),(1921,88520954478620),(1923,8486466154740724072582),(1925,463924093772177449),(1929,13208377720715449483311),(1933,1720550987703746607),(1934,126455716831366),(1936,136349643087893),(1942,1085494518957334694),(1943,187472571211796),(1946,1117023562760503398),(1949,508946891745181713),(1961,5608373195095872544792),(1967,21475762193)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2588912 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a644b8f2f0765 0x212212fc31d0ef9 0xecc3bf87470e72 0x2782161c0f3114a) (w 0x3cc45282c306de 0x22a42a48ef08587 0x203c0c7814705df 0x3bc21a2c895090e)) (q (w 0xd121b7c6b1059e 0x22941618897009a 0x13445242c38002 0x121c1778a66868b) (w 0x353c378804485df 0x4177812d0296 0xbbe4528345112a 0x225477d83670665))) (q (q (w 0xbbc42480f300d2 0x1a645282c31052 0x223c3168cff16a5 0xb0e281800d1136) (w 0x18e416187130775 0x258452b80f70fee 0x280c3a38731135e 0x11043d2879b0f3a)) (q (w 0x2274447835517a2 0x3de281800d1136 0x233c77888d71895 0xfac06942c390ce) (w 0x3af4161812d118a 0x34e28180f71126 0x4069836f1051 0xc7422f40f7914a)))) (q (q (q (w 0xd545e8879b167e 0x34c41480f71126 0x5a2069c8a50002 0x196c59340f7834e) (w 0x96461d8aad12c6 0x1d1c4b082451092 0x11346b187a50f36 0xe6439980f71012)) (q (w 0x3bc4696840d0a96 0x227444786b1028a 0x34c4528503001a 0x2254449800100d2) (w 0x305465782fe81ef 0x226c281888f182e 0x20a444e804b001a 0x34c452889301ee))) (q (q (w 0x1064349404b912a 0xc843778bc503d2 0x305429b8a1f07ae 0x4b42aa8659182e) (w 0x226c44e888f0586 0x34c0258503001a 0x12e00088a5112a 0x34e26f854b1de1)) (q (w 0x299c6b38149022d 0x1c54598800101a6 0x112000c0690096 0x14c39e404b856e) (w 0x2c0444b40538672 0x229400082bb04b2 0x88c16b822680d3 0x1dfc3f98b0c81a7))))) (q (q (q (q (w 0x45e1918c8c81ef 0x1120b4c1cb0089 0xb6c02241cb85ea 0x91616f8044844f) (w 0x11215bc2dd0089 0xb8402241238246 0xb0e17180448577 0x112093c2bd024d)) (q (w 0x47402241198232 0x47e08f8044823b 0x112092c1250089 0x74402242d785ae) (w 0xad615a804483a3 0x11216dc32b0089 0x76402241d383a6 0xb7615e82f883b3))) (q (q (w 0x1120edc2bd03b5 0x265402242d585aa 0xb865f4804485bf 0x112171cbef0089) (w 0x2a8402242ef974e 0x57e0af804485eb 0x11217ccbeb0089 0x21c402242ff97da)) (q (w 0xcce4c280448657 0x1121a2cc570089 0x3c402243679a16 0xdbe3a4804481e3) (w 0x1121bec6b90089 0x20b402243959996 0xe6e70880448733 0x1121cece150089)))) (q (q (q (w 0xaf4731439f998e 0xed615e8efc8767 0x1121e3c2bd1e01 0x378c02240b18162) (w 0xfee7228044879f 0x12205ec2bd0179 0xaf456e4049857a 0xb6616c80448817)) (q (w 0x2b920bac1750089 0xaf44d34419857a 0x2b615e80ac8857 0x7320d6c1ad0089) (w 0x338c02241cd857a 0x10d64f680448867 0x2d7a226c2bd0925 0x1db4022444f857a))) (q (q (w 0x11862c0804488a7 0x11212ec25d0089 0xaf4517432d865a 0xee615e83b888df) (w 0x1121bbc3770089 0xcec022407180e2 0x29615e80a48677 0x11223ac2bd0b41)) (q (w 0x222c02244859bb2 0x9ae13580448923 0x112249c7910089 0x1f24022415d82ba) (w 0xaf615e8a46894b 0x112253c7cf0089 0x8ac02244c1898a 0x6860d080448457)))))) (q (q (q (q (q (w 0x2b62022c0d30089 0x94011849f0c72 0x240c00688fa81a7 0x251c20d80de8987) (w 0xf02262c6590d26 0xf0a1e0c20f173a 0xa144eb43c396aa 0x32ac61f41e983d2)) (q (w 0x69429b8caf1c02 0x397c1888e970d6a 0x38e409781330f0a 0x6964af8c170212) (w 0x41403c83570785 0x306c63d8d0113d6 0xaac2d3895912fe 0x112c53e85310a6e))) (q (q (w 0x3a5c6cb43118bca 0x1f2c19c8aeb0c22 0x14dc188873d0f32 0x7a46c38a7d0512) (w 0xaac22585e50b4e 0x130c00189088623 0xf0e3768a2886af 0x4a263c7e515d9)) (q (w 0x190c514401388aa 0xf5402c839f08a6 0x23ca229c4330796 0x379447944559636) (w 0x28944c444d39222 0x1546a544dd8556 0xe5446f8393079a 0xff449d84dd023a)))) (q (q (q (w 0x12a448888f309de 0x134c02ac9111866 0x4845c744d390c2 0x2554370893e8243) (w 0x318a270c73d0e82 0x25fc3d28c1d07da 0x280436e86e703f2 0x3d41d741f993ce)) (q (w 0x13840fc8a98875f 0x7e61d788dd125e 0x260a1d7c6311555 0x147428b801b0252) (w 0x38ac4564129918e 0x121c1b28a29079a 0x39c00988d70a86 0x231c28e8517021a))) (q (q (w 0x2b440ff810d8252 0x436463810d19d6 0x30a2094c28b19c9 0xf3650682e70c6e) (w 0x714406836f02d5 0xc01841c586ce 0xd9e35084b88063 0xdbe4fb89af1821)) (q (w 0xfb6155831b0615 0x1386185863317c5 0x13a607981c11b5d 0x20542388d8b049d) (w 0x1cfc576859b121e 0x7040ed82cd13ee 0x81c2c944f7912e 0x376c166837503fa))))) (q (q (q (q (w 0x1fcc30f833f0d8a 0x3bcc487873f0f62 0x19f448984c70d76 0x29a42c185730b86) (w 0x13cc1b2800d1212 0x13da0fec8f716ea 0x3407981fd007e 0x2945ba864b112e)) (q (w 0x3c1a0fec8f706ca 0xaf46d7800b006a 0x23dc1b2800d03fa 0x115c1c78dda83fb) (w 0x19f420380170e22 0x764325857b0ede 0x36bc25986430912 0x23dc1b284331452))) (q (q (w 0x2dc59d8338840f 0x12ac279867d1226 0x160c321864b0b86 0x81c32882d714d2) (w 0x3bca05bc8f706ca 0x19f44898b7514f6 0x192c2e184ab09e6 0xd9453485830c86)) (q (w 0xff43d3420791ee 0x3c1c1ea83d108de 0x19440068ba1043a 0x23dc1b281fd83fa) (w 0x15ea1c7c0f3040e 0x190c1ea83d10f7a 0x29417d84ab043a 0x19440798207071e)))) (q (q (q (w 0x12ca052c8f706ca 0xd940528daf03fa 0x2be2052c0b711ee 0x1a6c48980b783ca) (w 0x225c325800d1212 0x81e0e9858283fb 0x1cb402f87b51d65 0x17a17dcacd0bca)) (q (w 0x16a40d1405f83ca 0x13de52c825e871f 0x13da28acba11221 0x117c48844f78a06) (w 0xb2e0e082ca8a2f 0x243a2a6c5e5060d 0x79417d81fd83fa 0x225c488800d1212))) (q (q (w 0x16a40fe456d8a2a 0x244400689090ada 0x7f628b8515112e 0x2c5458487f51721) (w 0x142c19384c68a2b 0xffc21181548a2f 0x190c1b2857b07a2 0x2c5458487f50912)) (q (w 0x30b407343ff8a2a 0xd9405c851d0612 0x2c5410f8091172a 0x672184c3ff12e2) (w 0x137c2728d3102c6 0x18402e847901ce 0x87c1848a290846 0x2e541fe8971162a))))))) (q (q (q (q (q (q (w 0x87c04883d107fe 0xd941ff8971162a 0x2c5410f809107aa 0x1761ff897106ca) (w 0xf541e580910699 0xf44053841880c3 0x2c54584834d06a2 0xffc4b8836505c2)) (q (w 0x19440b1823481cf 0x139426f8dc31452 0x18422b83fd002e 0x2e545848b1512e2) (w 0x2441e8839307fe 0xdb2048c36500ba 0x24ec430891d01e6 0x39c00b851b0122))) (q (q (w 0x2e541fe8a2905c2 0x25c4030845708da 0x2c241b28b1507fe 0x173c4e4405d80ba) (w 0x347a030c52902fa 0x192c49d88610a6a 0xc9c54240918c3e 0x1944420893b10c2)) (q (w 0x24465681c1043a 0x2442048c06700ba 0x287a052c495014a 0x24448f8857064e) (w 0x10ac268846d014a 0x146c51480330152 0x115c030848909be 0xf2c1fe846d08e2)))) (q (q (q (w 0x13cc02e836507a2 0x13bc18280608123 0x672052c1ff06ca 0x11d451440a98aca) (w 0x39e1b2809f0066 0x16a0bec21b03b5 0x210449d88610cb2 0x160c2e1861f0c96)) (q (w 0xd94019803f07aa 0x133202dcde500ba 0x379402e805b0856 0x704439405b890e) (w 0x29426f85290d32 0x65c0ed419d821a 0x65e34c86511826 0x24ec430819d1239))) (q (q (w 0xf5401a81971082 0x137c29486a70d32 0x4341c880a500b6 0x16e048805d06ca) (w 0x2961ec8b130745 0x189c3f985c31de5 0x76c6cd821b0d8a 0xf24073842d049e)) (q (w 0x13cc1b28f070746 0x174420805b0122 0x65e49d81c110c2 0x138c5148ad31ad1) (w 0xe3456880610912 0x16c04880a5032e 0x93c0be8626814b 0x328401f842d1e0e))))) (q (q (q (q (w 0x1942e78695017a 0x2441b280a5060a 0x16c488805d1082 0x170c13f88d4807f) (w 0x10ac07180a90c56 0x328c2168a29069a 0x190c1e480e7085e 0x3c1c68483a31276)) (q (w 0x1a3c3c78a690b06 0x1741b28b09007e 0x188a01fc05b0122 0x33ac65185cf0d36) (w 0x3c1c1d183c9085a 0x24402d803f001a 0x1f6c294403f86ca 0xaf432180931806))) (q (q (w 0xee42378a2900ca 0x1741b2803f0016 0x122c3268126807f 0xfc25584b30c86) (w 0x219201fc05d06ca 0x18202dc01708ae 0xd3c1e584ab08da 0x2c241a683db07c2)) (q (w 0x1861b2803f0866 0x16e02d84631689 0x1961fd86430665 0x1941b2805b00c1) (w 0x6bc11a405b807e 0x139405c83e300ba 0x63c2bb8b4508e2 0x10cc584806507ca)))) (q (q (q (w 0xd9401f84ab09be 0x160a030c05b0912 0x192c328861f05ae 0x24e5b28dd48123) (w 0x377c420891d103e 0x174048806107a2 0x13cc51480f30172 0x11c421b84890956)) (q (w 0x19402d83e5168a 0xd9401f84331612 0x228c049884080c3 0x187c329891d103e) (w 0x29a42bd81d305ae 0x2d1421b847100c2 0x28a425580f309e6 0x16c05c848907ca))) (q (q (w 0x2c2401f843300ca 0x55201fc05d06ca 0x3cd202dc48b0912 0xbd2030c1dd03ca) (w 0x185a032c6811dea 0x8dc65b40918b9a 0x1b943a2831b15da 0x2184033810102b2)) (q (w 0xfc49b805d1082 0x377c50d84928127 0x32dc04f81d30522 0x210401f89371146) (w 0x3be204fc06700ba 0x1e846ea80cb030e 0x1d0c3a286e10d96 0x296228828d0e82)))))) (q (q (q (q (q (w 0x6240c286cd1df1 0x1b2c06540a988a2 0x56405586e30316 0x114405282370152) (w 0x111414d40a5851a 0x7ec17e84348153 0x56403680a88157 0x1d1437087a113c6)) (q (w 0x2ac1878aed0e82 0x26404688df01b2 0x125404f80a5103e 0x2184033892f11ba) (w 0xfc49b805d1082 0x154266406d8126 0x3844888487074a 0x218402e88411bbe))) (q (q (w 0x24446f28033118e 0x145c49d408d80da 0x10cc07088a90d2a 0x218401f893706ca) (w 0x37940798487118e 0x236046806d1222 0x23410f84d31c55 0x24446f288c70066)) (q (w 0x210401f83a500da 0x49c229406d80ba 0x1741b28b090066 0x247401f80b90026) (w 0x343c1e1403380da 0xfc1b2803301d6 0x852019c06d123a 0x210408080671b96)))) (q (q (q (w 0xc9c25584f300ba 0x21842458c5d1276 0x24741b280330866 0x47410f403380da) (w 0x1b601f8de5072a 0x2c2405c801308a5 0x24e01f808d86ca 0x12ac079847b0e95)) (q (w 0x1e9455c40998966 0xd9404c409f8e8a 0x17442088c71222 0xcc1b283d106ea) (w 0xfc0cf89368133 0x1744208093123a 0x218402a89ce814b 0x2944888de500da))) (q (q (w 0x247402e8841074a 0x24e04c80558126 0x81c05884071539 0xd9404c80931146) (w 0x237a049c033007e 0x124c02281250f82 0x178457d82550576 0x217446f4045880e)) (q (w 0x1a5415d8493024a 0x29a432280450d06 0xfc1b281d3040e 0x15445140458066) (w 0x1b9c04f4045808a 0x1fac0b280558dca 0x24bc46e813712d6 0x218434789271082))))) (q (q (q (q (w 0x17404980f305ae 0x24dc02288c71222 0x17417e4099807e 0x74c53440938126) (w 0xd9404c8e350126 0x45448e4093808a 0xcc58480450126 0x2e400983d4808b)) (q (w 0xcc01f8365123a 0x210426e88608127 0x24ec049804500ba 0xdd44c584bc8133) (w 0x1e942ac84371576 0x1b7437389f712aa 0x11404980330dbe 0xb3204fc05d1082))) (q (q (w 0x564011831b137a 0x21044308105013e 0x25aa011c05d008a 0x41449788dd00aa) (w 0x2104022803f126e 0x8c297853300ba 0xef2011c8610126 0x231c34a838b0856)) (q (w 0x7c01189111bca 0x114019805d06ca 0xe2c1e840238132 0xcc1b288c70d2a) (w 0x4d409840338132 0x54c0ac8aed046e 0xe9443081010636 0x2104011804511ba)))) (q (q (q (w 0x24dc019891100ba 0x15636e873d007e 0xb342228d55038d 0xa3414489f70f4a) (w 0x54c59786df0dce 0x12fc43081010636 0x249c3f5805512aa 0xcc4888099017a)) (q (w 0x24bc02280930046 0x24dc46e805d1082 0xcc4888137007e 0x712011c05d1082) (w 0x20a444989cd034e 0x1c6475488090636 0x226c24a8f5f0672 0xce30188a3001a))) (q (q (w 0x15640484371b25 0x52c0a485ed0431 0x121c5ef84cf0a96 0x152c2f68bf88127) (w 0x133204cc4870a92 0x121c0498099041a 0x287c45240939146 0x219c2cc825909e6)) (q (w 0x14fc11640998126 0x226424380990a86 0x24e45180930002 0x226c2f2865917c5) (w 0x162204cc8a3001a 0xd4c07983bb16a2 0x16c1bd84ab095a 0x224c41488091696)))))))) (q (q (q (q (q (q (q (w 0x6a40d5843708ce 0x36842b585671b22 0x24c44b800d1136 0x228a02dc8a30d42) (w 0x264450809f99d6 0x224a04cc66b04b2 0x2464414880917ea 0x22840d481ab0026)) (q (w 0xec02d856b0ace 0x26403f869d0a3e 0x24c44b800d1136 0xa1420740139146) (w 0xce418f83130df2 0x1e642ac843d0e2e 0x1c6444d403b8e7a 0x228c0498897001a))) (q (q (w 0x20043a3803280b7 0x225c006889b1a6a 0x4c44c8093172e 0x2da445040339146) (w 0x4c44c80690066 0x1a6c4d440139146 0x4e00988488067 0x20a4076805b1131)) (q (w 0x195202dc8a300ba 0x225c02d88931d52 0x228c006889b0126 0x1094218862280b7) (w 0x4c2e789a90bda 0x228c02d88a10d36 0x26632588a280b7 0x2642ae855f0009)))) (q (q (q (w 0x228c02d80691132 0x1a8445082390026 0x16c03488990132 0x24c44b80130a5a) (w 0x16451800d1136 0x1fe44b0852b15b5 0x96400288951cea 0x92c19b40138cd6)) (q (w 0x212202dc2890c26 0x227460f8c3f0076 0xee0028895111e 0x24e45280ed1145) (w 0xec44c40138026 0x1ffc4bf87a10026 0x33ac44c40139a6a 0x4c450803300d2))) (q (q (w 0x444c40139146 0x96456d400199d6 0x26628889ca8077 0x13a009c01305c9) (w 0x38040d8404f8212 0x2254447889d0dde 0xe0c72440a5800a 0x169c05282890496)) (q (w 0xa2419e40a58bca 0x1a4c31887f713d6 0x1f2c3a389af12fe 0x29430887d70f9a) (w 0x1444a888f113a 0x112c44d85e50b4e 0x2a62988537014b 0x2ae5dd88270741))))) (q (q (q (q (w 0x234c40481ab0975 0x2ac77887250f96 0xe94296840d082a 0x2c644d85e50b4e) (w 0x13542b48c091385 0x12d4296853d0356 0x91c35f87931132 0x234c30a86111012)) (q (w 0x319c34440b9913a 0x1a4c45286570d3a 0x1f5c3a385e51cf2 0x2e205ec7cb12fe) (w 0x2c405e88d300aa 0x14b405488991146 0x226c2f285a70026 0x1a7417940a985a6))) (q (q (w 0x2ac77840b18ace 0x2024058846908ba 0x1d1c3e888a311a6 0xe9463d88010ffa) (w 0x2c644d85e50b4e 0x1f443d08bd11c45 0x19ac63d87fd0ffe 0x14c429b88a300d2)) (q (w 0x223c05888990896 0x169c2968005112a 0x361a058c89b0bca 0x2e62f285a7050a) (w 0x15430a40d99136 0x228c05e828511a6 0x226c2f285a70a5a 0x2c405480d91132)))) (q (q (q (w 0x202ac01305a6 0x43c1b740018066 0x25e420d8c7a8067 0x445140a9964e) (w 0x3aca02ac0551142 0x132a058cc5104c2 0x15f205ec4cd0402 0x2b432840d998da)) (q (w 0x190c02680bc815b 0x4c2968005112a 0x6b2026c8a30c96 0x63c05683fb0292) (w 0x2284009852d099a 0x228c02a88930002 0x31840424001809a 0xd46f7408586d2))) (q (q (w 0x15ec042857f11ae 0x123469b834f06d2 0x224c0268001091e 0x4c296886700aa) (w 0x261c63d85c68003 0x7d445089ad04a6 0x15ac2b486a1086e 0x3c6c5d288290352)) (q (w 0x1fbc3a3897f1382 0x144433887f30fd2 0x14ec32c884904b2 0x1a444d88990a72) (w 0x263401888a3001a 0x4c2968001112e 0x60028895111e 0x196404c8b110fd1)))))) (q (q (q (q (q (w 0x226c00288950062 0x1e0c0bf4013801a 0x345c0a2849b091e 0x224c00988970d62) (w 0x33ac450800d1092 0x25045a688d28027 0x1344186812d1012 0x26b44498c7d1de2)) (q (w 0x2284006889b0bca 0x2aa01acb030ade 0x1eda026c00d07c6 0x2645e087e9141a) (w 0x1a7445282590cb2 0x21242f2804d006a 0x228400288951136 0x3da01ac00d135a))) (q (q (w 0x26340188259022e 0x22544248035112e 0x20a41ad8ceb000a 0x13cc00288950026) (w 0x157432540138002 0xc6c0c940358002 0x4a034c10f00ab 0x228c000803501de)) (q (w 0x433585268027 0x29201ac0050026 0x17942988c7b0172 0x228c006889b1a6a) (w 0x216449879912fe 0x1444a80691091 0x35440d888a0814b 0x13cc447889d139a)))) (q (q (q (w 0x224c00988990002 0x225401a80a5114a 0x228c006889b000a 0x25fc29b8d348157) (w 0x22845758799010a 0x226c449800109e6 0x4c44c88a3001a 0xd4c2508848810b)) (q (w 0x105c18782d50b06 0x20a404285cf1aa2 0x229405288a30156 0x22540098899006a) (w 0xd4c56f4013800a 0x26bc2968d83017a 0x19f42f281790306 0x2da444d864b1142))) (q (q (w 0x13cc44e88a3001a 0x263444a866b1092 0x142a780010a4e 0x2161978030806b) (w 0x1444a806908bd 0xd441488491146 0x1a659482ba806b 0x17943188c010f6d)) (q (w 0x1fe44b0803a814b 0x42798bad0077 0x1964006889b0006 0x1444a80311146) (w 0xae01580308157 0x13cc01587f912d9 0xc432c83a50002 0x14ec29c800d1136))))) (q (q (q (q (w 0x225445180130156 0x33ac4504005800a 0xd444c88a3000a 0xd404f8898800b) (w 0x179401d86928057 0x19ac32c802b1142 0x18ec44d800109e6 0xd444c8005112e)) (q (w 0xd444c80930026 0x1628c83e68003 0x2102009c52113f1 0x34774402b81da) (w 0x14fc3ee40358fba 0x396c76588328077 0x179425b84b08127 0x604018409f826e))) (q (q (w 0x25c04588de8157 0x9fc14680cf0002 0x25e5c486708117 0x1aa2056c65b0b49) (w 0xec205cc12f0266 0x31c26140bd914e 0x2402067c585001a 0x25844a540e18476)) (q (w 0x238468d40e3935e 0x12c449340e78022 0x1b240db40ef9222 0x2b6c05687650da2) (w 0x19644b08eaf1986 0x444155847d063a 0x2a1c18e871d01fa 0x340c55e85ca815b)))) (q (q (q (w 0x1cfc3f987bf093e 0x27dc362870b140e 0x70c27d850d0e46 0x2a1c056825f14f2) (w 0x2b623e831d0cb2 0x1a1a07bc63916dd 0x173c34d857d0c7a 0x2424367890e822b)) (q (w 0x1c145924117801a 0xb546a841318106 0x238c2354135882e 0x5640a989e500f2) (w 0x20a4c6e50f42 0xd4c250414b83a6 0xf641f1852482ab 0x163462186e282cb))) (q (q (w 0x20c5b1877702b2 0x45a0bcc28d0b52 0x34484800103ca 0x355c349417d96d2) (w 0x5f6519817c82ff 0x5f40fe827b1069 0xaac0f481a482fb 0x61e0be89108303)) (q (w 0x20c5c0591a95 0x704113418f8452 0x67632382b6832f 0x67e08c804b0489) (w 0x3920d2cd6d1505 0xe7446f40e596c2 0x51c46f41ad875a 0x67426741418282))))))) (q (q (q (q (q (q (w 0x1660a3816d00b2 0xc2c39f8633156d 0x23c000419d8672 0x258404b8a78811f) (w 0x282401a409793ee 0xc9c2858674835f 0x6de11280008363 0x70e291851b002d)) (q (w 0x69625a88450349 0x7164f38e970671 0x2842014c029177d 0x1a7c00941c788da) (w 0x74e1c88cd68027 0x87c2e780d91365 0x1cfc13640d986a2 0x38c36083151616))) (q (q (w 0x140c50f8659027a 0x1cec2e1803f0ed2 0x1e340f287970682 0x410f835103a6) (w 0x31b41a980d90ed6 0x221a09ec34b0992 0x74e1a5821f19d6 0x170c0df865915e9)) (q (w 0x35e43b5834b0992 0x6fe10f835118da 0x14401c813d0edd 0x4243fc87f1048a) (w 0x2c2c071866d01e6 0x15f40a783730b86 0x6f41a980c3146a 0x1da428186590696)))) (q (q (q (w 0x35e43b581d30f46 0x237c10f835118da 0x3ec72f4051837e 0x4ae333812a81f7) (w 0x57209ec54b16f9 0xf642ba415d82c2 0x6f601f871082c3 0x1e7a0dfc5a908fd)) (q (w 0x16cc59341d39612 0x7fe543803083eb 0x192058c2630161 0x91c37b40658d06) (w 0x34e08380d28403 0x194c083c2f70001 0x83614e8000840f 0x20b4c1690001))) (q (q (w 0xa5c00042158542 0x28605080008433 0x2053c0a70001 0x744000409b8136) (w 0x7be0f7800083a3 0x20f8c1f10001 0x73c00041f383e6 0x7560ea8000839f)) (q (w 0x210dc21d0001 0x88400040398072 0x61118000843b 0xa8a0edc1fb03b5) (w 0x7ec17e422183f6 0x7ee0fd82dc8447 0x15fa06cc0d90ed5 0x1b1455a42258296))))) (q (q (q (q (w 0xc7432c866f0fe6 0x15ec2e1822501b2 0x1441a8857f0382 0x19b406087f28453) (w 0x8b606c86590e76 0x1da459882d70ca1 0x1e5c041889f045a 0x16ac0ed845f1a2a)) (q (w 0x7043ae87610452 0x15fc72785c304b6 0x237c01a8ceb0af6 0x36410f805106a2) (w 0xf841f283db069a 0x15fc12d81da8453 0x41c328422d8af6 0x8de05383d0846b))) (q (q (w 0xb2a11cc1071769 0x69c0b8818f01e6 0x358c40d82150142 0xc7456d87f10f42) (w 0x8dc3b0845f0a06 0x1da408383e1069a 0x1441a783db0b7a 0x53c06183e50cd6)) (q (w 0x87c46f82390f46 0xd4411640a181b2 0x2c02050c0510142 0x117a061c0850646) (w 0x72050c8df0142 0x6e42c185c30ce6 0x7606c80510452 0x2cc20dcc31d143d)))) (q (q (q (w 0x743b48051024e 0x33ac46f401d8142 0x104c3cb4127843e 0x36409387a30142) (w 0x36600e876f0143 0xd440288d950451 0xa4a028c0a10ede 0x33645e440a198a2)) (q (w 0x160c1b08c34824f 0x8a62c18369189e 0x8b6497800d1241 0x83610682190481) (w 0xea11dc0a707a5 0xdac2c1403b8a86 0x337402842478ba2 0x15dc2fe84271456))) (q (q (w 0x142125c39118ca 0x2eca09fc143027e 0x19420a1ce7713a6 0xdc4171424f83f6) (w 0x9566948d4a84a7 0x7562bb81d5047d 0x28344bf80a50fb1 0x8fe422824a814b)) (q (w 0x2a3a0edcc1303b5 0x31e4392425986c2 0x57a12dc97f1a6a 0x744161415f823e) (w 0x2eac01c41d1823e 0x704000425f8ca2 0x39dc56c827f03ba 0x1cc4362833d159a)))))) (q (q (q (q (q (w 0x1cf2136c2ab0e8e 0x121c12a428584b6 0x121c0c58d2a84ab 0x3c740db418b801a) (w 0x2b40184289831e 0x44407e86d0815b 0x2b6c49886c91632 0x11f432c831d0752)) (q (w 0x200402e88f90062 0x1cc44fb89611462 0x245c17387290e5e 0x7940e582ab029e) (w 0x3448a82350ca2 0x8452a8c6e8527 0x126424f85110226 0x10843ea81391bba))) (q (q (w 0x66c018847d03fe 0x16ac1bd85b70906 0x4a440b402183ca 0x5ac0b681a700ce) (w 0x4b44d8817a8227 0x8447c81230226 0x245c0e581e50b6e 0xdec11a85ab029e)) (q (w 0x3448a829311d2 0xc3c0e081148043 0xea416382c9123e 0x8141ae41138556) (w 0x397c3a7833d156a 0x44c63786b50d6e 0x1ed439e8ed90be2 0x4e44fb8737169e)))) (q (q (q (w 0x1ca439689590276 0x2b34056891b02f6 0x232c0f282fb0556 0x24541bd85ab122e) (w 0xa4c4748021001a 0xf5a010c14f046a 0x8448e4115838a 0x5ee4968c8482db)) (q (w 0xbea0cdc5f11815 0xd8a0e2c5a903ca 0x5a40c741ff970a 0x15e0f780570482) (w 0x1420b4c1f11e59 0x4600880170036 0x18a200dc5210a32 0x81630082510442))) (q (q (w 0x35e2110c1eb0755 0x173c03842518bae 0x218c3e280328527 0xa5e0a585828067) (w 0xa6e3f08dc500a1 0x87214ec9c51251 0x1764314405780ae 0x151c00842a188ce)) (q (w 0x73c2be42a38462 0x26c06c41cf8bba 0x141442c40d9811e 0xb260b68906857b) (w 0xf5a165c42907ad 0x34cc2e342cd9d2e 0x3c00a805085a7 0x1914034400f8032))))) (q (q (q (q (w 0x562c1857d06a6 0x2cf442340198b86 0x1a628189af12c2 0x18e0db80630511) (w 0x69216ec2c9106d 0xe44053823706d2 0xb0a0d2c9b703e6 0x2bec16141f38cfe)) (q (w 0x15f42bf88890806 0x91211bc5770296 0x5a44448241056a 0x3c2bb84a70296) (w 0x89e15a822685c3 0x38e2e1835301c5 0x2c82171c2f91111 0x1bcc0e442e5856a))) (q (q (w 0x2e663780b902a2 0x1eb20a8c17b0679 0x1641fb41c9863a 0x1661cc81230d02) (w 0x2179c51b0021 0x267c5c542f78296 0xbf601f883085f7 0xc362dc85b50d25)) (q (w 0x452197c44b0a99 0x8f208ac5310882 0x14dc108423d855a 0x325c21e82ca8423) (w 0x8f403d831914fa 0x27dc4d780d280f7 0x2de4093873f11c6 0x1c5c3b282cb0406)))) (q (q (q (w 0x8f428084f51c02 0x14dc03d40d38212 0x42428084f501a6 0x34e4e9804e80f7) (w 0x17bc53e41278672 0x1a2a101c5370872 0x49c0c9423d8c82 0x98e13181ec824f)) (q (w 0x20c20b0c1610fb9 0x1d12156c8390b4e 0x189a165c3390292 0x22a413743198b9e) (w 0x35c42558c4f119e 0x142199c903090e 0xd06243811b0fa6 0x13cc43085050665))) (q (q (w 0x8d403d88228667 0x1414426885b10be 0x8d4419407b96d2 0xd36199807b0697) (w 0x214c1a68e5b00a9 0x95203dc33300f6 0xd3621583b9118e 0x121c38a8d71046a)) (q (w 0x13cc199800d00f6 0x9f613e8d5880f7 0xd3e2798333801e 0x64a03dc07b017a) (w 0xccc05e41938212 0x586505816086a3 0xd421adc5490021 0x324a1a8c4f30cd6))))))))) (q (q (q (q (q (q (q (q (w 0x40401188f30106 0xd7603d88610636 0xd761ae80c71205 0x249c430831b0dfd) (w 0x121c2568d710682 0x210403d84f31206 0x3b24048434186ba 0x1cfc3a189f70fa2)) (q (w 0x179c1834091851a 0x16a43a180910fa2 0x31e06383408123 0x13cc19982bd0985) (w 0x240215ec0c7001a 0x13cc0798715038a 0x27aa1a0c2bd00f6 0x15447668c7b064a))) (q (q (w 0x2444bf89f7087a 0xc6c19f873d0e7e 0x214c146850909f2 0x23f4461890117c2) (w 0xd4403d8341069e 0x24615e80c7001a 0x1414192c1c510bd 0x1ee15e807b0122)) (q (w 0xd32048c27d1209 0x3424387151ae2 0x3c5b48090857b 0x1ec063835109e6) (w 0x12545b480bc8123 0x1ee063807b0122 0x246350887f0099 0x2f64ac81f704b5)))) (q (q (q (w 0x110a063cc9b0671 0x214a0fbc90d057a 0xaf40fb88fd149a 0x3b2c02a885683ef) (w 0x180414c82a084b7 0xecc10286650482 0x175423380131a1a 0x1a7400682d10022)) (q (w 0x9e2009c00f11b6 0x3b4486429983f6 0x217a15ec25b0543 0x2164675833f8dfa) (w 0x7dc12d82bd0a22 0x7de006807b09e6 0x9f6007827d11f1 0x4423385450acd))) (q (q (w 0xaf616886a10122 0x71400785411201 0x150447d42bd857a 0x3c13e800d057a) (w 0x158406c8d38857b 0x193c08d86fb01b3 0x8e448085990e2a 0x1421a0c00f020e)) (q (w 0x35c4327811b01b2 0x41c24385990e2a 0x1bf426140d9801e 0x9e4486834101b2) (w 0x36613e82bd020e 0x2da408dc1c51235 0x8d40068915121a 0x15c213ec8570a22))))) (q (q (q (q (w 0x243423385111e06 0x1a8404880130022 0x4e13e84f305a2 0xc92048c295193d) (w 0x9f4076890d0a22 0xa341ef427d8026 0x9f4492885909b2 0x36411a800d0026)) (q (w 0x4e03d84f303ee 0x36619e8b6d08a9 0x29320fbc63112d9 0x75c420427d925e) (w 0x37fc48142bd90c2 0x2942168c0f3021e 0xb4402a4325817a 0x1ec009891d10c2))) (q (q (w 0x1ec13e893a80f7 0x5fa009c01310c2 0x269449a407b8bca 0x238c0ab417f8872) (w 0x150c152427d8c5a 0xde429e42a58a7e 0x1cdc5a783c085a3 0xd360a088a88683)) (q (w 0x22a426684eb0fb9 0xd6403c88d0869f 0xd665118a7886a3 0xce20c9c31b0325) (w 0x1104166435d8636 0xcf42ad855304c2 0x1e9456689650672 0x1b9c4ac897f0e8a)))) (q (q (q (w 0x156a130c6dd0dca 0x1d1465887a10882 0xc2c19c8ae111c6 0xb41f58346859b) (w 0x277c24e84a30ab6 0x1b9c4fb89af0f4a 0x42016c1090dbe 0x3c120430b919e)) (q (w 0xbd600782f48483 0xe7a1a3c00f11ad 0x3c0ba4361801e 0xd8e007839a82eb) (w 0x18920adc00f02b5 0x3c0624371801e 0xcae007832a818b 0x1921c1c00f08a5))) (q (q (w 0x3c20f4065801e 0x836007820c871b 0x1272007c00f00ad 0x1b744d7897f03ee) (w 0x9dc5fc40578dbe 0x7de24388a9119e 0x1421c8c903028a 0x1394345437186e2)) (q (w 0xc6c19243938cc6 0xe56363855a864b 0x293409383911275 0xc6c15e892f096a) (w 0xedc1b8439190c2 0x58624387d302c2 0xaac07c810b0011 0x1cf40f5895900aa)))))) (q (q (q (q (q (w 0x237425a833914a6 0xaac18d82bd029e 0x452004c92710c2 0xe542ab85530e7e) (w 0x43c18d86c706de 0x49c0b08902821f 0xc6c1c882bd096a 0x24ea004c8610012)) (q (w 0x2740ed4115949a 0x88204ec2590d32 0x13e5668203009e 0x58622b838b0475) (w 0x13a0edc5e30681 0x1e943cd8731135e 0x305c1eb404f8ab6 0x83a110c2611246))) (q (q (w 0x2e7a058c1e10162 0xe9c0f385950f5e 0x78621d84a30756 0x1e943a3835d10b1) (w 0x79e006892515d6 0x1ea11dc0070621 0x169c11d85b30b72 0x4c00481e70896)) (q (w 0x7dc096895c80f7 0x10e4110423b95e6 0x2404027c04f0882 0x1ec46c892b0476) (w 0x4c00481e7096a 0x1ee2a78009111a 0x20fc15683251045 0x79e004800d1072)))) (q (q (q (w 0xae42ab407b80f6 0x1aec0a9879b025a 0x8ee09681f68443 0x7dc09683ed10a1) (w 0xab40c088e4855b 0x23ac47688bf1062 0x1ec4788009001a 0x1ee004854f111a)) (q (w 0x85c398823b1a31 0x169c2f285c506ea 0x121c00680ed122a 0xd0a10bc0ed1236) (w 0x1dd4251849d0902 0x15c05e875f0e36 0x23e415585a7076a 0x85c00680ed122a))) (q (q (w 0x2403d801302de 0x2f603d800909e2 0x2f40b7c1b91219 0x2f6004801300f6) (w 0x3437e8b1711f5 0x8ee58b8900842f 0x23d400686fd11d5 0x2f447488f101da)) (q (w 0x245205ec07b0012 0x31208dc00d0236 0x31674a851f054a 0x46e243811b0fc6) (w 0x150c152851d0021 0x243400981b8854b 0x2f4004807b0236 0xc1c05287ca8237))))) (q (q (q (q (w 0x78431c86310c6a 0x17941468387093a 0x23e41da89171236 0x29600682af122a) (w 0x46c05282990011 0x24009807b017a 0x243410b823a814b 0x2403d8013014a)) (q (w 0x23c203dc1e70236 0x34052c8eb038a 0x2f403d80a48237 0x2203dc009001a) (w 0xfb2052c07b046a 0xccc42c8277104a 0x1cfa05ec487001a 0x2ecc18e8659012e))) (q (q (w 0x121c00680bd1252 0x43c42c40bd838a 0x1c006892111f6 0x216205ec0bd038a) (w 0x71448a410f801a 0x31f205ec00d017a 0x6ee24d8bd50376 0x72618e81c91bf9)) (q (w 0x23ec42c84d907bd 0x786146800d1d1a 0x1a740ddc1a90375 0x24026807b001a) (w 0x79c0a1807e83cf 0x2403d80a503c2 0x50e142833c80f7 0x24052807b0179)))) (q (q (q (w 0xd7442f407b8026 0x79417389590e7a 0x1ec00689250556 0x29408d80a50012) (w 0x10945ef407b8012 0xc1413b81d3068e 0x121c6178365118e 0x23ec0c98858814b)) (q (w 0x3441c800d014a 0x214a05ec00900f6 0x1ec052883303ae 0xc3413688008237) (w 0x15c0ac818100ce 0x208a02bc0070212 0x15c049c09300aa 0x1ec05280130236))) (q (q (w 0x96c47c4057817a 0x223403d8057014a 0x22bc41c40578012 0x3b448686fd01d2) (w 0x3402b854f021a 0x24e202bc07b0012 0x4c03d81b9014a 0x7c1f48e9c814b)) (q (w 0x10c268821f068e 0x4bc29688cf139e 0x257c610812d0266 0x4c0528901078e) (w 0x1ec48d892b11b2 0xd6200fc057107e 0x240418e8659078e 0x153c08680ed121a))))))) (q (q (q (q (q (q (w 0x240098057003e 0x28840d8401f80f6 0x10c3cb40579312 0xcd40698336814b) (w 0x249447d828d1646 0x17411a800d096a 0x2404048885e817b 0x8d405e805d038a)) (q (w 0x7e004807b003e 0x24a203dcceb106d 0x14b407d40918372 0x1e453382cd0d6a) (w 0x25740ac812d025e 0xaac59c893304c2 0xc741af8220817b 0x6e443140bd817a))) (q (q (w 0x24400380bd0202 0x6e447a4091801a 0x2f4048816e817b 0xa9c494409196d2) (w 0x3447d81b9024e 0xb3403c8c92817b 0xf203cc00711fa 0x1c8c36f879b140e)) (q (w 0xaac03c895306de 0x41447e82cc807b 0x1c155803d0212 0x2414499804e807b) (w 0xc3c20b831d000e 0x24425a80bd007a 0x105c1878126807b 0xf44728b3511ea)))) (q (q (q (w 0x1a4a01ec091096a 0x12741d586310bde 0x25fc3728a070ebe 0x245c089871b0e46) (w 0xed40068ceb122a 0x24401e88e911f2 0x36c1d4403d99d6 0x1ca436282431a32)) (q (w 0x2b6c0f580970fe6 0xc7457c86590556 0x121c3288b691166 0x24c0068839000e) (w 0x23e201ec24f007a 0x4c01e404f99d6 0x7fa01ec01f0012 0x56400e834700ce))) (q (q (w 0xb44e7804309a2 0x4cc2968537119e 0x113c4ae8c21025a 0x6e45b489051266) (w 0xb658b804e803b 0xb200ec03f0039 0x4c00e890d007e 0x2400f803d16d2)) (q (w 0xfc27b8832803b 0x1ec5b48843096a 0x2400f803d003a 0xecc0688204803b) (w 0x58c255868d080a 0x19440e185d51afe 0xb60ca800d0d36 0xb40e6805510c5))))) (q (q (q (q (w 0x1e0c00b819501e6 0x9540c588a90a5a 0x342438a671a96 0x5e3588145046a) (w 0x1ca2016c7891251 0x2dc73b89050066 0x180c0068b69005a 0x4200bc017046a)) (q (w 0x8d416786b1013a 0x7c00e8017001a 0xefa004c0130012 0x4e141813703be) (w 0x5e23e89fb10c1 0xd7200eca890d21 0x197c728401f9376 0x31c2f484410216))) (q (q (w 0xc6c1ae801f00aa 0x1eec09d81390a6a 0x237447988610067 0x8c0048911125e) (w 0x8e004893b13de 0xea4162813b0051 0x200404286c50f76 0x8c18e8dc11a3e)) (q (w 0x14d415e814f0556 0x28fa011c0091222 0x11da014c50b075e 0x15c46fa8d7f04ea) (w 0x24bc11881150a3e 0x8c48e88610352 0xfd4711403d857a 0x15a421b8cb50c22)))) (q (q (q (w 0x14e429d87550f96 0x3b4c2f28b110a5a 0x147c024892701de 0x240c01e86a30cd6) (w 0x24bc46e88f3015a 0x24440d48937029e 0x8c48e82bd0012 0x247418482bc807b)) (q (w 0xbc401840498046 0x244401e80491206 0x45201ec8610012 0x247401e892f01aa) (w 0x8e43082bd0046 0x8c48180170061 0x5e15580091222 0x217c42c8ea910a1))) (q (q (w 0x20ec01988308047 0xf6011800703ae 0x23a448a85a7013d 0x5f401e82dd1236) (w 0xf600b800d0012 0xf601e888d002d 0x7a024c92b0065 0x8c29a81a701ca)) (q (w 0x7f400b800d02da 0x7a027c009007a 0x240fe85350896 0x240fe80070092) (w 0x7f400b800d0046 0x41c408401f8012 0x1540e280f317e6 0x7f429a831b002e)))))) (q (q (q (q (q (w 0x7c47588f10012 0x3400481fd0046 0xf40fe816d002e 0x28a200fc009009e) (w 0x86c3218f070772 0xd940fd85830af6 0x15c47b85c30ca2 0x20d400682ab036a)) (q (w 0x5f4489832703fa 0x8e00f80170012 0x102a01ec1010e69 0x34004835700ba) (w 0x2fc41ae4049802e 0x33ca027c0490bca 0x24a442181c5020e 0x5c29a800d009e))) (q (q (w 0x340248928809f 0xf40274049802e 0x152027c01f0046 0x240418d85bb09d2) (w 0x8c018801f009e 0x15602e8842809f 0x20fa02bc05d1071 0x190c4e4407980ba)) (q (w 0x12cc1ec83dd080e 0xdb407981bd1452 0x5c1a5866b06ca 0x6ca03dc94d1726) (w 0x18bc6d788fb037e 0x19c418b81c10582 0x256450689610e3e 0x42c2d9873d0e7e)))) (q (q (q (w 0x33343f380f301f2 0xa34263844d15da 0x2460068007064e 0x20fc155805d13a9) (w 0x244a6807b0122 0x13c285866b003e 0x2162011c0170046 0x214a027c00d0e32)) (q (w 0x2442a803100ba 0x125c24c407b9046 0x229c42989af08fa 0x2bb402e8a790e7e) (w 0x1ec18e8235052a 0x3442c800910aa 0x5c02780171046 0x217c0048855003e))) (q (q (w 0xf4483401f8046 0x7c42b800905ba 0x8e0fe8834803f 0xf62a782a1002d) (w 0x1bf400689211499 0x13e00f8017007a 0x13c01e892b1499 0xf400f404f803e)) (q (w 0x3419f8858803f 0x7e027801f002e 0x4201ec17d1225 0x15447a404f88b2) (w 0x1ee09b86f080ab 0xaac0f28a4f0751 0x24e29b817e8123 0x25ba04bc00904f5))))) (q (q (q (q (w 0x192c00b409d89b6 0x1ec36a890c815b 0x25c00f80ad0d36 0x265c008407b802e) (w 0x25e6c482310546 0x14ec2f783810039 0x24840198858803b 0x1ec0118007001a)) (q (w 0x2ad2056c0170012 0x2f615582c7144e 0x1ec00b82071045 0x1c103883b0066) (w 0x2403d8023002e 0x24cc019886281a3 0x2403d8023000e 0xce00f80170d36))) (q (q (w 0x4e409d871b0179 0xa418e87bb1d32 0x1ec011837b0a6a 0x2b406880330012) (w 0xa478580ac8053 0xa6004807b0046 0x1ec01482fd003d 0x1bd2019c017046a)) (q (w 0x20cc29a82071a3a 0x5c00f86030066 0xce004807b0046 0x2403d85350045) (w 0x3402488ea815b 0x2403d8023002e 0xd740c880bc8093 0x256432b89f70e7a)))) (q (q (q (w 0xe1454881390e52 0xaac4e387bb05ce 0x794004807b0046 0x7c00b869b0066) (w 0x15401480ad0092 0xb2024c02900f6 0x180c00b802d801a 0x19ac05b8055803e)) (q (w 0x188a024c0330092 0x263c40985e308e2 0x1cf44008ad50d2e 0xb9c37a89590e62) (w 0x7c3018535016e 0x79415580090046 0x5c00688fb00f6 0xa4019804911ca))) (q (q (w 0x5c675801e8053 0x2403d802905ba 0x2a4429685668053 0xaac0e4865909e6) (w 0x1ec05580228067 0x3d4a024c0290012 0x12416e823908fa 0xa40188017003e)) (q (w 0x126004807b0046 0xa402480b70061 0x15403d80090046 0xa402480230006) (w 0xc2024c00900f6 0x2403d80231176 0xbc404240558052 0x2403d80230062)))))))) (q (q (q (q (q (q (w 0x8c02a816d0052 0xb2042c00900f6 0x8c01480030c06 0x21411c800900f6) (w 0xe00f801700aa 0x3f4088850d0da1 0xaac04881c90d92 0x7c00b80550472)) (q (w 0x196423e801d010a 0x1ec01180290062 0xc02488ed0012 0x11b40f28032803b) (w 0xa40188003003a 0x1a84004807b0046 0x5c02a80850472 0x238c3754003803e))) (q (q (w 0x1c9432f82d08013 0x5e2f2897f0d26 0x1c5a00ec1871225 0x279460e8caf0e4e) (w 0xa650582ea803f 0x13a016c52305e5 0x22a4016403388ca 0x13e716824a8093)) (q (w 0xc2a02acc810375 0x131203dc145059e 0x216400850d09f6 0x1ee2bb8c0300f5) (w 0x1f8a048c3970cf5 0x35e2055cd0f0ec6 0xc0a589cd05fe 0x2de00f89d8815b)))) (q (q (q (w 0xc25c81cb00b1 0xe64129802d069a 0x166001833b090e 0x48419580bf0155) (w 0x273432888f28157 0x7c44b440bd8006 0x3aa453e89270bc6 0xc17a844b0a6a)) (q (w 0x247428f82de817f 0x2f411a8937017e 0x2b424282450586 0x174091814b139a) (w 0x1a6c25c40ad8006 0x2fe00188f3017b 0x1e940f6874713cd 0x155c206831f0626))) (q (q (w 0x13cc0168ae10306 0x1843188d8c81a3 0x274406385f70e7a 0x14d418782f50672) (w 0xc4c34240618006 0x90428484f9063e 0x199456380c70fba 0x18434586570cc6)) (q (w 0x35141b5886101a2 0x14d40038927094e 0x3c2c11685cf0c06 0xc056805d017e) (w 0x18400180bc80c3 0xa3422589f280c3 0x1744798937017b 0x2fe0308535015a))))) (q (q (q (q (w 0x3464788d8f11d5 0x249437484c11031 0xc29a80d11e16 0x18405f800d0396) (w 0xc056805d0246 0x147c055405d83fa 0xc091805d0592 0x166001833b00b2)) (q (w 0x176120800305c9 0x282c0b4822504de 0x1860018577094e 0xc2438a0500d9) (w 0x1a2c25482ba80db 0x8ac6eb40ab8006 0xa600185cf0052 0x494028813d0059))) (q (q (w 0x1942016c003023a 0x2fe00180ad8072 0x66400884091ab1 0x299c0c588a90822) (w 0x38ec13f812d119e 0x201c74f8b73086e 0x121c47a80830b56 0x3449480bf03ca)) (q (w 0x24ec48680591086 0x34401f888c81a3 0x2102068c93b00fe 0x35602c80d3817e) (w 0x1d9206dcb6b11e5 0x1e844b289e504fa 0x3d407f897f0dc2 0xb2c39e87410e8a)))) (q (q (q (w 0x2ac430830f0672 0x249c31e86450406 0x173c03082971af2 0x1c0a5892f126e) (w 0x2fc001806d01b6 0x36e09288ee8157 0x180c00181f7189e 0x34406a80bf0156)) (q (w 0x237c1b5875a8157 0x37fc74a8e93023a 0x2fc05580d5923a 0x2ae00180d1090e) (w 0x3441c85e516ed 0x3160628dfe81cb 0x2da441f80e5106e 0x164420806d1062))) (q (q (w 0x294a072c0ab01a2 0x70415481311666 0x339414082c3056e 0x7945b981330b56) (w 0x65a074c0030106 0x3cc0168131047a 0x2e2016c00301d2 0xc3c165833914be)) (q (w 0x88c5b98861005a 0x2374497805903ca 0x16ac2e780e50106 0x23cc0688029124e) (w 0xa600180ab008a 0x1d143d280b1016d 0x1b9c506897f0e6e 0x16ac36e86e30dca)))))) (q (q (q (q (q (w 0x1f5c0c48c8c805b 0x5e42f2832f1682 0x2c622585ad051a 0xcf45bb81db0e85) (w 0x218405889270aee 0x112c2d6828d0106 0xc02288f3126e 0x35407280ab0052)) (q (w 0xa600180d1090e 0x23ac0fb812d1755 0x2da4036800d11e2 0x4b402487148163) (w 0xb40ac8c4101e6 0x236442f892b124a 0x121c05880831102 0x340368b69055e))) (q (q (w 0x20c1468ce4805b 0x31447489151236 0x1b45b482af005a 0x3440728029001a) (w 0x1cac4f440298156 0x1c644938dd7126e 0x52c02288f30a6a 0x52c355402d8006)) (q (w 0x3b4c04f40498006 0x24dc02288f3124e 0x27e001851f0092 0x2ae00181a10fc5) (w 0xbd427081f11335 0x52c6a180ab061e 0x2ae0018577044a 0x2cc46f80b50115)))) (q (q (q (w 0x2ac079811d16f2 0x15dc1e781d50296 0x24dc79d881f0356 0x114479851f0092) (w 0x247404f81370006 0x244402c8841005a 0x31a016c93b0052 0x5643878b330cc2)) (q (w 0x1d1c3738a0113ce 0x1e1c0fc88c10f4a 0x20c46e892f0a6a 0xc02288f310c2) (w 0xa448880591082 0x17e4508408b805a 0x198c16c826f08b6 0x1a7c6f881750c7e))) (q (q (w 0x22c48e851f0b9e 0x2862045c0031276 0x21840f18b791666 0x24bc09b8013077e) (w 0x20c014891111ba 0x164420804511e6 0xb40458937051a 0xb605f80138006)) (q (w 0x3401f829d11e9 0x210c0148013007a 0x9a2045c02d00b2 0x12ac1ba84a51946) (w 0x22143218975095e 0x1fc47a83650706 0xa401e80591086 0x3449489390b52))))) (q (w 0xa74001802d0026 0x210c014803d0116 0xb4009800d00b2 0x3b478582dc80ff) (w 0x2fc006883905fa 0x16401e80bf057e 0x1fc00980ed05ba 0x598052))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,792724804889280552),(1,53),(2,1139534415615606897),(3,67),(4,1274554980107476996),(6,2040039),(7,56221839806623085169639464),(8,14631420108),(9,16644743292),(10,102767402377213166832230452),(11,8377501758491631442086794493608009),(12,102765631381665463088619572),(13,139103322218702),(14,14362312790),(15,122416726221243987178045469),(16,1121519462786007127),(17,14362001432),(19,154484739457046),(20,14430150780),(21,139103321653272),(22,14295203880),(23,128450877253388956818538501),(24,8322211925),(25,119860794826897),(26,119860593524838),(28,136901613223976),(29,1117016417613045964),(30,136903559970902),(31,16174981321),(33,14899929235),(34,136353737678900),(36,1139543211977179176),(37,12013690932),(38,1121520016971981000),(39,1080990919263183049),(40,9798992004),(41,47833453920278),(42,77380587543789187997696153),(43,1035945025773289496),(44,14295203864),(45,13578244852260778344493),(46,1017933926738804908),(47,549499634658893865),(48,1085494518219448360),(49,8486398591398317195304),(50,76473450416678704055296052),(52,15385147560759206051860),(54,14430150857),(56,8892402629997194018868),(60,1080981022047076376),(61,1085494518219350169),(63,16913178748),(66,1069617976785573654998268158018),(67,178283314408939000453610389508),(68,67103316034428390252683272),(70,1080987619922878516),(71,84121834545192),(72,127008023109785),(73,549495785898238025),(74,8855396523266553290864),(75,1153054010859233440),(76,1711436586065502237),(77,84121834528808),(78,1153060609002799268),(80,7748182559818357654923888069771280),(82,8191322726218802954264),(83,110511187370024),(84,63472908698508310521963696578818850860),(86,16710533160),(92,6003850754158260474279089695547413),(93,7637857366808617689224),(94,508960090515644457),(95,2039848),(96,130870832136730328248426521),(97,563003285909987413),(99,8188051516),(103,127007820882013),(105,10200875032),(107,53332488675353),(108,9150485806876442435604),(109,118211795263540),(111,262472306053458114634320543810),(112,1080980466318450781),(113,15385652018895737552981),(115,1085487370789486725),(117,123709353992340),(118,16980582625),(120,968358592548855860),(123,3394583743570108399636),(135,16710942748),(139,9187559530271441494054),(140,84122639949876),(143,84122639835188),(145,117108257234996),(148,468430988846964744),(149,120960977658043),(154,76473745654658074508828724),(158,14430101639),(159,10268893316),(160,1117010915356762244),(161,7932775553768599904304),(164,1062184593820073212894859436052),(165,11073388584),(166,18858360854),(168,14906410533869492445222),(170,7268454060938689224729),(173,127008492937348),(174,7859002109165579575348),(175,828760198239789108),(176,8892299031260832145448),(178,123160135106767),(179,49185168203596018723410627093334376484),(182,123155570753623),(185,3837251556495415623697),(189,14906365385719207501862),(198,29319587378408007435190284),(199,828759099466383400),(205,210015110357039),(206,68726724984854),(207,828752501658509364),(209,549501283926335529),(210,1040449724912705576),(214,614083246664772770601980952628),(215,8302016735000147902566),(219,828753601908244520),(227,1139543212849635529),(229,136901614051380),(231,139103388934184),(232,6936804518167793008680),(236,11074052148),(244,62129319591983),(247,96218475716648),(248,127005338427432),(249,77682819030195499271618612),(250,33853944744784538091667500),(254,14362550358),(256,269902968419197943425664499761),(257,56631359037513),(262,132503634845736),(264,62128917184591),(265,1032474032692810695355735900166),(266,132503030603816),(268,132503030849576),(270,828759099600830504),(273,136351858229289),(274,124257967702056),(275,846779546632224820),(276,9150648028283591532708),(278,876646),(281,3925312289969836740056860765980560415600615442),(282,16711360552),(283,623994323872359171437967605800),(287,1080990918591979673),(288,12483674284),(290,828760198978109492),(291,132505447014564),(296,1153060609002537124),(299,1080947480969519125),(300,132504910110856),(302,1017911383931650100),(303,1121458436534861846),(305,33854018585804027250221100),(306,128461577598984191853609007),(307,14832083004),(309,72543482182154136499462196),(313,136904298405940),(316,139104932864184),(324,8486331026406911295528),(329,9335137999664616996916),(331,129755525840936),(333,8892344071655152361618),(335,68725181382685),(338,1013432526336352469),(343,1080990367828746281),(346,12550823988),(349,846774597487591476),(353,846777896022474804),(357,262472607473148178360397144084),(361,487305120910400206264725352912827751809070),(362,103916265316404),(363,101715899752500),(365,139100906020916),(366,123159664394264),(368,72846303982416546102673448),(369,64080447983982726102556724),(375,9445872477611964604468),(378,139100905914420),(379,792724803009544232),(380,1022420481855488052),(381,6491064351629762090302364765593606),(383,1022418281489924148),(386,139102919499972),(390,3129451),(396,1139543212849496240),(404,307041168527758110209454997532),(406,1139508573870653492),(407,111225344837137535037153321),(408,1013430876867469457),(418,1139542110049198132),(419,981902929958609095),(420,26374619235),(423,9150553449942234652822),(424,3579051196402100281349),(429,122609976590540),(432,959376132037197876),(433,8117526774614909304884),(435,1121528813467148340),(441,954875284611965060),(443,1013430326977044532),(446,7748326147773932134452),(449,8855396536463914467380),(452,62128917282833),(454,968384434159108228),(455,67077793439785),(457,1139540462795194523),(460,990910129816936500),(464,1035941177416278150),(469,841831266642862133021270769670),(482,34155733495824480477560849),(486,124833028324967153003733030),(491,15053020595190753755202),(505,841824919413315696059228405764),(508,126034501605920164077404172),(509,124258303909940),(521,68725987008537),(523,9335174030109628235964),(546,1585329197751574557),(554,10331293683938851233812),(559,16711360564),(560,9335070434673411792948),(569,75319096844310),(584,138546787024920),(592,3579051193655401619481),(595,132506654711860),(604,140754199715892),(609,14227914836),(627,136354543165644),(630,1139543211977023664),(643,1585335794821341257),(659,138553499295956),(681,1585320401323024457),(682,8389091350),(689,139104327958624),(709,3579082725447514112020),(735,20805214246),(736,122414069709922598360596484),(740,4575296993365510701100),(752,1135039063399170220),(761,13503521126143398363182),(844,132504910110884),(854,3221536790),(858,1823994134176776196),(859,1842008532686258180),(865,69288159443514898147943011749539758086),(869,3481873),(880,3449113),(882,3514649),(883,3547417),(890,9482747966750479745108),(897,13023869716791220813832),(900,3547433),(903,1783483730447679532),(907,14942340130748496445506),(908,56631359103001),(914,1860048775491149894),(920,3547447),(923,3481897),(931,3547457),(952,2271892346101135253292025345753104),(960,31433842382079911780335624),(967,139104395755684),(970,1580821747216007212),(976,3514721),(985,3449191),(1000,3481969),(1014,68725785681942),(1043,123709756727431),(1045,138552828133500),(1063,2271904725501417417617634327117868),(1076,27716960366),(1092,1017930077441392789),(1109,1121506268646277172),(1124,3394583752915957219336),(1127,14698602646),(1128,3579051193653321211912),(1137,1787965337627713540),(1169,15090697706924220629017),(1187,25636610142),(1191,1117002668414541833),(1192,37783101155903134801010710),(1196,3383607),(1197,2547993),(1200,3416445),(1201,4612172460519632535612),(1202,25636380763),(1206,210014909112423),(1215,3383679),(1216,3137917),(1217,1013428127551529110),(1223,1067469668241768532),(1230,2793793),(1233,8855446084306689687696),(1239,3416405),(1244,1071983710745862152),(1250,463918595274252313),(1254,101715093651496),(1255,122060220735623),(1256,6308724774),(1262,25994340200031293565616132),(1267,21475221545),(1271,139104865665236),(1272,1819630178432000029),(1274,112713432350856),(1280,175924880678941),(1282,118211594494087),(1285,132506655056079),(1286,3383655),(1290,1878051627853185044),(1292,270242367599198216),(1294,2547772),(1295,8389361724),(1308,83571273113624),(1312,68725986787357),(1317,9187433413538822389784),(1321,4026941478),(1325,68727664812061),(1326,32039854985043498058162180),(1329,1819630178902294557),(1331,122060220833942),(1333,138555177173089),(1353,900803498021822473),(1354,792315781208162599688567537693),(1355,1711498158918287452),(1361,3449129),(1364,9335137995815655211208),(1366,4612235510914415722556),(1377,562996688168976413),(1384,1117016417478811854),(1386,21475172369),(1389,208915598639164),(1397,1585329197751697481),(1400,21475762217),(1402,68727664902204),(1405,1135039063399170237),(1407,8389402653),(1410,1008928926910283980),(1429,1860055372158091323),(1436,463910897149222919),(1441,34156139369260889183748144),(1443,3579051200253008257044),(1454,27716730918),(1459,3579082725447514095624),(1460,16980582641),(1465,20892398829576),(1472,1002816059322052934992117514246),(1473,7584145449),(1485,8389361693),(1498,136905372737720),(1500,1040455223410835663),(1501,123709756727494),(1506,33551491928950896100589612),(1512,1585320400853246025),(1513,139104395616420),(1521,8188182588),(1533,131951059410985),(1537,132506319429833),(1541,25636610158),(1542,138553900974141),(1543,138551887462461),(1546,68725987065948),(1547,6510305365),(1549,20803952659),(1551,193520556793941),(1556,13208337187768711561257),(1564,210027525054511),(1567,1585329197751640141),(1568,1261048030589820950),(1570,1585335794821406800),(1572,208915598762076),(1581,1261054627659587589),(1589,1720568579890094159),(1597,25636487227),(1602,1819512527466668073),(1604,468400752277372936),(1605,16644022333),(1609,32987026718728),(1612,1139540462862303419),(1618,1153060609002537147),(1620,210014305001551),(1621,1589821251701121029),(1623,14942340134597927993410),(1625,436900846605934617),(1627,1117003217700716560),(1629,1585335794821480477),(1640,118211594543305),(1650,468430989316923400),(1653,16712081633),(1662,122060220711091),(1690,210014305050718),(1697,15839584420),(1701,118211795796118),(1704,139104932995256),(1708,120960709206212),(1713,1585320401322975249),(1715,122060220833927),(1719,3579051193653321211926),(1723,8389304349),(1724,139104396001444),(1729,12544222866020157857817),(1730,13208364209916567166983),(1735,62129319952425),(1739,15053034108739421585474),(1760,210015110307927),(1762,1013428127148482695),(1766,22541666254865),(1771,139104396042404),(1774,262470492295739760873408970758),(1786,1153045214430617760),(1792,123314344747336099095494722),(1793,170428396429350),(1812,122060220457095),(1844,13503521126143398363185),(1849,130857387704455),(1852,210015110439015),(1871,3837251556495415623705),(1872,309517049676330112222436499502),(1895,1080990919329956006),(1897,1117019159009239113),(1925,463924093772177449),(1929,13208377720715449483311),(1936,136349643087893),(1967,21475762193)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2588912 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x22e475871911d1 0x27e00182db1949 0x14d409b814d1881 0x2c64e289148157) (w 0x3401f808b0156 0xf1440c408b81da 0xe0c1828033026e 0x1c64475892506ca)) (q (w 0x2ae001800d0a6a 0x205c147807d0f01 0xc14019813703ca 0x24542d483650706) (w 0x34055891b11d2 0x2492019c00301da 0x3429a89c5017a 0xb404580330162))) (q (q (w 0xa401e8059001a 0x4e03f801301da 0xe642798b9b10c1 0xa60fe80030026) (w 0x1ffc3d08cbb10c1 0xb600985351b82 0x6a427382670ad1 0x4422d88610646)) (q (w 0x3ac009800306ee 0xc016816d0246 0x13cc5cd80128067 0x1a8c43081a91bea) (w 0x44009866b0066 0x5b409180eb06ee 0x21040148003005a 0xb64ac83cc8053)))) (q (q (q (w 0xce0f283390e7a 0x3a8202cc00301b5 0x66c4b283390a0e 0x1b9c4bf87450f4a) (w 0x196404986dd0dca 0x196452d886080fb 0x2474045c01300ff 0x253c10a82f68127)) (q (w 0x299a033c00300ce 0x93401740ab825a 0x19c1a980f30492 0x356425680a90d6e) (w 0x144c6cb81dd03d6 0x67417684f309fe 0x25fc60d80ab143e 0x17c439e874312b2))) (q (q (w 0x2f8c19c80c70bde 0x11449780070cb2 0x52c123803b090e 0x218400983230052) (w 0x24dc03089270126 0xd8a017c0031222 0x2ee4739859d15a2 0x178c2f289270aee)) (q (w 0xc8c243865917c6 0x24c00188610026 0x14a017c02f1222 0x23cc1bd81371916) (w 0xa4022802f0026 0x322c0ce403b8006 0x249c6a185c3026e 0xbc0a580130076))))) (q (q (q (q (w 0x7d2017c0030052 0x141c657403b87de 0x25645ae87a102f6 0x56405c87010e0e) (w 0x16ac672807d16e6 0xc041800703ca 0x135c1008af480a7 0x3224158841b0a26)) (q (w 0x294c02f8a1f13a2 0x19640f280070646 0x16ac041892f00c3 0xbc014801311e6) (w 0x19e0018861008a 0x12b441383611775 0x249c5dc8ad1035e 0x121c045891d00ce))) (q (q (w 0x21a2033c0031222 0x55c4dc86dd0bc6 0x249c0418659026e 0x114479802f138a) (w 0xc009802900ce 0xa422f88308053 0x359c052402f8006 0x30a2022c9470a5a)) (q (w 0x4b431b8d4b06ea 0x1cc43d982ed05ce 0x16ac02288010ff6 0x3422f883903ca) (w 0x1b401740458006 0x1640228012805f 0xbe0178029017e 0x11641c81a3107d)))) (q (q (q (w 0xa946b3804300a1 0xbc011404d809a 0x303c5208850805f 0x17a033c66b11d2) (w 0x19642d580530b6a 0x14c52d885880a7 0x18442b40538cb2 0x14c48a89170b56)) (q (w 0x1b400680670106 0x1340098029017e 0x136014805900da 0x2152029c0bf0051) (w 0x239c04185ab00c2 0x24244858013007e 0x79408b8029001a 0xbc026890900a6))) (q (q (w 0x2142017c029001a 0xce2026cf0b15fe 0x20043a3804d181a 0x136006866b1b82) (w 0x6ac4018a930251 0x20e441885ab012e 0x13416e86a10972 0x16600184b5001a)) (q (w 0x7946078a1d05d9 0x98a02fc137138a 0x1fb42aa841b050e 0x30340418be31432) (w 0x16409b805f11d6 0x14c006802f0cd6 0xfc30180130cb2 0x363c03c403f8052)))))) (q (q (q (q (q (w 0xa40098535009a 0x17e001808c80b3 0x25440e8bfb02e5 0x1140d188ab0396) (w 0x16416e805f055e 0x12d4014800d03ca 0x4c32c8053005e 0x4fa022c003007e)) (q (w 0x6a40b5817102ba 0x13409180210396 0x4c02280571072 0x14c0178029001a) (w 0x17c48d40218006 0x1cc44008e7911e2 0x4dc4e281e505da 0x2162022c0130826))) (q (q (w 0x245402f88eb12a2 0xa40068045124a 0x840098413026e 0x4e029802f007e) (w 0x8600189cd1081 0x20cc4118437168d 0x1441a281190632 0x10410c800f043a)) (q (w 0xd4c17a82db01e6 0x35e414b82f905fe 0xc0a580130b9e 0x44095820c801f) (w 0x5840538699031e 0xa22008c0030296 0x1a2014c0510136 0x358c122879b01e6)))) (q (q (q (w 0x854106881f056a 0xb84014808f031e 0x2184008832311e6 0x2104281819f0a4e) (w 0x8400784911206 0x8c0a5854f0026 0x3344d1400f8006 0xbd411382408023)) (q (w 0x63c0db82ef03de 0xbd2017c003011e 0x26c0e881b703e2 0x67c01780510052) (w 0x27d4008402f8006 0x6dc0318e2907a6 0x29c1358029031e 0xc0a5819f034a))) (q (q (w 0x283478982d28023 0x1e64317865b0cba 0xc8c4b1855b155a 0x140c4938ed310c2) (w 0x24dc2258491046e 0xc009890311e6 0x2d0c17a8018807f 0x63c0db827f03de)) (q (w 0x52c0cf8029011e 0xc2ad879b135e 0x240c43085051da6 0xba00cc44b0026) (w 0x15dc6a1888903e6 0x24dc479803f0032 0x153c00380130022 0x8c00780210296))))) (q (q (q (q (w 0x1242007c8410006 0x27c2008c00300fe 0x32641204019803e 0x129c2fb82d50043) (w 0x4c55482931bae 0xe3201fc0030b9e 0x5041a784cf01e2 0x1a643c7864306d2)) (q (w 0xdf2020c0031af2 0xe341a3848f0726 0x28c238825907a6 0x2772022c0030b9e) (w 0x824159806b00ea 0x1ab44ac8aa305ce 0x2b54145873d0e82 0x504022804d903e))) (q (q (w 0x7040ec82d705aa 0x1ec49381e50082 0xd5450a40458006 0x27c400c87170f36) (w 0x1cfa029cc170a0a 0x14402380530426 0x1414079811f0232 0x2f4c15d40478006)) (q (w 0xdfc36140578006 0xcc39f86390566 0x15c187833914a6 0x141460b8203008e) (w 0x4c481892f10c2 0xce47985ab03ca 0x6141aa844107f1 0xc4c38b85c90f36)))) (q (q (q (w 0x280400c89e700a6 0x305c282833913e2 0x82c00f817a8033 0x1d144ac8aa30f42) (w 0x80c00c873d0e82 0x16ac01981c110c2 0xfc479892703ca 0x19ac481892f008a)) (q (w 0x3c00380130022 0x1c0c6b1401f8c06 0x8201fc0810516 0x132010c5f705ea) (w 0x249c0d681e5034e 0x10403d81c103b2 0x106001807f0922 0x1d040d38aa302cd))) (q (q (w 0x64023881f0282 0x80c01f81c103b2 0x180c0f285ab0066 0x141433588f3125e) (w 0xc43080131206 0xa4c25380208067 0x173c01989271552 0x4c00f80410022)) (q (w 0x2444001800f000e 0x2e0c49340119082 0x21040078937047e 0x24da00fc0111222) (w 0x33c2ad402195e2 0x1f443d0832f124e 0x16b401087430e8a 0x23cc49b844b0026))))))) (q (q (q (q (q (q (w 0x3e0078011003e 0x30a008c1ef036d 0x4c48180310a06 0x31ac734400f801e) (w 0x5ec1818c7b03ca 0xc3419e8339190a 0x7e19e828d0f8e 0x155c2ad85310075)) (q (w 0x248c1eb402198d6 0x2a5c00a4033983e 0x5600189af12c2 0x30e40508447109d) (w 0x1fe419e8c450d26 0x5439f87290f36 0xc8460a8c170a6e 0x52c50f830f062a))) (q (q (w 0x19b200ac0030cb2 0x1e943f988010042 0x196450f83210182 0x25fc3a2801e8043) (w 0x32bc36e86e512b2 0x155c2a98bd10066 0x35e43218228803f 0x52c00a893b0b9e)) (q (w 0x244449780131206 0x56001893701ae 0x3740bb80770011 0x23446b784a10602) (w 0x1dc41f883eb031a 0x14142ab855b0a6e 0x1702004cdcd182e 0x1cc437389f11836)))) (q (q (q (w 0x243d28cab0e8e 0x141449783a5002a 0xba200ac0131206 0x30e438788e301ee) (w 0x1ffc18f8313067a 0x52416587450e5e 0x24bc00a88f306a2 0x3c8400989030a0a)) (q (w 0x21840a780131206 0x9a00ac007001e 0x2a52013c15301ee 0x9461f8d83133a) (w 0x4bc09980871956 0x96282815302b2 0x1d143d28c3f1529 0x9601286e50dce))) (q (q (w 0xe24012843d0421 0x305c4308f210a0a 0x24bc0098903029e 0x540078007074a) (w 0x15fc071857c804b 0x316c2228a5c8077 0x1b843d08ca91b06 0x1d043a2897f135e)) (q (w 0xcf460b873d0e7e 0x21841d2892f051a 0x240c0078015004a 0x1d1c53140258026) (w 0x1bc09787a50d6a 0xd445b3858b15d6 0x1c4308f210a0a 0x4c481800f029e))))) (q (q (q (q (w 0x94479844b125e 0x117c41f400f802a 0x3c001849116d2 0x4c5258650802b) (w 0x2b400740258006 0x117c007403f8006 0x4f41ad40418006 0x300c1fd8051139e)) (q (w 0x10451c40458006 0xc22f4015802a 0xaec39485be8083 0x4c44480030076) (w 0x4c37a864a8077 0x4b423983d4808f 0x39c2c188cf0c3e 0x334402881d906d2))) (q (q (w 0xc0228643140a 0x218c2968cb2808b 0x24a40f280450086 0x19445b4864b0072) (w 0x340238031007a 0x10e00a800f0006 0xdcc00583a10111 0x5942008b0511ee)) (q (w 0x7944e280830c86 0xe46bc809d0b06 0x23944828d51026a 0x153c261898f0dea) (w 0x2e0018013001a 0xc3c022c2e30585 0x160c0aa8850808f 0x105c2e78135061e)))) (q (q (q (w 0x136001801311ea 0x1c5c491895b02f5 0x2e2029c5011c02 0x7c46487a50e12) (w 0x4bc0998ddd00a6 0x16ac1018b731d3e 0x20c494893303ca 0x7a02bc003182e)) (q (w 0x40c3a2885b0f42 0xc3c2798c930672 0x105c34d8135013a 0x20c009800d00ae) (w 0x2fc0058003009a 0x3c00a80070086 0x4c57f88528017 0x31244c0830c8087))) (q (q (w 0x2fc010c5030042 0x3c003800b0086 0x4c070400b802a 0x1cc435a81508087) (w 0x243d28cab0e8e 0x9c097813310be 0xe9400989011256 0xe40f2804304ae)) (q (w 0x4c480814f0ca2 0x26001800d124a 0x1b843d08bd10065 0xce2013c7410e8a) (w 0xe41018027008e 0xce00180130296 0x1e9419487311c05 0x9c00f80190672)))))) (q (q (q (q (q (w 0x80c140828700a6 0x7940418c89182e 0x24ac01982af0006 0x24478800d124a) (w 0xfa004c0131202 0x3c00a80090042 0x4c0058901000e 0x2e012800e8013)) (q (w 0x16a4146812d0285 0x194441c803904be 0x56001800d08be 0x6600180130089) (w 0xc401180150011 0x29aa005c00f0016 0x24005866b0c06 0x2e0c261400b801e))) (q (q (w 0x194401c80158026 0x2e0c01c401f8006 0x8ca010c0030ca2 0x1b843d08c1b1952) (w 0x1d043a2895912fe 0xa3419e8c170e7a 0xe400f8021045a 0xf200fc0030ca2)) (q (w 0x1c00f40218062 0x260058009001e 0xc0098a4b1769 0x4c48088f91206) (w 0xc15d400b8012 0x7e0018118801f 0xad2012c0030095 0xc0ec40278006)))) (q (q (q (w 0xf600182728067 0xbd201fc00305dd 0xc1a240438006 0x11e0018460808b) (w 0xcb2025c00304b9 0xc038404d8006 0x15e001849080a7 0xd9a02cc003094d)) (q (w 0xc032405f8006 0x18e001822480c3 0x52a01cc0030071 0xc4e640658006) (w 0x1a6001819e80cf 0x8da035c00302bd 0x371401440038006 0x1b6032806700d2))) (q (q (w 0xa4021808f0021 0x19403380690032 0x7c02682408023 0xa6c04f8271004a) (w 0x247434f84ed038e 0x1a7c02a401f96d2 0x2da42c2801f123a 0x240058031003a)) (q (w 0x33ac420401d80ae 0x2400e801f906e 0x7602b80090ac6 0x9600480411239) (w 0x17c014cd7710c1 0xb60f2802c8063 0x2c00e80310049 0x24da00ec009003e))))) (q (q (q (q (w 0x20fc004891b007a 0x3448e401d803a 0x7e00e8009122a 0x16402985f70481) (w 0x33ac49380258026 0x15c2e7869f013e 0x56c01980e68063 0x282c0a28545119e)) (q (w 0x2b0a019cceb124e 0x11f4031886106a6 0x2caa01ec05f0aee 0x17cc13187c30692) (w 0x25fc4a38c0b0a76 0x2b6c14082870fd2 0x21842888323053e 0xcc011847d007a))) (q (q (w 0x74493800b0062 0x2102005c01f00be 0x740058839001a 0xbc33f80188017) (w 0x6603280671a86 0xe00980670005 0x2c492800d126d 0x35dc42b400b803a)) (q (w 0x2da448f801311f2 0x76004891b123a 0x94400d845b00c1 0x24ec032869f0092) (w 0x240a00fc01d19d6 0x8e67580130052 0x90200fc01f003a 0x71c276803f04e2)))) (q (q (q (w 0x2f12017c69f013e 0xa1c2c884fd0a1e 0x83c31b82b10756 0x1cdc09982e706f2) (w 0x26bc4ac8a0d005a 0x1b7c36e86e316e6 0x23cc22a80830b56 0x24ec4308f21005e)) (q (w 0x4c0f28903125e 0x53c6758223000e 0x1a7c04f8024805b 0xb4493893b0b9e) (w 0x7400f802319d6 0x35dc42f400b8016 0x7449b80ed1272 0x2e009800b1202))) (q (q (w 0x7600480bf1239 0x24740068b831229 0x76005801d0012 0x14200cc04f0031) (w 0x134467e814700d6 0x14b4317858f06ea 0x7e2f28d350d26 0x7a011c06d0055)) (q (w 0x9e200fca0d12fe 0x8c00840258072 0x210400c80251082 0x2c3018057004a) (w 0x1b40694011803a 0x2644304019803a 0x23cc769801f0fd2 0x8d40348903124e)))))))) (q (q (q (q (q (w 0x1964032801300ce 0x2fc00580191082 0xc42040198022 0x443358019009e) (w 0x7405f800b0c06 0x6ac05d80048007 0x32dc40f827f0662 0x322002cf5f067a)) (q (w 0x32a008c43f083a 0x4406f80af0892 0x4403983f28023 0x6c198881f0522) (w 0xba409681331306 0x34d431986310cbe 0x26bc3658c1b12da 0x1cfc3a1895912fe))) (q (q (w 0x144308f210e7a 0xe940a784b51276 0x240c4938029125e 0x2c00480070026) (w 0x16001801d017e 0xbea008c0bf10c1 0xde4392873d0dba 0x7a459c850f01be)) (q (w 0x12d40088103093a 0x18c43198d35125e 0x23cc769896d0cbe 0x4c4818927000a) (w 0x2400580bf0006 0x16c3ca4011800e 0x283400b87d104ca 0x1dd43bd87470e62)))) (q (q (q (w 0x34d431980110efe 0x12d40048c7b12da 0x3b4c49385e5125e 0x2fc005800511e6) (w 0x21845c08a628023 0x1b9c3d98c1b1b0a 0x20043fd87470e62 0xc49780070022)) (q (w 0x23cc76989270bca 0xe05f800b000a 0x161208027001d 0xe5c0f8805d0069) (w 0x3e2c2859d0b3e 0x1602281f10009 0x1476782710001 0x2fc49d81cf001e))) (q (q (w 0x100c1b980371112 0x13c00980650afa 0x18c0058603003a 0x212000c0030aee) (w 0x24bc173803b0e62 0x3b3c15481dd1206 0x178457d822f0096 0x18c20180010cd6)) (q (w 0x15dc02788890afa 0x4c03280bf0006 0x2c3018009000e 0x24a2000c4b5003a) (w 0x2c5c1892701da 0x11a001c01d0002 0x1514048815b119e 0x15c4208577028a))))) (q (q (q (w 0x1600e8003001a 0x53c4818f2101b1 0x4009828d000a 0x74001804f001a) (w 0x2162001c00b0c06 0xe3c00984c3053e 0x2c14680030cb2 0x3443040058002)) (q (w 0xe3c261829f000a 0x19640008013051a 0x240a000c00b0006 0x27ba001c013017e) (w 0xa4002c82b0042 0x2fc00180130002 0xa3414f88608007 0xc00a8013000a))) (q (w 0xa7c087800b0002 0x1432c838f051a 0x2c0098003002a 0x2) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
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
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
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
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h15 h16 h27 h28 h32 h44 h58 h59 h63 h64 h78 h79 h108 h114 h116 h122 h123 h127 h188
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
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
  have u31 := (R u63 (R u32 (R u27 Z1560 27) 32) 63)
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2588912 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3886,(R u1 Z3 1),(R u1 Z3 1)⟩,Z995,(R u101 Z1936 101),(R Z2858 u127 127)⟩,⟨⟨Z160,Z4009,Z160,Z160⟩,(R u32 Z1187 32),(R u57 Z2074 57),Z3200⟩,⟨⟨Z471,Z4120,Z471,Z471⟩,(R u21 Z1455 21),Z2340,Z3508⟩,⟨Z677,Z1782,(R (R u114 Z2592 114) u122 122),Z3716⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3916,(R u1 Z37 1),(R u1 Z37 1)⟩,(R Z1037 u116 116),Z1983,Z2900⟩,⟨⟨Z184,Z4030,Z184,Z184⟩,Z1227,(R Z2142 u58 58),Z3307⟩,⟨⟨Z500,Z4148,Z500,Z500⟩,(R u32 Z1515 32),Z2369,Z3568⟩,⟨(R u79 Z774 79),Z1814,(R (R Z2644 u116 116) u123 123),Z3762⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3937 u60 60),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 (R Z1075 u69 69) 85),Z2022,(R u121 Z2941 121)⟩,⟨⟨(R u79 Z346 79),Z4080,(R u79 Z346 79),(R u79 Z346 79)⟩,Z1296,(R (R Z2194 u44 44) u59 59),Z3335⟩,⟨Z542,Z1659,(R u79 Z2412 79),Z3616⟩,⟨Z883,(R Z1843 u44 44),(R u101 (R u85 Z2746 85) 101),Z3816⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z3958 u60 60) u78 78),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 Z1130 21),Z2048,(R u63 (R u57 Z3118 57) 63)⟩,⟨⟨(R u65 Z434 65),Z4099,(R u65 Z434 65),(R u65 Z434 65)⟩,(R Z1339 u122 122),(R u101 Z2307 101),Z3434⟩,⟨Z599,(R u114 Z1750 114),Z2471,Z3661⟩,⟨Z943,(R u101 Z1894 101),Z2803,Z3854⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3900,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z1010 u28 28),(R u101 Z1940 101),Z2866⟩,⟨⟨Z172,Z4013,Z172,Z172⟩,(R u32 Z1197 32),(R u121 Z2096 121),(R Z3207 u122 122)⟩,⟨⟨Z475,Z4126,Z475,Z475⟩,(R u85 Z1487 85),Z2344,Z3515⟩,⟨Z690,Z1788,Z2604,Z3722⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3922,(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z1041 u116 116),(R u101 Z1988 101),Z2909⟩,⟨⟨Z188,Z4037,Z188,Z188⟩,Z1235,Z2161,Z3318⟩,⟨⟨(R Z508 u78 78),Z4152,(R Z508 u78 78),(R Z508 u78 78)⟩,Z1525,(R Z2379 u78 78),Z3574⟩,⟨(R u79 Z810 79),Z1821,Z2654,Z3769⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z3943 u78 78),(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 Z1083 21),Z2027,(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨(R Z378 u16 16),Z4084,(R Z378 u16 16),(R Z378 u16 16)⟩,(R (R Z1312 u28 28) u58 58),Z2214,Z3351⟩,⟨(R u79 Z551 79),(R u37 (R u1 Z1678 1) 37),(R u79 Z2421 79),Z3620⟩,⟨(R Z908 u50 50),Z1851,(R Z2775 u50 50),Z3825⟩⟩,⟨⟨⟨Z146,Z3983,Z146,Z146⟩,(R u21 Z1145 21),Z2052,(R Z3155 u127 127)⟩,⟨⟨(R u65 Z446 65),Z4105,(R u65 Z446 65),(R u65 Z446 65)⟩,(R (R (R (R u27 Z1364 27) u28 28) u31 31) u59 59),(R u101 Z2316 101),Z3441⟩,⟨(R Z613 u108 108),(R u114 Z1754 114),(R Z2483 u108 108),Z3668⟩,⟨(R u27 Z954 27),Z1905,Z2813,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3906,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z1015 u28 28),(R u37 Z1960 37),(R Z2880 u64 64)⟩,⟨⟨Z176,Z4021,Z176,Z176⟩,(R u32 Z1202 32),(R u121 Z2109 121),(R (R u63 (R Z3232 u59 59) 63) u64 64)⟩,⟨⟨Z479,(R Z4130 u60 60),Z479,Z479⟩,(R u32 Z1501 32),Z2348,Z3522⟩,⟨(R Z695 u16 16),Z1799,(R Z2616 u59 59),Z3746⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3928,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1061 85),(R u101 Z1998 101),(R u57 Z2924 57)⟩,⟨⟨(R (R Z297 u69 69) u78 78),Z4041,(R (R Z297 u69 69) u78 78),(R (R Z297 u69 69) u78 78)⟩,(R u57 (R u27 Z1248 27) 57),(R Z2168 u122 122),Z3322⟩,⟨⟨Z516,(R Z4157 u60 60),Z516,Z516⟩,(R (R Z1550 u78 78) u96 96),(R u63 Z2385 63),Z3579⟩,⟨(R u21 (R u1 Z836 1) 21),Z1828,(R (R Z2671 u50 50) u60 60),Z3786⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z3949 u78 78),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1104 85),Z2031,(R (R (R (R Z3102 u108 108) u116 116) u122 122) u123 123)⟩,⟨⟨Z401,Z4090,Z401,Z401⟩,Z1317,(R (R Z2221 u108 108) u123 123),Z3412⟩,⟨Z567,(R u101 (R u65 Z1704 65) 101),Z2437,Z3645⟩,⟨Z923,(R (R Z1868 u108 108) u116 116),(R u114 Z2791 114),Z3829⟩⟩,⟨⟨⟨Z151,Z3992,Z151,Z151⟩,(R u85 Z1159 85),Z2056,(R (R Z3181 u58 58) u64 64)⟩,⟨⟨Z455,Z4110,Z455,Z455⟩,Z1434,Z2325,Z3458⟩,⟨(R Z617 u108 108),(R u114 Z1758 114),(R Z2487 u108 108),Z3689⟩,⟨Z969,(R u37 Z1909 37),(R u63 Z2824 63),Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3911,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1023,(R u37 Z1971 37),Z2887⟩,⟨⟨Z180,Z4025,Z180,Z180⟩,Z1218,(R (R Z2138 u44 44) u58 58),(R u63 (R (R Z3237 u31 31) u59 59) 63)⟩,⟨⟨Z488,Z4136,Z488,Z488⟩,(R u32 Z1511 32),Z2358,Z3545⟩,⟨(R u79 Z759 79),Z1809,Z2636,Z3758⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3933,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u85 Z1066 85),Z2016,(R u57 Z2928 57)⟩,⟨⟨(R u79 Z334 79),Z4046,(R u79 Z334 79),(R u79 Z334 79)⟩,(R u121 Z1280 121),Z2183,Z3328⟩,⟨⟨(R u27 Z528 27),Z4163,(R u27 Z528 27),(R u27 Z528 27)⟩,(R (R u32 (R (R (R Z1629 u16 16) u28 28) u31 31) 32) u64 64),(R u63 Z2394 63),Z3602⟩,⟨(R u85 (R u65 Z862 65) 85),(R Z1839 u44 44),(R u37 (R u21 Z2720 21) 37),Z3792⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z3954 u78 78),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1108 85),Z2044,(R u63 (R u57 Z3106 57) 63)⟩,⟨⟨Z406,Z4095,Z406,Z406⟩,Z1331,(R u37 Z2284 37),Z3424⟩,⟨(R (R (R Z591 u16 16) u28 28) u44 44),Z1727,(R (R (R Z2460 u16 16) u44 44) u64 64),Z3654⟩,⟨(R u114 Z929 114),(R u101 Z1889 101),Z2795,Z3833⟩⟩,⟨⟨⟨Z156,Z4000,Z156,Z156⟩,(R u85 Z1169 85),Z2061,Z3187⟩,⟨⟨Z465,Z4115,Z465,Z465⟩,(R (R Z1441 u91 91) u96 96),Z2333,Z3496⟩,⟨(R u79 Z656 79),Z1771,(R u114 Z2586 114),Z3710⟩,⟨(R Z988 u91 91),Z1931,Z2842,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3895,(R u1 Z5 1),(R u1 Z5 1)⟩,Z996,(R u101 Z1937 101),Z2859⟩,⟨⟨Z161,Z4010,Z161,Z161⟩,Z1189,(R u57 Z2076 57),Z3204⟩,⟨⟨Z472,(R Z4121 u60 60),Z472,Z472⟩,(R u21 Z1456 21),Z2341,Z3510⟩,⟨Z678,Z1783,(R (R (R u114 Z2593 114) u116 116) u122 122),Z3718⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z3918 u78 78),(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z1038 u116 116),(R u101 Z1985 101),(R Z2906 u116 116)⟩,⟨⟨Z185,(R Z4031 u60 60),Z185,Z185⟩,(R Z1229 u96 96),(R (R Z2143 u44 44) u58 58),(R (R Z3312 u96 96) u127 127)⟩,⟨⟨Z501,Z4149,Z501,Z501⟩,(R u32 Z1516 32),Z2372,Z3569⟩,⟨(R u79 Z775 79),Z1817,(R (R Z2645 u116 116) u123 123),Z3763⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3938,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1077 21),Z2023,(R u121 Z2942 121)⟩,⟨⟨(R Z349 u69 69),Z4081,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1305,(R (R Z2195 u44 44) u59 59),Z3337⟩,⟨(R u79 Z543 79),(R u37 (R u1 Z1666 1) 37),Z2413,Z3617⟩,⟨Z894,(R Z1844 u44 44),Z2753,Z3820⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z3959 u78 78),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1133 21),Z2049,(R u121 Z3137 121)⟩,⟨⟨(R u65 Z437 65),Z4100,(R u65 Z437 65),(R u65 Z437 65)⟩,(R Z1340 u122 122),(R u101 Z2310 101),Z3436⟩,⟨Z603,Z1751,Z2475,Z3663⟩,⟨(R u27 Z944 27),(R u101 Z1895 101),Z2806,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3901,(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z1011 u28 28),(R u101 Z1941 101),Z2869⟩,⟨⟨Z173,Z4014,Z173,Z173⟩,(R u32 Z1199 32),(R u121 Z2100 121),(R Z3209 u122 122)⟩,⟨⟨Z476,Z4127,Z476,Z476⟩,(R u85 Z1490 85),Z2345,Z3517⟩,⟨Z691,Z1796,Z2610,Z3724⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3923,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 Z1044 21),(R u101 Z1995 101),(R Z2910 u116 116)⟩,⟨⟨Z191,Z4038,Z191,Z191⟩,(R u57 (R u27 Z1239 27) 57),(R (R Z2164 u108 108) u122 122),Z3319⟩,⟨⟨(R Z511 u78 78),Z4154,(R Z511 u78 78),(R Z511 u78 78)⟩,Z1533,(R Z2381 u78 78),Z3575⟩,⟨(R u79 Z812 79),Z1822,Z2657,Z3773⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z3944 u78 78),(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1085 21),Z2028,(R (R (R (R Z3099 u108 108) u116 116) u122 122) u123 123)⟩,⟨⟨(R Z379 u16 16),Z4085,(R Z379 u16 16),(R Z379 u16 16)⟩,(R Z1313 u58 58),(R (R Z2217 u108 108) u123 123),Z3395⟩,⟨(R u79 Z556 79),(R u101 (R u65 Z1692 65) 101),(R u79 Z2426 79),Z3632⟩,⟨Z920,(R (R Z1865 u108 108) u116 116),(R Z2776 u50 50),Z3826⟩⟩,⟨⟨⟨Z147,Z3984,Z147,Z147⟩,(R Z1154 u31 31),Z2053,Z3158⟩,⟨⟨(R u65 Z447 65),Z4107,(R u65 Z447 65),(R u65 Z447 65)⟩,(R (R (R u27 Z1365 27) u28 28) u59 59),(R u101 Z2317 101),Z3445⟩,⟨(R Z614 u108 108),(R u114 Z1755 114),(R Z2484 u108 108),Z3670⟩,⟨(R u27 Z956 27),(R u37 Z1906 37),(R u63 Z2814 63),Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3907,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1017,(R u37 Z1961 37),(R Z2881 u64 64)⟩,⟨⟨Z177,Z4022,Z177,Z177⟩,Z1205,Z2112,(R (R u63 (R (R Z3233 u31 31) u59 59) 63) u64 64)⟩,⟨⟨Z480,Z4131,Z480,Z480⟩,(R u32 Z1503 32),Z2349,Z3524⟩,⟨(R u79 Z751 79),Z1800,(R Z2618 u59 59),Z3752⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3929,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1062 85),(R u101 Z2000 101),(R u57 Z2925 57)⟩,⟨⟨(R (R Z298 u69 69) u78 78),Z4043,(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,(R u57 (R u27 Z1251 27) 57),(R (R Z2169 u108 108) u122 122),Z3323⟩,⟨⟨(R u27 Z520 27),Z4158,(R u27 Z520 27),(R u27 Z520 27)⟩,(R (R (R Z1601 u91 91) u96 96) u127 127),Z2387,Z3589⟩,⟨(R u21 (R u1 Z842 1) 21),Z1830,(R u37 (R u21 Z2710 21) 37),Z3787⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z3950 u78 78),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1105 85),Z2034,(R (R (R Z3103 u108 108) u116 116) u123 123)⟩,⟨⟨Z402,Z4091,Z402,Z402⟩,Z1319,(R Z2222 u123 123),Z3417⟩,⟨(R (R (R Z588 u16 16) u28 28) u44 44),Z1712,(R (R Z2456 u44 44) u64 64),Z3651⟩,⟨(R u114 Z924 114),(R (R Z1869 u108 108) u116 116),(R u114 Z2792 114),Z3830⟩⟩,⟨⟨⟨Z152,Z3994,Z152,Z152⟩,(R u85 Z1166 85),Z2057,(R Z3183 u58 58)⟩,⟨⟨Z459,(R Z4111 u60 60),Z459,Z459⟩,Z1435,Z2329,Z3488⟩,⟨Z618,Z1760,Z2488,Z3690⟩,⟨Z972,(R u37 Z1910 37),Z2829,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3913,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1027,(R u37 Z1972 37),Z2893⟩,⟨⟨Z181,Z4027,Z181,Z181⟩,Z1220,(R Z2139 u44 44),Z3301⟩,⟨⟨Z489,Z4137,Z489,Z489⟩,(R u32 Z1512 32),Z2361,Z3563⟩,⟨(R u79 Z771 79),Z1810,Z2639,Z3759⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3934,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1068 85),Z2017,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨(R u79 Z335 79),(R Z4047 u60 60),(R u79 Z335 79),(R u79 Z335 79)⟩,(R Z1282 u91 91),Z2188,Z3331⟩,⟨⟨(R u27 Z532 27),(R Z4165 u60 60),(R u27 Z532 27),(R u27 Z532 27)⟩,(R (R u32 (R (R Z1630 u16 16) u31 31) 32) u64 64),(R u63 Z2399 63),Z3613⟩,⟨(R u85 (R u65 Z868 65) 85),(R Z1840 u44 44),(R u101 (R u85 Z2736 85) 101),Z3794⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z3955 u78 78),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1109 85),Z2045,(R u57 Z3111 57)⟩,⟨⟨(R u1 Z408 1),Z4096,(R u1 Z408 1),(R u1 Z408 1)⟩,(R Z1336 u122 122),(R u37 Z2287 37),Z3427⟩,⟨Z594,(R Z1735 u50 50),(R (R (R Z2461 u16 16) u44 44) u64 64),Z3656⟩,⟨Z930,(R u101 Z1890 101),(R u114 Z2796 114),Z3835⟩⟩,⟨⟨⟨Z157,Z4004,Z157,Z157⟩,(R u85 Z1170 85),Z2064,Z3194⟩,⟨⟨Z466,Z4117,Z466,Z466⟩,(R (R Z1442 u91 91) u96 96),Z2335,Z3500⟩,⟨(R u79 Z657 79),Z1773,(R (R (R u114 Z2588 114) u116 116) u122 122),Z3712⟩,⟨Z989,(R u101 Z1932 101),Z2851,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z3896 u78 78),(R u1 Z9 1),(R u1 Z9 1)⟩,Z1001,(R u101 Z1938 101),Z2862⟩,⟨⟨Z162,(R Z4011 u60 60),Z162,Z162⟩,(R u32 Z1191 32),(R u57 Z2080 57),(R Z3205 u122 122)⟩,⟨⟨Z473,Z4122,Z473,Z473⟩,(R Z1470 u31 31),Z2342,Z3512⟩,⟨Z688,Z1785,Z2594,Z3719⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3920,(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z1039 u116 116),(R u101 Z1986 101),(R Z2907 u116 116)⟩,⟨⟨Z186,Z4032,Z186,Z186⟩,(R Z1230 u96 96),Z2148,(R (R Z3314 u96 96) u127 127)⟩,⟨⟨Z505,Z4150,Z505,Z505⟩,Z1517,(R Z2377 u78 78),Z3570⟩,⟨(R u79 Z776 79),Z1818,(R Z2646 u123 123),Z3764⟩⟩,⟨⟨⟨Z87,(R Z3941 u78 78),Z87,Z87⟩,(R u21 Z1078 21),Z2025,(R u121 Z2943 121)⟩,⟨⟨Z353,Z4082,Z353,Z353⟩,(R (R Z1310 u28 28) u58 58),(R Z2196 u59 59),Z3339⟩,⟨(R u79 Z545 79),(R u37 (R u1 Z1672 1) 37),(R u79 Z2415 79),Z3618⟩,⟨Z897,Z1845,Z2767,Z3823⟩⟩,⟨⟨⟨Z139,Z3981,Z139,Z139⟩,(R u21 Z1141 21),Z2050,(R u121 Z3138 121)⟩,⟨⟨(R u65 Z440 65),Z4103,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u27 Z1355 27),(R u101 Z2311 101),Z3437⟩,⟨Z605,(R u114 Z1752 114),Z2477,Z3665⟩,⟨(R u27 Z945 27),(R u101 Z1898 101),(R u63 Z2811 63),Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3904,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z1013 u28 28),Z1958,Z2871⟩,⟨⟨Z174,Z4017,Z174,Z174⟩,(R u32 Z1200 32),(R u121 Z2102 121),(R Z3210 u122 122)⟩,⟨⟨Z477,Z4128,Z477,Z477⟩,(R u85 Z1493 85),Z2346,Z3519⟩,⟨(R Z693 u16 16),Z1797,Z2613,Z3739⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3926,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1996 101),(R Z2911 u116 116)⟩,⟨⟨Z247,Z4039,Z247,Z247⟩,(R u57 Z1242 57),(R (R Z2166 u108 108) u122 122),Z3320⟩,⟨⟨Z512,Z4155,Z512,Z512⟩,Z1544,Z2382,Z3577⟩,⟨Z821,Z1824,Z2666,Z3774⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z3947 u78 78),(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1086 21),Z2029,(R (R (R Z3100 u116 116) u122 122) u123 123)⟩,⟨⟨Z399,Z4086,Z399,Z399⟩,(R (R Z1314 u28 28) u58 58),(R (R Z2219 u108 108) u123 123),Z3399⟩,⟨(R Z562 u91 91),(R u101 (R u65 Z1698 65) 101),(R Z2429 u127 127),Z3637⟩,⟨Z921,(R Z1866 u108 108),(R Z2778 u50 50),Z3827⟩⟩,⟨⟨⟨Z149,Z3989,Z149,Z149⟩,(R u85 Z1156 85),Z2054,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R u65 Z449 65),Z4108,(R u65 Z449 65),(R u65 Z449 65)⟩,(R (R (R (R u27 Z1366 27) u28 28) u31 31) u59 59),(R u101 Z2320 101),Z3452⟩,⟨(R Z615 u108 108),Z1756,Z2485,Z3672⟩,⟨Z959,(R u37 Z1907 37),(R u63 Z2815 63),Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3908,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1018,(R u37 Z1969 37),(R Z2884 u64 64)⟩,⟨⟨Z178,Z4023,Z178,Z178⟩,Z1214,Z2117,(R (R u63 (R (R Z3234 u31 31) u59 59) 63) u64 64)⟩,⟨⟨Z481,Z4134,Z481,Z481⟩,(R u32 Z1504 32),Z2353,Z3525⟩,⟨(R u79 Z754 79),Z1801,(R Z2619 u59 59),Z3754⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3930,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1064 85),Z2009,(R u57 Z2926 57)⟩,⟨⟨(R u79 Z331 79),Z4044,(R u79 Z331 79),(R u79 Z331 79)⟩,(R u121 Z1268 121),Z2170,Z3325⟩,⟨⟨Z521,Z4159,Z521,Z521⟩,(R u32 (R (R (R Z1627 u16 16) u28 28) u31 31) 32),(R u63 Z2388 63),Z3593⟩,⟨(R u21 (R u1 Z847 1) 21),Z1831,(R u37 (R u21 Z2716 21) 37),Z3789⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z3951 u78 78),(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1106 85),Z2042,(R (R (R Z3104 u108 108) u116 116) u122 122)⟩,⟨⟨Z404,Z4092,Z404,Z404⟩,Z1325,Z2276,Z3418⟩,⟨(R (R Z589 u28 28) u44 44),Z1723,(R (R Z2457 u16 16) u44 44),Z3652⟩,⟨(R u114 Z925 114),(R (R Z1870 u108 108) u116 116),Z2793,Z3831⟩⟩,⟨⟨⟨Z153,Z3996,Z153,Z153⟩,(R u85 Z1167 85),Z2058,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z460,Z4112,Z460,Z460⟩,Z1436,Z2330,Z3491⟩,⟨(R (R Z642 u5 5) u15 15),Z1765,(R Z2511 u50 50),Z3707⟩,⟨Z981,(R u37 Z1911 37),Z2838,Z3880⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3914,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1029,(R u37 Z1973 37),Z2894⟩,⟨⟨Z182,Z4028,Z182,Z182⟩,Z1221,(R (R Z2140 u44 44) u58 58),Z3302⟩,⟨⟨Z495,(R Z4138 u60 60),Z495,Z495⟩,(R u32 Z1513 32),Z2366,Z3564⟩,⟨(R u79 Z772 79),Z1811,(R (R Z2641 u116 116) u123 123),Z3760⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3935,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1069 85),Z2019,(R u121 Z2939 121)⟩,⟨⟨(R u79 Z343 79),Z4048,(R u79 Z343 79),(R u79 Z343 79)⟩,Z1288,(R (R Z2191 u44 44) u59 59),Z3333⟩,⟨(R Z534 u15 15),(R (R u32 (R (R (R Z1631 u16 16) u28 28) u31 31) 32) u64 64),(R Z2404 u15 15),Z3614⟩,⟨(R u85 (R u65 Z873 65) 85),Z1841,(R u101 (R u85 Z2742 85) 101),Z3800⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z3956 u78 78),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1111 85),Z2046,(R u57 Z3112 57)⟩,⟨⟨(R u1 Z417 1),(R Z4097 u60 60),(R u1 Z417 1),(R u1 Z417 1)⟩,(R Z1337 u122 122),Z2299,Z3432⟩,⟨Z596,(R Z1737 u50 50),Z2464,Z3658⟩,⟨Z936,(R u101 Z1891 101),(R u114 Z2797 114),Z3840⟩⟩,⟨⟨⟨Z158,Z4007,Z158,Z158⟩,(R u85 Z1171 85),(R u57 Z2067 57),Z3198⟩,⟨⟨Z469,Z4118,Z469,Z469⟩,(R (R Z1445 u91 91) u96 96),Z2336,Z3501⟩,⟨(R u79 Z660 79),Z1774,(R (R (R u114 Z2589 114) u116 116) u122 122),Z3713⟩,⟨Z990,(R u101 Z1933 101),(R Z2853 u127 127),Z3884⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3899,(R u1 Z11 1),(R u1 Z11 1)⟩,Z1002,(R u101 Z1939 101),Z2863⟩,⟨⟨Z164,(R Z4012 u60 60),Z164,Z164⟩,(R u32 Z1193 32),(R u121 Z2093 121),(R Z3206 u122 122)⟩,⟨⟨Z474,Z4124,Z474,Z474⟩,(R u85 Z1481 85),Z2343,Z3514⟩,⟨Z689,Z1787,Z2600,Z3721⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3921,(R u1 Z42 1),(R u1 Z42 1)⟩,(R Z1040 u116 116),(R u101 Z1987 101),(R Z2908 u116 116)⟩,⟨⟨Z187,Z4036,Z187,Z187⟩,(R Z1232 u96 96),Z2152,Z3317⟩,⟨⟨(R Z506 u78 78),(R Z4151 u60 60),(R Z506 u78 78),(R Z506 u78 78)⟩,Z1519,(R Z2378 u78 78),Z3572⟩,⟨(R u79 Z808 79),Z1819,Z2653,Z3767⟩⟩,⟨⟨⟨Z88,(R Z3942 u78 78),Z88,Z88⟩,(R u21 Z1080 21),Z2026,(R u121 Z2944 121)⟩,⟨⟨(R Z377 u16 16),Z4083,(R Z377 u16 16),(R Z377 u16 16)⟩,(R (R Z1311 u28 28) u58 58),Z2211,Z3341⟩,⟨Z547,(R u37 (R u1 Z1677 1) 37),(R u79 Z2417 79),Z3619⟩,⟨(R Z906 u50 50),Z1848,Z2768,Z3824⟩⟩,⟨⟨⟨Z141,Z3982,Z141,Z141⟩,(R u21 Z1142 21),Z2051,(R u121 Z3150 121)⟩,⟨⟨(R u65 Z443 65),Z4104,(R u65 Z443 65),(R u65 Z443 65)⟩,(R (R (R (R u27 Z1363 27) u28 28) u31 31) u59 59),(R u101 Z2313 101),Z3439⟩,⟨Z612,Z1753,(R Z2482 u108 108),Z3666⟩,⟨Z946,(R u101 (R Z1904 u69 69) 101),Z2812,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3905,(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z1014 u28 28),(R u37 Z1959 37),Z2878⟩,⟨⟨Z175,Z4020,Z175,Z175⟩,Z1201,(R u121 Z2106 121),(R u63 Z3225 63)⟩,⟨⟨Z478,Z4129,Z478,Z478⟩,Z1500,Z2347,Z3521⟩,⟨(R Z694 u16 16),Z1798,(R Z2615 u59 59),Z3742⟩⟩,⟨⟨⟨Z61,Z3927,Z61,Z61⟩,(R u85 Z1060 85),(R u101 Z1997 101),(R u57 Z2923 57)⟩,⟨⟨Z262,Z4040,Z262,Z262⟩,(R u57 Z1245 57),(R (R Z2167 u108 108) u122 122),Z3321⟩,⟨⟨(R u27 Z515 27),(R Z4156 u60 60),(R u27 Z515 27),(R u27 Z515 27)⟩,(R (R Z1547 u78 78) u96 96),Z2383,Z3578⟩,⟨(R (R Z829 u78 78) u96 96),Z1825,(R (R Z2668 u50 50) u60 60),Z3784⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z3948 u78 78),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1103 85),Z2030,(R (R (R Z3101 u108 108) u122 122) u123 123)⟩,⟨⟨Z400,Z4089,Z400,Z400⟩,Z1316,(R (R Z2220 u108 108) u123 123),Z3403⟩,⟨Z565,(R u101 (R u65 Z1703 65) 101),Z2435,Z3641⟩,⟨(R u114 Z922 114),(R Z1867 u116 116),(R u114 Z2790 114),Z3828⟩⟩,⟨⟨⟨Z150,Z3991,Z150,Z150⟩,(R u85 Z1157 85),Z2055,(R (R Z3180 u58 58) u64 64)⟩,⟨⟨(R u65 Z450 65),Z4109,(R u65 Z450 65),(R u65 Z450 65)⟩,(R (R (R u27 Z1367 27) u31 31) u59 59),(R u101 Z2322 101),Z3454⟩,⟨(R Z616 u108 108),(R u114 Z1757 114),(R Z2486 u108 108),Z3680⟩,⟨Z968,(R u37 Z1908 37),(R u63 Z2823 63),Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3909,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1020,(R u37 Z1970 37),(R Z2885 u64 64)⟩,⟨⟨Z179,Z4024,Z179,Z179⟩,Z1215,Z2135,(R (R u63 (R (R Z3236 u31 31) u59 59) 63) u64 64)⟩,⟨⟨Z484,Z4135,Z484,Z484⟩,Z1510,Z2356,Z3540⟩,⟨(R u79 Z755 79),Z1808,(R Z2620 u59 59),Z3756⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3931,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1065 85),Z2011,(R u57 Z2927 57)⟩,⟨⟨Z333,Z4045,Z333,Z333⟩,(R u121 Z1271 121),Z2181,Z3327⟩,⟨⟨(R u27 Z522 27),(R Z4162 u60 60),(R u27 Z522 27),(R u27 Z522 27)⟩,(R (R u32 (R (R Z1628 u28 28) u31 31) 32) u64 64),(R u63 Z2390 63),Z3598⟩,⟨(R u21 (R u1 Z849 1) 21),Z1834,(R u37 (R u21 Z2719 21) 37),Z3791⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z3952 u78 78),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1107 85),Z2043,Z3105⟩,⟨⟨Z405,Z4093,Z405,Z405⟩,Z1328,(R u37 Z2278 37),Z3420⟩,⟨(R (R (R Z590 u16 16) u28 28) u44 44),Z1725,(R (R (R Z2458 u16 16) u44 44) u64 64),Z3653⟩,⟨(R u114 Z927 114),(R u37 (R Z1888 u5 5) 37),Z2794,Z3832⟩⟩,⟨⟨⟨Z155,Z3998,Z155,Z155⟩,(R u85 Z1168 85),Z2060,Z3186⟩,⟨⟨Z463,Z4114,Z463,Z463⟩,Z1440,Z2332,Z3495⟩,⟨(R (R Z644 u5 5) u15 15),Z1770,(R u121 (R u114 Z2516 114) 121),Z3708⟩,⟨(R Z983 u91 91),(R u37 Z1913 37),Z2839,Z3881⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z3915 u60 60),Z35,Z35⟩,Z1036,(R u37 Z1974 37),Z2899⟩,⟨⟨Z183,Z4029,Z183,Z183⟩,Z1224,(R (R Z2141 u44 44) u58 58),Z3304⟩,⟨⟨Z499,Z4139,Z499,Z499⟩,(R u32 Z1514 32),Z2367,Z3566⟩,⟨(R u79 Z773 79),Z1813,(R (R Z2642 u116 116) u123 123),Z3761⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3936,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1073 85),Z2021,(R u121 Z2940 121)⟩,⟨⟨(R u79 Z344 79),Z4079,(R u79 Z344 79),(R u79 Z344 79)⟩,Z1294,(R (R Z2193 u44 44) u59 59),Z3334⟩,⟨(R u79 Z539 79),(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64),Z2409,Z3615⟩,⟨(R u85 (R u65 Z875 65) 85),(R Z1842 u44 44),(R u101 (R u85 Z2745 85) 101),Z3810⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z3957 u78 78),(R u65 Z128 65),(R u65 Z128 65)⟩,Z1129,Z2047,(R u63 (R u57 Z3117 57) 63)⟩,⟨⟨Z429,(R Z4098 u60 60),Z429,Z429⟩,(R Z1338 u122 122),(R u101 Z2304 101),Z3433⟩,⟨Z597,Z1749,Z2469,Z3660⟩,⟨(R u27 Z941 27),(R u101 Z1892 101),(R u114 Z2798 114),Z3841⟩⟩,⟨⟨⟨Z159,Z4008,Z159,Z159⟩,Z1182,(R u57 Z2070 57),Z3199⟩,⟨⟨Z470,Z4119,Z470,Z470⟩,(R u21 Z1452 21),Z2339,Z3505⟩,⟨(R (R Z669 u69 69) u78 78),Z1775,(R (R (R u114 Z2591 114) u116 116) u122 122),Z3715⟩,⟨Z992,(R u101 Z1934 101),(R Z2856 u127 127),Z3885⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
