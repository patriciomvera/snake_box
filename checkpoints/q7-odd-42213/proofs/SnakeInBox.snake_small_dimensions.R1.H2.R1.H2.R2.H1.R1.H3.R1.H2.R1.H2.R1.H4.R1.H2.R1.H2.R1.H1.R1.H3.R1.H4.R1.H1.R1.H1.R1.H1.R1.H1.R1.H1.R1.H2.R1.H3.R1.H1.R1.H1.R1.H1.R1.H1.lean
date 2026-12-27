import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s2754684 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 116561118134336) (lf 57349) (lf 57349)) (lf 15906250925) (lf 745549) (lf 1639370194458083372)) (node (lf 9731956871) (lf 12685090965) (lf 15101206673) (lf 13946306041455445753914)) (node (lf 33537319477269) (lf 16980091067) (lf 6376087579) (lf 3244315)) (node (lf 30239321546759) (lf 55531042086981) (lf 6510215200) (lf 3342687))) (node (node (node (lf 11074084997) (lf 126458065109076) (lf 11074084997) (lf 11074084997)) (lf 11879702695) (lf 15906480325) (lf 1648386740299874350)) (node (lf 7674638256168252833928) (lf 105015777091751) (lf 5704925252) (lf 139105067049149)) (node (lf 10403111055) (lf 35738356211759) (lf 139103053766813) (lf 3195179)) (node (lf 127005875298439) (lf 1026937276964839556) (lf 1876069) (lf 3195259))) (node (node (node (lf 11208302727) (lf 138553901154406) (lf 11208302727) (lf 11208302727)) (lf 11215841098488869093392) (lf 4058707078566841466894) (lf 15973843120)) (node (lf 117108525670547) (lf 16711622825) (lf 52232641470487) (lf 572024230268092478)) (node (lf 53330676293649) (lf 12819325111) (lf 1826911) (lf 3326269)) (node (lf 468400752277356552) (lf 118210990497927) (lf 1892455) (lf 1736788))) (node (node (lf 110510650499207) (lf 11879653521) (lf 12396576851988690042896) (lf 1859763)) (node (lf 14429642887) (lf 16845856923) (lf 136903762043093) (lf 3350935)) (node (lf 10773348923201055662084) (lf 35738154827808) (lf 15101321431) (lf 3260743)) (node (lf 1532077) (lf 468414498119122952) (lf 130857387475110) (lf 117659019165736)))) (node (node (node (node (lf 1204357) (lf 126456722931776) (lf 1204357) (lf 1204357)) (lf 12684992653) (lf 1794253) (lf 15906676909)) (node (lf 13892706439) (lf 103366442500244) (lf 6107603027) (lf 17114816731)) (node (lf 121506572230797) (lf 16980123837) (lf 14832853203) (lf 3293473)) (node (lf 56628540137479) (lf 117111747322053) (lf 123709890961569) (lf 3309923))) (node (node (node (lf 11074183301) (lf 123159664394326) (lf 11074183301) (lf 11074183301)) (lf 11745419407) (lf 15906480269) (lf 17114718415)) (node (lf 5570207763) (lf 855785096552530070) (lf 121510599237843) (lf 139104999932092)) (node (lf 12819030159) (lf 69823216672815) (lf 139103322218701) (lf 3326251)) (node (lf 1035927981531652230) (lf 56630687899719) (lf 59930162274341) (lf 1179664))) (node (node (lf 11208417415) (lf 11879702697) (lf 14027448463) (lf 15839396016)) (node (lf 14295474325) (lf 4228358203) (lf 47834259308566) (lf 140204511576254)) (node (lf 12953329821) (lf 140200551833775) (lf 69825498701911) (lf 3277119)) (node (lf 101716705222821) (lf 127008023044231) (lf 61029808365607) (lf 1884262))) (node (node (lf 110512261111941) (lf 3691405331) (lf 15101206735) (lf 2040024)) (node (lf 10537361555) (lf 68723839311931) (lf 123709622493385) (lf 3293449)) (node (lf 125905692598437) (lf 869299194305118384) (lf 140202699612375) (lf 3195211)) (node (lf 3288703013) (lf 119310502125765) (lf 57731273498665) (lf 138549740404776)))) (node (node (node (node (lf 1409359877) (lf 117661166649416) (lf 1409359877) (lf 1409359877)) (lf 1433647) (lf 5436448837) (lf 139104127590605)) (node (lf 2951695233922430500872) (lf 1499191) (lf 14430150867) (lf 68727732019261)) (node (lf 8117414157133615939724) (lf 12684992669) (lf 14967070875) (lf 3260709)) (node (lf 100617059377319) (lf 125907571875973) (lf 1013431976714698912) (lf 3309933))) (node (node (node (lf 1105927) (lf 138552827412566) (lf 1105927) (lf 1105927)) (lf 1450033) (lf 6376005711) (lf 140203773452463)) (node (lf 14161207443) (lf 12953526455) (lf 119311307415701) (lf 69827243663455)) (node (lf 999903581619568790) (lf 12953575611) (lf 121510330736797) (lf 3277107)) (node (lf 26940786663433) (lf 56630687883271) (lf 486445941139210276) (lf 117657408552976))) (node (node (lf 1122313) (lf 106114751766697) (lf 16040845519) (lf 811091)) (node (lf 47832446984211) (lf 8254906427) (lf 119311441649815) (lf 3187075)) (node (lf 15101075617) (lf 1581121) (lf 12913153249393756520526) (lf 3178821)) (node (lf 828755251310133384) (lf 1646665) (lf 495453140528414758) (lf 92369446043676))) (node (node (lf 86321394720901) (lf 1466515) (lf 14027432137) (lf 16711876792)) (node (lf 12550627475) (lf 68723839311901) (lf 1008925627905638600) (lf 3227925)) (node (lf 11611185285) (lf 869298094524989600) (lf 14967038159) (lf 3178833)) (node (lf 4094009381) (lf 119311039013001) (lf 66527500738633) (lf 116560447045686)))) (node (node (node (node (lf 4630683653) (lf 136352864600136) (lf 4630683653) (lf 4630683653)) (lf 4228243495) (lf 14027432133) (lf 1957999)) (node (lf 7674566190327676371080) (lf 34088551858214) (lf 14430134419) (lf 68727664902204)) (node (lf 12819112091) (lf 9298023808194401632412) (lf 139103322218715) (lf 3227943)) (node (lf 127005875314855) (lf 125908377182341) (lf 6913040483) (lf 3285391))) (node (node (node (lf 2617434119) (lf 126459138850916) (lf 2617434119) (lf 2617434119)) (lf 35737416605737) (lf 5302181903) (lf 16040960209)) (node (lf 46731190509587) (lf 136902151184567) (lf 972894631594852500) (lf 69827176546398)) (node (lf 1318945) (lf 140200686117047) (lf 8265136760400524181660) (lf 3195197)) (node (lf 216195324652584968) (lf 118211393167559) (lf 129757741858980) (lf 1376296))) (node (node (lf 40134926016521) (lf 12953460909) (lf 53331750412305) (lf 2056419)) (node (lf 12282159251) (lf 16845873339) (lf 999917878962077846) (lf 3252619)) (node (lf 1351717) (lf 35738221944865) (lf 140202833862875) (lf 3342661)) (node (lf 483373) (lf 44535120453641) (lf 131407143297191) (lf 126454307012636))) (node (node (lf 95118293049477) (lf 12685090995) (lf 14027432081) (lf 8389615675)) (node (lf 1286173) (lf 12953559227) (lf 1117015867454554312) (lf 3162391)) (node (lf 1368103) (lf 42336097181701) (lf 6510329936) (lf 3244383)) (node (lf 3984766962290204639244) (lf 972888033719779464) (lf 1941613) (lf 126456051843126))))) (node (node (node (node (node (lf 155655) (lf 117660629778496) (lf 155655) (lf 155655)) (lf 12684992677) (lf 745551) (lf 1639378441399271468)) (node (lf 11745239183) (lf 12416491669) (lf 8265082710607389065360) (lf 17114833147)) (node (lf 33537050976269) (lf 139100906021021) (lf 8255135771) (lf 3277083)) (node (lf 56628540153895) (lf 55531042021381) (lf 123710025212121) (lf 3162467))) (node (node (node (lf 13221568645) (lf 136353669906516) (lf 13221568645) (lf 13221568645)) (lf 12819243183) (lf 13758931085) (lf 17114718439)) (node (lf 1204243) (lf 105015777091735) (lf 5704925204) (lf 139104127525053)) (node (lf 12819062935) (lf 69823350956087) (lf 123709890928845) (lf 3244331)) (node (lf 819750800968704134) (lf 1630279) (lf 59930162520133) (lf 3219847))) (node (node (node (lf 13355786375) (lf 139653412798566) (lf 13355786375) (lf 13355786375)) (lf 11215908654132681342992) (lf 14027448519) (lf 130857723101360)) (node (lf 14295408787) (lf 136902151184553) (lf 52232641372183) (lf 140203773386943)) (node (lf 1297071879269613584) (lf 140200551866551) (lf 53332690034775) (lf 3162431)) (node (lf 101716168335525) (lf 127007083520135) (lf 61029942616135) (lf 1753174))) (node (node (lf 110512261111943) (lf 12953460881) (lf 123709085573321) (lf 1728691)) (node (lf 14429905047) (lf 9224227824150620029082) (lf 123709622509769) (lf 3178761)) (node (lf 1315106069726666756) (lf 106115691389105) (lf 140202833862863) (lf 3293511)) (node (lf 1532079) (lf 468418346611163144) (lf 1071983720075411622) (lf 123156577386536)))) (node (node (node (node (lf 1204359) (lf 136352327729216) (lf 1204359) (lf 1204359)) (lf 15906349229) (lf 1794255) (lf 16980484301)) (node (lf 13892968591) (lf 101167016476820) (lf 5704933395) (lf 17114816699)) (node (lf 6936696433977169445004) (lf 106115557073053) (lf 16846135515) (lf 3178789)) (node (lf 10846928735012546469894) (lf 125907840344261) (lf 1013431976714764496) (lf 3342691))) (node (node (node (lf 13221666949) (lf 125358687682646) (lf 13221666949) (lf 13221666949)) (lf 16040452263) (lf 8707854109071898083468) (lf 17114718383)) (node (lf 3422740499) (lf 828762948696850582) (lf 117112149942421) (lf 1139548160517701820)) (node (lf 14966841495) (lf 11732696719620923932718) (lf 123709890863261) (lf 3178801)) (node (lf 1384489) (lf 47833655336967) (lf 486445941139456068) (lf 85771570872336))) (node (node (lf 13355901063) (lf 106114751783057) (lf 14966972615) (lf 1007715)) (node (lf 14295408773) (lf 4094124083) (lf 51682885550102) (lf 140203706269886)) (node (lf 15100813469) (lf 17114325175) (lf 69825498701903) (lf 3309887)) (node (lf 6789194545579406164104) (lf 963883583378350214) (lf 56631493189671) (lf 2031736))) (node (node (lf 110512261177481) (lf 1378133375436873746) (lf 123709085573265) (lf 2039992)) (node (lf 12550643867) (lf 68723570860061) (lf 136904298930389) (lf 3211535)) (node (lf 11342749829) (lf 869299194305118368) (lf 14967070935) (lf 3244363)) (node (lf 4094042157) (lf 119311039013063) (lf 66527500755017) (lf 139649252048936)))) (node (node (node (node (lf 2483101701) (lf 123158724870216) (lf 2483101701) (lf 2483101701)) (lf 3288719399) (lf 7315529805) (lf 139104127590573)) (node (lf 2951695242168969052172) (lf 34638307680279) (lf 14698586323) (lf 8389607532)) (node (lf 8117414155484147122316) (lf 16980091053) (lf 14698569883) (lf 3309861)) (node (lf 96218610196615) (lf 125908377247941) (lf 1013431976446263456) (lf 3342701))) (node (node (node (lf 1543577607) (lf 139652339056726) (lf 1543577607) (lf 1543577607)) (lf 35737416622121) (lf 7449747535) (lf 131407143362735)) (node (lf 14161240211) (lf 12416639145) (lf 121510330671253) (lf 69827243663423)) (node (lf 999903581619568782) (lf 140200686117051) (lf 139103053717661) (lf 3309875)) (node (lf 57727649128487) (lf 12027664488512367419398) (lf 130307497681061) (lf 138548129792016))) (node (node (lf 22541129293831) (lf 97318390276241) (lf 8781650092566125265038) (lf 811059)) (node (lf 47832446984199) (lf 8254873627) (lf 999917878962176198) (lf 3195139)) (node (lf 123705863938193) (lf 35738356260913) (lf 12913288357932669026382) (lf 3195205)) (node (lf 828759099802173576) (lf 44535120453701) (lf 468430992672604198) (lf 100066027552796))) (node (node (lf 95117487743109) (lf 12550856883) (lf 114912724066449) (lf 2056315)) (node (lf 14698111123) (lf 68723570745373) (lf 1117015867454570708) (lf 3277077)) (node (lf 15369347237) (lf 1613893) (lf 17114587351) (lf 3293521)) (node (lf 3020201997) (lf 972891882211819716) (lf 66527500738601) (lf 117659958689846)))) (node (node (node (node (lf 4630814725) (lf 139651399532616) (lf 4630814725) (lf 4630814725)) (lf 7449468967) (lf 14832771277) (lf 69826438291535)) (node (lf 7674638247921714299016) (lf 34088551858198) (lf 14698569875) (lf 8389492796)) (node (lf 12819112087) (lf 1564735) (lf 123709890977949) (lf 3309863)) (node (lf 127004935774343) (lf 954875284611965060) (lf 194620404039779) (lf 3342703))) (node (node (node (lf 4764917767) (lf 136354743648356) (lf 4764917767) (lf 4764917767)) (lf 26941055115281) (lf 7449862223) (lf 16040960177)) (node (lf 46731190509573) (lf 136901614297257) (lf 990909030104334484) (lf 69827176546366)) (node (lf 35736342732817) (lf 12953575599) (lf 9298167940976811344028) (lf 3244349)) (node (lf 468400752277372964) (lf 127007486189767) (lf 125909249589412) (lf 1490998))) (node (node (lf 9740061023700435124228) (lf 11879686289) (lf 53331750395977) (lf 2056403)) (node (lf 14429642899) (lf 12819325083) (lf 999917328870719638) (lf 3260675)) (node (lf 55528357437477) (lf 35738289143856) (lf 15101321435) (lf 3162439)) (node (lf 483375) (lf 57729796874309) (lf 130857387704518) (lf 139648446742556))) (node (node (lf 112711552966797) (lf 12685041829) (lf 15101206729) (lf 8523833435)) (node (lf 18143888236565) (lf 106115557187741) (lf 1794139) (lf 3211543)) (node (lf 30239724216359) (lf 55531042054213) (lf 53332622835744) (lf 3277151)) (node (lf 11879686309) (lf 972891882211819656) (lf 68726792429645) (lf 138550679928886))))) (node (node (node (node (node (lf 141838207991812) (lf 123158187999296) (lf 141838207991812) (lf 141838207991812)) (lf 11611185293) (lf 181425459019852) (lf 16980484325)) (node (lf 13892722831) (lf 12684927125) (lf 1728595) (lf 16980599003)) (node (lf 270233571774644236) (lf 12953559213) (lf 549490837693284378) (lf 3211553)) (node (lf 56627600613383) (lf 11953868503918762827780) (lf 123710025179297) (lf 3195235))) (node (node (node (lf 11074117765) (lf 138552693194836) (lf 11074117765) (lf 11074117765)) (lf 16040468655) (lf 15906611405) (lf 16040911055)) (node (lf 1543675923) (lf 101717107859607) (lf 46734747664404) (lf 139105000063196)) (node (lf 14966546583) (lf 69823350956079) (lf 139103322218709) (lf 3260715)) (node (lf 1035923583082487942) (lf 47834058006599) (lf 55531981545509) (lf 3309947))) (node (node (node (lf 11208351879) (lf 139654620758136) (lf 11208351879) (lf 11208351879)) (lf 106114751783081) (lf 14966989007) (lf 130857723101360)) (node (lf 10537312389) (lf 1116998273120780456) (lf 51682885648454) (lf 140204511707358)) (node (lf 1297089473536073744) (lf 17114325179) (lf 69825498701915) (lf 3211583)) (node (lf 92919941079177) (lf 127008023109831) (lf 57731273252903) (lf 1835104))) (node (node (lf 92918464454789) (lf 1466419) (lf 14027448521) (lf 137454121795762)) (node (lf 118209782145159) (lf 1548349) (lf 136904298930391) (lf 3211529)) (node (lf 11611218085) (lf 106115691389089) (lf 15101321423) (lf 3342663)) (node (lf 12483674284) (lf 468418346611146760) (lf 66527500755045) (lf 125355600674856)))) (node (node (node (node (lf 9798992004) (lf 138551351017536) (lf 9798992004) (lf 9798992004)) (lf 15906218125) (lf 14631420108) (lf 16980484269)) (node (lf 26940249612297) (lf 103366039732372) (lf 6107619411) (lf 16846119099)) (node (lf 8117288054694580748428) (lf 139101174472877) (lf 14832853147) (lf 3195173)) (node (lf 10847144907794660253702) (lf 125908377215173) (lf 8302034753247350751392) (lf 3178861))) (node (node (node (lf 13221798021) (lf 126458199326806) (lf 13221798021) (lf 13221798021)) (lf 16040583343) (lf 1695823) (lf 16040714415)) (node (lf 10134659219) (lf 855785096552431766) (lf 121510599237829) (lf 139104060407996)) (node (lf 855771900466610318) (lf 11732696719070832541742) (lf 139103322218653) (lf 3211569)) (node (lf 26940786663461) (lf 56629748359175) (lf 486445941139456036) (lf 100065222246416))) (node (node (lf 13356032135) (lf 12953460911) (lf 16040714439) (lf 1007699)) (node (lf 954848892909928580) (lf 8254890043) (lf 119311441748167) (lf 1148555359906676926)) (node (lf 12953329809) (lf 17114325167) (lf 69825364451415) (lf 3326271)) (node (lf 828759099802173604) (lf 1035941177416278150) (lf 61029808136231) (lf 2064508))) (node (node (lf 900812293645844612) (lf 1499315) (lf 14027448465) (lf 16711876792)) (node (lf 14698127515) (lf 35738221912093) (lf 136903762026697) (lf 3244303)) (node (lf 15369314469) (lf 869299194305052832) (lf 17114587355) (lf 3293515)) (node (lf 3288702989) (lf 119311039013061) (lf 66527500754985) (lf 105565330604086)))) (node (node (node (node (lf 4630585349) (lf 125357748158536) (lf 4630585349) (lf 4630585349)) (lf 4228259887) (lf 7315497029) (lf 139104127393965)) (node (lf 97316511015049) (lf 30239992635415) (lf 14295916691) (lf 68727664902204)) (node (lf 8117414157133615890572) (lf 16980091037) (lf 9224371956933029675162) (lf 3326245)) (node (lf 127005338443943) (lf 117111747289221) (lf 1013430876934635680) (lf 3211631))) (node (node (node (lf 2617319431) (lf 125359358771296) (lf 2617319431) (lf 2617319431)) (lf 26941189333009) (lf 6375989319) (lf 140203773255855)) (node (lf 7748434236364146507923) (lf 16711622839) (lf 990910679573217476) (lf 69827243532351)) (node (lf 999903581619536014) (lf 106115691372719) (lf 139103053652125) (lf 3326259)) (node (lf 26940786647049) (lf 12027736546106405347334) (lf 130307497435301) (lf 139647641436176))) (node (node (lf 40134925950983) (lf 11879686313) (lf 1712209) (lf 679987)) (node (lf 1252030384766599174) (lf 4501284810151336230938) (lf 999917878962176150) (lf 3219847)) (node (lf 123708011454621) (lf 35738356260897) (lf 12913288357382577635406) (lf 3227973)) (node (lf 828759099802157192) (lf 57729259987013) (lf 495453140528185382) (lf 117658213859356))) (node (node (lf 95118293082253) (lf 12282388627) (lf 15101206733) (lf 8523849851)) (node (lf 14698373275) (lf 11658630518499585654812) (lf 1117012018962530504) (lf 3293461)) (node (lf 15369281669) (lf 46734412161093) (lf 17114587343) (lf 3342673)) (node (lf 7315234853) (lf 7969930299079227113608) (lf 57731139051561) (lf 123157516910646)))) (node (node (node (node (lf 9463472261) (lf 123159530176596) (lf 9463472261) (lf 9463472261)) (lf 4228243471) (lf 15906513101) (lf 69826438291503)) (node (lf 7674638256168252850316) (lf 30239925518358) (lf 981902380739747986) (lf 139105067180253)) (node (lf 14966595735) (lf 35738356244535) (lf 139103053766869) (lf 3326247)) (node (lf 100617059360903) (lf 1026932878649892996) (lf 15504023779) (lf 3252619))) (node (node (node (lf 4765048839) (lf 138553766936676) (lf 4765048839) (lf 4765048839)) (lf 35737416605713) (lf 6375989263) (lf 15906513073)) (node (lf 1243008891726479364) (lf 12953526441) (lf 990910679573102740) (lf 69827176415294)) (node (lf 53328528777233) (lf 140200686117039) (lf 9298167940976811278492) (lf 3277117)) (node (lf 468396903785332744) (lf 113812943986823) (lf 1062975421309026468) (lf 1572928))) (node (node (lf 9740205138888510980100) (lf 106114751733905) (lf 53331750395921) (lf 2056371)) (node (lf 118209782145171) (lf 16845889723) (lf 123709622509781) (lf 3293443)) (node (lf 55528088969221) (lf 35738289143840) (lf 123710025162959) (lf 3211591)) (node (lf 163831125229612) (lf 44535120437257) (lf 130857387704486) (lf 100066832859176))) (node (node (lf 918828892453707908) (lf 12685041813) (lf 123709085524113) (lf 8523833403)) (node (lf 33537319477275) (lf 139101174472891) (lf 6376087635) (lf 3227927)) (node (lf 25841275035655) (lf 46734143692805) (lf 6510329888) (lf 3293535)) (node (lf 12685025453) (lf 972891882211803272) (lf 68726792429613) (lf 139650191573046))))) (node (node (node (node (node (lf 1106053) (lf 125357211287616) (lf 1106053) (lf 1106053)) (lf 15906218149) (lf 1695949) (lf 15906676941)) (node (lf 113811198713999) (lf 103366442500260) (lf 5839167571) (lf 16980598971)) (node (lf 121506572230805) (lf 12953559197) (lf 14967087323) (lf 3244321)) (node (lf 56628540203047) (lf 11953940561512800755716) (lf 123709890961617) (lf 3228003))) (node (node (node (lf 13221601413) (lf 139652204838996) (lf 13221601413) (lf 13221601413)) (lf 12819226791) (lf 14832738445) (lf 16040911023)) (node (lf 3422724115) (lf 855785096552530086) (lf 5704810516) (lf 139105000063164)) (node (lf 14966841499) (lf 69823216705591) (lf 123709890928797) (lf 3309867)) (node (lf 1035927981128999046) (lf 56630151028807) (lf 59930430971973) (lf 3342715))) (node (node (node (lf 13355835527) (lf 139654889193596) (lf 13355835527) (lf 13355835527)) (lf 97318524493969) (lf 16040730831) (lf 15973613744)) (node (lf 117108525670533) (lf 1531963) (lf 51682885648406) (lf 140204511707326)) (node (lf 10805813393) (lf 12819292335) (lf 53332690001999) (lf 3244351)) (node (lf 101716705222823) (lf 118211393151111) (lf 61029808365639) (lf 1867876))) (node (node (lf 110510650499205) (lf 3959873587) (lf 114912858284177) (lf 2039929)) (node (lf 1270064576834265106) (lf 35738222026781) (lf 136903762043081) (lf 3227913)) (node (lf 95119098552453) (lf 7121298999747529801888) (lf 17114603743) (lf 3162443)) (node (lf 1417261) (lf 114912455614661) (lf 57731273498697) (lf 126455112319016)))) (node (node (node (node (lf 1089541) (lf 139650862661696) (lf 1089541) (lf 1089541)) (lf 8707709976289488437388) (lf 1679437) (lf 15906480301)) (node (lf 1771031555610981269512) (lf 103366442385556) (lf 5839151123) (lf 2072701)) (node (lf 8117414157133615939732) (lf 139101174472861) (lf 14967070931) (lf 3227941)) (node (lf 10847144912193109417990) (lf 117111478853765) (lf 1013431976714764448) (lf 3244397))) (node (node (node (lf 7231862348606289805445) (lf 136353804124246) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 8781505959783715618958) (lf 5436465223) (lf 140203773452495)) (node (lf 14161191059) (lf 855784546461073558) (lf 121510599237781) (lf 2089087)) (node (lf 999887088542466190) (lf 106115691405495) (lf 139103053717709) (lf 3227955)) (node (lf 22542605918217) (lf 56630687948871) (lf 468429893160960036) (lf 105562780467216))) (node (node (lf 7305658333200028598407) (lf 11879702673) (lf 13893165199) (lf 1007667)) (node (lf 1237015) (lf 4228341787) (lf 122610110881991) (lf 3162371)) (node (lf 15100813457) (lf 9371810785588751548590) (lf 69825364418639) (lf 3350935)) (node (lf 792726454291169416) (lf 1035945575865442438) (lf 495453140528414790) (lf 2080894))) (node (node (lf 24740957921293) (lf 1532083) (lf 123709085556937) (lf 16711876792)) (node (lf 120407060603027) (lf 68723839311917) (lf 136904298930377) (lf 3178773)) (node (lf 125905424130181) (lf 869299194036617376) (lf 140202699579599) (lf 3342667)) (node (lf 7315267629) (lf 119310502109321) (lf 57731273269289) (lf 109963377180726)))) (node (node (node (node (lf 2483200005) (lf 126457259802696) (lf 2483200005) (lf 2483200005)) (lf 7449485359) (lf 5167947789) (lf 1135037413527748780)) (node (lf 6493974569610265067656) (lf 34638307581975) (lf 14698602707) (lf 8389607484)) (node (lf 10805797015) (lf 139100905906333) (lf 123709890978005) (lf 3211559)) (node (lf 100616656707719) (lf 125907840311429) (lf 1859683) (lf 3244399))) (node (node (node (lf 4764803079) (lf 126458870415456) (lf 4764803079) (lf 4764803079)) (lf 35737416622097) (lf 7449731143) (lf 1144045712428351662)) (node (lf 1220629) (lf 106115288719529) (lf 990910679573217428) (lf 69826438225983)) (node (lf 999903581216882830) (lf 12953575607) (lf 9298167940976811344076) (lf 3178813)) (node (lf 57727112224777) (lf 12027736550504854511622) (lf 129757741859012) (lf 1277980))) (node (node (lf 40134925950981) (lf 106114751766673) (lf 53331750412361) (lf 67076786634802)) (node (lf 1252047976952643590) (lf 12819341499) (lf 972895731106496662) (lf 3227907)) (node (lf 1008911880453062800) (lf 35738356162593) (lf 123710025195735) (lf 3293509)) (node (lf 385069) (lf 40136939708425) (lf 127008828350631) (lf 125354795368476))) (node (node (lf 112710479126669) (lf 12550824083) (lf 123709085556881) (lf 8389615707)) (node (lf 981886983818403986) (lf 11658900734477227884572) (lf 1117015867454570696) (lf 3326229)) (node (lf 1026915284316102788) (lf 55530505183301) (lf 1843297) (lf 3211615)) (node (lf 7315365933) (lf 936859236700815496) (lf 66527500509225) (lf 125356540198966)))) (node (node (node (node (lf 10000343173) (lf 125358553464916) (lf 10000343173) (lf 10000343173)) (lf 7449600047) (lf 14832738501) (lf 1648378493358686254)) (node (lf 7674638256168252850312) (lf 34088551759894) (lf 1744981) (lf 139105067180221)) (node (lf 14966841505) (lf 69823350956091) (lf 121510733455517) (lf 3162411)) (node (lf 127005875364007) (lf 1026937276696404100) (lf 15436906723) (lf 3187075))) (node (node (node (lf 10134560903) (lf 139653278580836) (lf 10134560903) (lf 10134560903)) (lf 35737416572945) (lf 7449731087) (lf 15973843152)) (node (lf 10537312403) (lf 16711688377) (lf 1761367) (lf 69826371108926)) (node (lf 53330676293661) (lf 17114341567) (lf 9298167940976408625308) (lf 3309885)) (node (lf 468400752277372936) (lf 127008023060679) (lf 129757741613220) (lf 1638472))) (node (node (lf 92918464454791) (lf 12953460905) (lf 53331750363153) (lf 1859795)) (node (lf 12282159239) (lf 12550824091) (lf 119311441764553) (lf 3326211)) (node (lf 1315075283132653572) (lf 35738289045536) (lf 140202833862871) (lf 3227975)) (node (lf 1433773) (lf 468418346611163204) (lf 127008761233574) (lf 109962437656616))) (node (node (lf 1216014783430647814) (lf 12685090981) (lf 14027399313) (lf 8255135803)) (node (lf 33537051025429) (lf 12685107357) (lf 8255168603) (lf 3326231)) (node (lf 56628003282983) (lf 55530236715013) (lf 53332622835744) (lf 3318163)) (node (lf 11879686285) (lf 647245) (lf 68726792233005) (lf 109964048269376))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1312424c3a90989 0xa3a425c3af0a8e 0x213606281710622 0x1af2427c26d0551) (w 0x121c26348518cea 0x215632684a090a7 0xcf40f248578d26 0x193435e43338666)) (q (w 0x216e2b784d290b3 0x21762e986530539 0xa6242fc3a90995 0x5840ee832902f6) (w 0x1b4436c870b0e46 0x58600286cf0dae 0xe72430c65b0d89 0x12d425b86050056))) (q (q (w 0x218e24986850d4a 0x1032432c64f0535 0x12da433c5650ab6 0x21ae35288698cb6) (w 0x128a436c6830d49 0x2fc085486f890e 0xee426c487181d2 0xe3c25c48738aba)) (q (w 0x6a243bc0cb10eb 0x79243cc2270542 0x173a43dc3310676 0x13b43e0487d8b32) (w 0x1f1243fc7cb0f7e 0x22063e587bf09de 0x1312441c6830d51 0x18ac1174885890e)))) (q (q (q (w 0x2226302886c910f 0x1fa63f587e90fca 0x220a445c7a30ed1 0xd340f2488d8612) (w 0x224632885ae911f 0x39a449c34b0551 0x135a169c50305a6 0xb0c3e54503877e)) (q (w 0x1ae2161c7b90f7a 0x1ef244ac4c50c9a 0x12d244bc7b9057a 0x1a0c35348998712) (w 0x227613688929137 0x1af244fc3c109b1 0x179441a48a18646 0x229637d80d49147))) (q (q (w 0x35a453c16503c9 0x9440f248a98df6 0x22ae1c484bc84a3 0x1ab2456c25f06e1) (w 0x197435348af8c0a 0x1c9c3bf876c9163 0x792459c1dd080a 0x65c15548b58c56)) (q (w 0x22e61388288916f 0x30c00648bb8186 0x10e421f8894917b 0x10fe12f83688873) (w 0x1aa244ac3c10019 0x1b8439448bf8612 0x124425b472983ba 0x230e18a86a89183))))) (q (q (q (q (w 0x1bf2462c31b06bd 0x14c420646fd8f3a 0x10641fd48c78a3e 0x1b8437f48c987f2) (w 0x232e0fd81e48dff 0x14d4466c60b0d59 0x23461e084d6919f 0xe2429880c10979)) (q (w 0x235618a828891a7 0x79246bc1910559 0xb0433543438686 0x236e33d86bc91b3) (w 0xaaa46ec6050c7d 0x1a1428a48df8cc6 0x238e294858a91c3 0x772472c5210819))) (q (q (w 0x14b446147278e4e 0x23a6226863691cf 0x1452475c4210c7d 0x1922077c49b01de) (w 0x2352476c60d04aa 0x97c0e948d584da 0x23c62b9881a91df 0x1992479c0cb1179)) (q (w 0x14c445548f58a16 0x23e633a869691ef 0x1a5a47dc2b50f75 0xc8c1af48fd8ce6) (w 0x2406191829891ff 0x1992481c38d0b75 0x13b433449058d1a 0x242618d8298920f)))) (q (q (q (w 0x1e52485c5490989 0x243630f84051116 0xf7a487c1590375 0x193c450491186e6) (w 0x24562a489011227 0x191a48bc17911f6 0xa8411381a3038e 0x245e48b87cf0d96)) (q (w 0x191a48cc6830d89 0x6ac15c81a30442 0x199c48b82c30f7a 0xb0e02c87a88573) (w 0x1c8c48bc79d0dad 0xc4c0f2491b800a 0x245c3b5491d8602 0x229248bc405000a))) (q (q (w 0x1b5600286d30daa 0xa2a452c79d0ed5 0xae4335491f84da 0x1f0c1e584430896) (w 0x134483866909c2 0xdec25042b98bb2 0x3b429085149243 0x249630885b69247)) (q (w 0x249e1b9837b0f8e 0x792494c6110b71 0x2392181c303062e 0xb6c1a745358a6a) (w 0x1b7a1a7c135025e 0x9c405a46df8dc2 0x239605b84a68dc3 0x16aa495c5f90d25)))))) (q (q (q (q (q (w 0x24aa496c4a10ca2 0x80c0f2492f8cea 0x213c14582890682 0x2fc006493184da) (w 0x9cc3324933818a 0x12841b985b6926b 0x22e605f88b8926f 0x19d434985f90c7d)) (q (w 0x121c1d1890a9273 0x190249dc2b90f82 0x24f633a86930bf2 0x9e4354850d026d) (w 0x128209bc6850cca 0x103449389010caa 0x193c14c4137826e 0x249e305840c84f3))) (q (q (w 0x4dc3e6493f8d0a 0x8a41138221127a 0xad416087bd0346 0x1340bc88fb057e) (w 0xae43e085d70bb2 0x13341df87bf078a 0x1f0c33484cf09a2 0x4de3e7866b1276)) (q (w 0xd8215cc6930f99 0xfac32344cd8462 0x112c26784d18796 0x68c11382210d96) (w 0xa4447d45d7809a 0x176409b88d90bae 0x16da09bc66b0cd2 0x183c20645d78c0e)))) (q (q (q (w 0x24ee32386410886 0x24f632382010c7d 0x133e36584cf0cd1 0x250631f893d0c2d) (w 0x250e11081c70345 0x7921f5c3eb1279 0x11542c049458d16 0x252633a8692928f)) (q (w 0x124a5c92b0b71 0x128a36bc6d90dae 0xdec25346d98caa 0x89c110836c929b) (w 0x254619b82a8929f 0x1904323841d0c2d 0x17e41b9885692a7 0x4c24aac5b90b76))) (q (q (w 0xdec1f0495781d6 0x256e067829e92b3 0x1a4a4aec4971209 0x9b4143495f882a) (w 0x258e0ca81e492c3 0x25961c1837d1029 0x258248dc91b03b9 0xad448f496782e6)) (q (w 0x25ae22f858092d3 0xa62391c72303b9 0x1934349496d8ca6 0x193c349496f8946) (w 0x1dae3b5840492e3 0x7924b9c2f903c9 0x1a5a4bac31105fe 0x25e625089778c9a))))) (q (q (q (q (w 0x1a242b680ed0a29 0x25f630285b892f7 0xa224bfc02100d9 0x1d410749818406) (w 0x261615a89609307 0x16e24c3c2b5109d 0x193c35e49898c26 0x1b4436780049317)) (q (w 0x1b4606784ca8d9f 0x2636344856d0d99 0x12824c7c5410af9 0x1a0c363499186e6) (w 0x265618d829e9327 0x16ea4cbc4870991 0x15242be49998732 0x267603a809c9337))) (q (q (w 0x190a4cfc25b0139 0x9d433249a18462 0x3a405a49a3892a 0xd1436640c18182) (w 0x269e076810e934b 0x19924d4c49109a9 0xd8216fc2e105be 0x222c3bb42e1847e)) (q (w 0x26ae2aa888b880a 0x25ca4d2c68b1349 0x80c18c4973860a 0x26be2fc869a935b) (w 0x1b2c22584d10cd1 0x250c0d18227099e 0x24ec4a244d1809a 0x159c36249b18d12)))) (q (q (q (w 0x13440ca89b11367 0x1f1402685d91286 0xfac1e544d1826e 0x1b2c4a2844b0cd2) (w 0x67c15084cf0d8e 0x19ac2ec804d09a2 0x133e15a866a87d7 0x16321f5c3eb0f9d)) (q (w 0x124425c44d18ac2 0x26d624c86649363 0x1076323841d0c81 0x13c24dbc4e10cdd) (w 0x173a4dcc3c50776 0x19b24ddc4c90ca2 0x7ec14349bd89ca 0x80610086a70cba))) (q (q (w 0x27a4dfc24d06dd 0x13ac33649c18106 0xcbc19a81e49387 0x271e03a8114938b) (w 0x134a4e4c55d09a5 0x135a4e5c4970aae 0x12924e6c0dd0932 0x324e7c37b1122)) (q (w 0xc2c0f249d181ba 0x159c36442fb85f6 0x275612c81e493a7 0x1d4a4ebc25906e1) (w 0x5dc14347538f46 0xaaa0f0c1e104de 0x22ca4ecc04b009a 0x174a4edc61b0c3a))))))) (q (q (q (q (q (q (w 0x13bc33849dd8ca2 0x27862ce85dc93bf 0x275a4f1c24d12e5 0x11bc2ca49d7860a) (w 0x96443d49e58a52 0x164a4f3c36b06e2 0x15842c949e988d2 0x11a42ae859293d7)) (q (w 0x155c28d858e93db 0x5e406782aa93df 0xa2416b89ac93e3 0x20c11749ad8516) (w 0xcbc19a89d493e7 0xa9a4eac36b06e2 0x277426449f5833e 0x27e607582e293ef))) (q (q (w 0x26a24fdc339054d 0x8414749a989ba 0x3ac08749fd803e 0x17dc2f6881693ff) (w 0x280e02481a29403 0x1322502c6050d4d 0x88c4654a078752 0x282602185de9197)) (q (w 0xa24147826f1195 0x19643634a0b86e2 0x26fe19989be941b 0x1b12507c661050d) (w 0x19841454a118c46 0x285623d86469427 0x136236fc6df0009 0x1641f24a178abe)))) (q (q (q (w 0x286e0d082aa9433 0xdc41b7833512e5 0x287e1d485d4943b 0x27a510c0830269) (w 0xd241a14a238102 0xd260f183188687 0xa9a512c1750515 0x89c1554a278456)) (q (w 0x794514c26d109e 0x16642e84a2b8d0e 0x26064c0828a945b 0x1992517c55f09a9) (w 0x9408a4a3185b2 0x28d62cc85d29467 0x28a44984a378752 0x28e619c884e9263))) (q (q (w 0x25a51dc9450d8d 0xdba51ec041008a 0x265a51fc15110f6 0x1c0664a418752) (w 0x12415340cd8016 0x291629284b69487 0x291e303838b0b6d 0x292618682fd03c9)) (q (w 0x1aea525c59d0bb5 0xbc43e94a4d8cea 0x18ac4a24a4f8ff6 0x1f62528c6cb0d92) (w 0x1b22529c84105e2 0x193c339829b0636 0x1014452875494ab 0x223c5284755870e))))) (q (q (q (q (w 0x2752452c623134a 0x16f24eaca1d13c6 0x295e3528a1d8cb2 0x25140f283450d91) (w 0xc24505836a94b3 0x9410281769417 0x21ce271887294b7 0x28da51cc2b11471)) (q (w 0xc4c1004a378bce 0x10e62a784388403 0x1236ec6dd0009 0x1b6c00246d38da6) (w 0x1b6e38f81dc800b 0x77238fc72103b9 0x1cbc13541dd8e4a 0x1c96398826a8e43))) (q (q (w 0x9aa397c73304d5 0x1d9c202426b8e6a 0x1cce3b484048e63 0x101239ac76d0809) (w 0x1e1c2cd44058ede 0x1da63c5859a8ecf 0x166a3b6c7850b35 0x1e0c2cd476f8f12)) (q (w 0x1e0e3d386808b37 0x1a023c2c7a10d01 0x1e7c3a146818f4a 0x1be63cf86f88e87) (w 0x1b6a3adc79f0eb5 0x1e7c39846db8f3e 0x166e3cf859a8e63 0x1ce2386c7a30e19)))) (q (q (q (w 0x1e8c36947398f46 0x1c7e3d1871e8da7 0x1db2399c7a30e65 0x1e8c3c2476d8f46) (w 0x1b9e3ce86e68f0b 0x1c3a378c79d0de1 0x1e7438c470f8f3a 0x1d7e3ce875e8e33)) (q (w 0x1d9a390c79d0e41 0x1e6438847678f3a 0x1d863cc87608e23 0x772002c7990009) (w 0x1dfc37441dd8f32 0x1bd63bf86f48dd3 0x1d5a384c77f0e11 0x1dfc3b147578efe))) (q (q (w 0x1dce3bf87728ec7 0x1b723bec77f0ef9 0x1dfc39a46dd8efe 0x1d363a7874c8e6b) (w 0x1c7238ac74f0e29 0x1d3c37b471d8e9e 0x1d063a787408def 0x218a135c74f04d5)) (q (w 0x18a4206474f8812 0x17e42de477f90c2 0x158c20647878d36 0x124c305877f0f13) (w 0x1dfe29284b710d6 0x1e2e2fb85f31029 0xa2c4c0802102ed 0x1e760cc85de8f33)))))) (q (q (q (q (q (w 0x1e7e30384750c7d 0xa223c4c5590f11 0x197434589810632 0x1e8e138828a8f43) (w 0x22ca3d2c3430551 0x16b42d781ef082a 0x218e31186408f4f 0x9b452ec16b0515)) (q (w 0x237c0cb800c94bf 0x2986234858a91bf 0xcd41b74a638ac6 0x39451e82aa866b) (w 0x299e30c86ba94cb 0x29a632c86730bc6 0x9bc535c029050d 0x88c0f281e183c2))) (q (q (w 0x282c1b8836b0402 0x282e52d81148403 0x29b62d6864b0d25 0x29be2458489122d) (w 0x194414781590b5d 0x29c625384a1016e 0x1b22539c54109b5 0xc241004a758d06)) (q (w 0xa410381768403 0x1aa432e82870512 0x5e40dd4a778d5a 0x9bc0f0828894f3) (w 0x95c12581e483c3 0x29ee18d836684af 0x135a46dc54511b5 0x60c5164a7d8cb6)))) (q (q (q (w 0x2a0613789f894ff 0x1a142b584971245 0x126406d80b49247 0x2fc07482711507) (w 0x2a1e134829a950b 0x9b415880e312a1 0x2a262d1865692a3 0x6ea545c5450af9)) (q (w 0x15cc53a4a8d831e 0xcdc19f87fc951f 0x2a4e32a829a9523 0x1cf254ac6870d51) (w 0x29d217bc2f703ba 0x5da39ec573067e 0x108c03e4a9783f6 0x2a6e016839c9533))) (q (q (w 0x60c2e94a9d8842 0x12da550c599153f 0x2a962998aa38192 0x226242dc3b910b5) (w 0x32c25b48998a5e 0x2aa62b5840c954f 0x282555c1810539 0x288a556c07100ce)) (q (w 0xcfc1b64aaf80c2 0x20403a80969563 0x2ad615882a89567 0xbd244fc0e1113d) (w 0x7743a447378e6e 0x2ae61648ab78656 0x12ec21180270739 0x12da55dc0c9022a))))) (q (q (q (q (w 0x2afe0648abd89be 0x195a468c0e111a1 0x19e434b4ac184ce 0x32562c2eb1587) (w 0x2742563c0db01c2 0x85c35d4ac981ca 0x19cc5334acb842a 0x2b3e30c8644959b)) (q (w 0x9b41624ad18d76 0x2ac2569c28f051a 0x1e343014ad58292 0x2b662098ad78e62) (w 0x85410982791595 0x1cae36d872a84f3 0x2b343224adb8486 0x1cc43b84acd8d4e))) (q (q (w 0xc9c14c477188c2 0x2b7e1df84d295bb 0x2b72570c1ef0c05 0xac41444add84ce) (w 0x137c26a4ae384da 0xd1c4f94ae58922 0x2b9e1a58a7493e7 0xce41b4830514a1)) (q (w 0x194c2e94ae98562 0x854109829e95d7 0x2bbe10a829895db 0x24b2578c1eb0d35) (w 0x2b0a579c5fb0702 0x5345584af585d2 0x2be62b9880e95ef 0x28b257dc03b0ba5)))) (q (q (q (w 0xa3257ec2170426 0x16642d64aff8612 0x10d421d85ce9603 0x2c161848ae29607) (w 0xcaa57dc03915f5 0x188c3234b0785a2 0x2c2e2cc85aa9613 0x2582586c91d0519)) (q (w 0xaba587c2b10612 0x124455e4b1181c6 0x2c4e306887a957b 0x2c56146865d0d51) (w 0x2c5e18f867d0d79 0x176a58cc6230d95 0x2c763118b1b877e 0x12ea58fc59915f5))) (q (q (w 0x11fc1fb4b218922 0x2c962fe85b09647 0x152c2bf84330d71 0x2ca618f835c964f) (w 0x2ad255fc491157d 0xb40064ab584da 0x2cb600b81bc9657 0x1b32578c1ef15e1)) (q (w 0x137c2814b2f8c46 0x32425d4b318922 0x282c5694b338922 0x1044209892c9417) (w 0x2cde2d4869a966b 0x1aea59cc54b0d79 0x107c29e4b3b8cfa 0x18a448c4b3d8972)))))))) (q (q (q (q (q (q (q (w 0xc4c306889a967f 0x4bc084809c9683 0x204206857108da 0x11b404e410981c2) (w 0xf142294b43810a 0x15c4042846d0c4a 0x1eac29987b2968b 0x104420988568f57)) (q (w 0x294412c836c8f67 0x18025a3c33f0292 0x187a5a4c7350f22 0xbbc48d4b4b8f36) (w 0xdb458986489237 0x2d3e33b8696969b 0x1c9a594c2e91651 0xd7a5a8c2330472))) (q (q (w 0x67c2ee4b53864a 0xc544414b558c4e 0x2ba412c8a5096af 0xcdc1b44ae98672) (w 0x17ec34d4b598562 0xcb63a4832c96b7 0x188c26d865f0bb5 0x116c2c04b5d877e)) (q (w 0x2d8617288f896bf 0xd7a5b1c4f909a9 0xc741ae4b658642 0x19643664b6785d2) (w 0xf0407284d696d3 0x2db658b88b296d7 0x128207fc0ff0a09 0x1a1c3554b6f8912)))) (q (q (q (w 0x244e489829a96e3 0x28ea5b9c33314a1 0x28ee12c824d0666 0x2b8a5bac5990b5d) (w 0x1a4a571c3070192 0x5341b64b778826 0x5345a64b7984c6 0x174a5a6c26308fe)) (q (w 0x16642f48a7f086e 0x188c20e4b7b8306 0x2b7a5bec6231476 0x79256fc4df0922) (w 0x1a1c2ef85db0456 0x1ab4354860d0cb2 0x1194238840c96ff 0x12e420f839c9703))) (q (q (w 0x240618b83896e 0x14f40a38098970b 0x2e1e205808508da 0x1a4a5c4c6870d4d) (w 0x8b452c4b8b8b4e 0x2e365a08a751232 0x17825c7c32310a1 0x17e44964b918c4e)) (q (w 0x247430686a69727 0x56c5924b9583ca 0x2e5e0be81be964b 0x188c36286590bb9) (w 0x2e6e32c85da9733 0x188c09b8b9d8d8a 0xd345284b999732 0x2e861888975173f))))) (q (q (q (q (w 0x1cd25d1c2f10d2d 0x2d925d2c54b0a8a 0x15143b54b658466 0x193c4804ba78a96) (w 0x2eae22b857e9753 0x233a5d6c6751745 0x38c4494baf862a 0x2ece22686cc9763)) (q (w 0x7925dac45d0b01 0xcca5dbc259049a 0xe8c26d4bb99682 0xb944bc4bbb819e) (w 0xee42064bbd94e2 0xa3452d810a977f 0x2f0e127809c9783 0x21da5e2c2f106b9))) (q (q (w 0x19dc3494bc78922 0xee42b884d29793 0x14441c48bbe9797 0x2d425c8ae509ae) (w 0x124413880c301b6 0xe2603083fa816b 0x32288c0db0019 0x2d627380b5178e)) (q (w 0x68a489c3231225 0x2f362ef85db0456 0x2f3e1fd802307e5 0x12e25e8c3a107e5) (w 0x29ac1444bd38186 0x2f560c181ba94d7 0x13625ebc95b09b1 0x321e0c3c101ca)))) (q (q (q (w 0x19d435c4bd98932 0x2f761368bb097b7 0x139c24888d10169 0x7941a286c6816b) (w 0x234612d824f128a 0x4525efc6291281 0x14bc4364be180ee 0x20c04e4be38c16)) (q (w 0xd343634be5849e 0x25d41444be78c56 0x20404b4be98192 0x2346468864697d7) (w 0x296c5f6c6630519 0x2fc6259828c97df 0x115c1ef84350afd 0x2fd6177836097e7))) (q (q (w 0xd7a5fbc5a70941 0x17ec2d54bf995fa 0xe9c1ef437786ee 0x2c0e581857e97f7) (w 0x1e425fec03d0765 0x2ffe30083870eae 0x300625181f70032 0x215a601c5a716dd)) (q (w 0xa72602c5fb0702 0x10bc2e74c078312 0x2c0e5818c098866 0x272605c7950c41) (w 0x190a606c09f003a 0x15a42694c0f8c46 0x304e0fa815e9823 0x192c36686190ba1)))))) (q (q (q (q (q (w 0x177260ac6970ce6 0xfae35785db07d6 0x14ea60bc44d0799 0x180229dc53f0812) (w 0x5da29fc6db0f1a 0x7403e4c19871a 0x15f200ec09d013e 0x118c2c94c1b827e)) (q (w 0x226a60fc565183b 0x12743324c21840e 0x309629284bc9847 0x28ea613c6050d49) (w 0xb9434b4a3b8c46 0x28260208a089853 0x226a615c5f90b55 0x18ac52483690c76))) (q (q (w 0x1834356463b9326 0x275c199836a985b 0x1f7c2f587e6985f 0x30661c78c189863) (w 0x30ce3678751070d 0x30d6145898102ed 0x212261bc0750141 0x5cc2dc49dd93ba)) (q (w 0x4dc2ee4c398c12 0x16742dc41378bb6 0x115c37b84049877 0x30fe2ce85b6987b) (w 0x31060418221012d 0x32513c22d144d 0x311606c8c4381be 0x28da623c49109ad)))) (q (q (q (w 0x306425e4c4982f2 0x9b452189869833 0x18ee5dc863a9487 0x4da625c0490349) (w 0x7d456b4c4d8b3a 0x10e621c8440989f 0x11060af870f0ed5 0x1b2c3648a271289)) (q (w 0xdec2d74a278686 0x13a41c684b498a3 0x30662748c1898a7 0xa2a460c4dd1181) (w 0x8840d24c559832 0x316629286ac98af 0x259a62dc47b0c91 0x247435349678622))) (q (q (w 0x317e0628a2498bb 0x432630c0e5188d 0x15f2092c11d024a 0x2bc41b04c638a86) (w 0x11ec2c94c6585de 0x13f42514c6789c6 0x22b615e88ac98d3 0x2caa635c59d0cc9)) (q (w 0x12ec147828904e2 0x31be2a48c1a98db 0x162a638c62b0d95 0x12f2639c47b09c6) (w 0x164263ac0c7071e 0xeec2ed4c778902 0x1b2a63dc62f18f3 0x31fe3148c7d8ac6))))) (q (q (q (q (w 0x12e2640c5b50975 0x11ec5e74c83871a 0x159c3654c85877e 0x18a42ba86ca990f) (w 0x322e29986aa9913 0x1a9a5e8cbcf17a1 0x32363098683061a 0x2f9a473c68311cd)) (q (w 0xc8c1ad4c8f8d06 0x135422584d69923 0x3256191835c9927 0x325e25b841f0971) (w 0x90259ecb3d096d 0x8fc1af4c998e5a 0x327630c85ce9937 0x28ba64fc14f0b25))) (q (q (w 0x12c26a4ca181c2 0xf1c26c4ca389a6 0x1a442d54ca581c2 0x111424b840c8d23) (w 0xfec46484d709b2 0xfee020804909ce 0x136a222ca671899 0x13943344ca781c2)) (q (w 0x32ae23a85949953 0xfaa656c14b0b1d 0x9fc2dc43eb8c46 0x182c1ce4caf8d4e) (w 0x60c48a4cb18c0a 0x32ce2a48b8e922b 0x32d624884df1131 0x15e265bc3c709b5)))) (q (q (q (w 0x196c6514cb988aa 0x32f62b0889e9977 0x319a65fc46f0b19 0xc244574cc18abe) (w 0x331618488ac9987 0x162a663c2250c7d 0x4ec1b04cc98abe 0x2e263028b889997)) (q (w 0x16ea666c2230c89 0x15942c64ccf8b3a 0x23862ab88e099a3 0x1782669c65b0d49) (w 0x52c2c64cd5877e 0x159c64f4cd78a56 0x336624b8ca2993f 0x177a66dc31b0261))) (q (q (w 0xfee1df8bcd07f6 0x28266ec6fd01ad 0x19aa66fc47900ee 0xc545024ce1857e) (w 0x11943234ce38d06 0x339e378873a99cb 0xd72674c62d0c81 0x18a43234ceb827e)) (q (w 0x33be1e684d299db 0x742678c49709a9 0x18242df41d18332 0x33d610d862099e7) (w 0x21b267bc5250969 0x664155486d8a4a 0x2cfe2b18b3e99f3 0xa2267dc6090b71))))))) (q (q (q (q (q (q (w 0x5b448f4cfd8566 0x10841d04cff8566 0x2f7a680c3f3179e 0x2a025efc40708d2) (w 0x7944a28975068a 0x340e12d824f1503 0x136426a83c917b1 0x3416137828697b3)) (q (w 0x9141284d0782da 0x65412481d284a3 0x113402183ce9a13 0x1782685c3f307fa) (w 0xca44594d0d8c46 0x13ac3344d0f864e 0x174c10d818a9a23 0xc0c5b8418b8b9e))) (q (q (w 0x125c4704b7183ca 0xb6c07b48e18a32 0x34561a189929a27 0x1a9410582d703c9) (w 0x125c6084d178d52 0x34660fa869a9823 0x34c14e803d0991 0x347621783b49a37)) (q (w 0x297268fc54910a5 0x39445b4a5d8196 0x2f1e26f8bc6916f 0x2782690c3470559) (w 0x167458e49e1833e 0x3496305889a9a47 0x2622693c6630515 0x188c4c94d2982e6)))) (q (q (q (w 0x34b62ce8b1a9a57 0x732697c41507bd 0x10841cd4d3182ca 0x1b3432d84da9a67) (w 0x19d42a486b89a6b 0x34e630086949a6f 0x34ee1bd85f11779 0x341a5c8c1951721)) (q (w 0x15e2683c2bd05f2 0x4e44c74d3d87a6 0x275c4df89729a7f 0x11341e549bf985e) (w 0x12ea6a0c5dd185f 0x35043ce4d43871a 0x33963148ce48f3b 0x16526a0c4ef0cd1))) (q (q (w 0x18da6a2c47b09d2 0x111e3208649088e 0x19226a3c02d0735 0x164a6a4c60b08ea) (w 0x13745224d4b8902 0xc3c4674d4d8922 0x290e15a8a42919f 0x297a65ec4e31979)) (q (w 0x179451a4d4f8566 0x35462f28a2c946b 0x2bda58fc5e5163d 0x14743a74af784c6) (w 0x1e8634187a08e9f 0x27526a9c5e51601 0x17a453f49d58562 0x35562f48b7494ff))))) (q (q (q (q (w 0x31525c3c407170d 0x51c0844c559302 0x2e1624a8b848213 0x355e2f685f31071) (w 0x1ab458a865b1901 0x32418a85330d52 0x191c316840c9903 0x5dc1ce81c907da)) (q (w 0xa240f2802d0842 0x1a1410384b70976 0x1ab432d865d0d0e 0x32418a88c3162a) (w 0x280461841c98a66 0xb0e16187be9863 0x195a6accafd0375 0x34414986df0ed2))) (q (q (w 0x131c42883ab0752 0x121c1bd837d098a 0x2482149c4870942 0xaec3354d5b890e) (w 0x183412d86489abb 0x1a1429088c29abf 0xfb61f6863e8a43 0x1ab2461c7730f21)) (q (w 0x60c51b4d618842 0x359615a866c9ac7 0xa626b3c41f1a8d 0x17426b4c2c90596) (w 0x85c10a896d92da 0x35b61d485ce9ad7 0xc4c3564d6f8b32 0x14a42064d718c1a)))) (q (q (q (w 0x13a42c54d738a32 0x5542ca4d7588f6 0x165623d84e90a4e 0x35de39987770aa5) (w 0x23cc25d83e9096d 0x35ee24b84da9af3 0xa726becc330941 0x12826bfc0d104d2)) (q (w 0x6448d4d8192be 0x246e25184a10d2e 0x360e36786ef0179 0xe94442843107c5) (w 0x361e0f481629b0b 0x16026c4c70b02c5 0x1b326c5c45f027a 0x34c6c14d8d8c62))) (q (q (w 0x157c26d4d8f81a2 0x11d429585909b23 0x33de26e8cf69b27 0x1a5a67ec26d19f9) (w 0xe406b4d9585de 0x13626cbc29b0532 0x272a6ccc03f0086 0x53c0974d9b877e)) (q (w 0x367e43286ba9b3b 0x22ca6d0c7650769 0xf7a6d1c54d0a9e 0x11ac2064da58be2) (w 0x197c25d447788ee 0x1f2c27087c29b4f 0x1fdc2f287f89b53 0x1dc411e88b29b57)))))) (q (q (q (q (q (w 0x199c6d487c0847b 0x36be36786e29b5b 0x18fa6d8c5490d7d 0x245a6d9c60b08e2) (w 0xc745a84db5885e 0x326dbc35d06c2 0x36e614389fd04e2 0xd443dc8897087d)) (q (w 0x141c228840c887f 0x22342128b731326 0x2d045dc83091136 0xa7432985d09773) (w 0x126406e84d49b77 0x36fe30286489b7b 0x14e26b0c41f1ac1 0x370635386ad0d0a))) (q (q (w 0x13126e1c9630bc1 0xcb26e2c54f074a 0xacc4b0432d83ba 0x37260528d829b8f) (w 0x372e2a385430ed5 0x245a6e6c2170c3d 0x2ec05c8dcf86ea 0xe94243886f0942)) (q (w 0xacc52e4dd18756 0x374e06584ba94bb 0xf2a6eac54910a1 0x1342ed4dd78086) (w 0x1d7c1da4dd98bba 0xf246534ddb8ed6 0x17262e48298994f 0xa4e33a85490525)))) (q (q (q (w 0x245a6eec183037d 0x37860688ddf81a6 0x312e1538c4b0551 0x2d2a6f1c6df1b41) (w 0xe8c3684de58e52 0xe6a368c5e3055e 0x3442634de78056 0x12c023834e9bd3)) (q (w 0x37b64c582989bd7 0x2a9a67bc49119ed 0xa9a6f7c5250922 0x130c14f4df184da) (w 0x57e00b815e9be7 0x37d60f881f70b59 0x24026fbc8591091 0x22ca6fcc18315d6))) (q (q (w 0x1b4c4544dfb85de 0x27761d489dc9153 0x27da6d7cdaf00b9 0x27724fbc3b101a6) (w 0xd2c4e949dd8306 0x60c57582989bfb 0x37fe2a08dec95d7 0xc8c6fc8df31bd9)) (q (w 0x19d434a4df38306 0x380e19186be9c03 0x1282702c5490af1 0xdfc2d74e07890e) (w 0x11c1e64e0982ba 0x16bc60985aa808f 0x152c30d86b89c17 0x383e1bd8b6e9c1b))))) (q (q (q (q (w 0xea4246854d0989 0x56c11c81c09c23 0x9d406c80c09c27 0xe0c2d740c1892a) (w 0xec451a4e1582ba 0x86c3944e17830a 0x134627184d09c33 0x386e39181810dad)) (q (w 0x1c9a70ec2b3109d 0x131270fc325063e 0x1b5a710c6510d6e 0x6ec0df80d30026) (w 0x121c6c04e239afe 0x389e32585d09c4b 0x22ca714c1831afd 0x34c36b4e2b8a86))) (q (q (w 0x6260c489f69c5b 0x38be10c821f0ba1 0x2242718c573165d 0x33aa448c92106f6) (w 0x50464d4e3385e2 0x38de02184da9c6b 0xed401b803d037d 0xd841768e1e9c73)) (q (w 0x131401d8dc89c77 0x265a71ec48710a6 0x1d7c05e8e39014a 0x38fe202876b0dee) (w 0x702720c56715cd 0x4041ad4e438036 0x10d42644e4586be 0x39261d884c89c8f)))) (q (q (q (w 0x1d64202838716dd 0x6fc01989969c97 0x692726c1850762 0x393e09a80450452) (w 0x28b451a84370c41 0x1e6c5708d53035a 0x2f6a570cafd0f26 0x153c2628afd886e)) (q (w 0xfdc23d84f29ca3 0xd2c36543f987f2 0x2cea729c6230ace 0x1c8c70f854f1b9a) (w 0x39563bd85529b9b 0x282e18a852d1415 0x1d942028e0f0769 0x396631188d09caf))) (q (q (w 0x52c5054e5b88f6 0x39762fe86949417 0x397e0c18d7f122d 0x63a730c5650819) (w 0x398e0de81c10426 0x399628d852b0819 0x6f2733c2b1054d 0xc2453b4e69807a)) (q (w 0x58c0ec872e9cd7 0x1f4c67187fc9cdb 0x19e469c4e6f8fee 0x19e434a4e718f1a) (w 0x6fc0eb818e9ce7 0x398e7318d8702c6 0x1aea73ac4110b01 0x1a0c3ed4e778646))))))))) (q (q (q (q (q (q (q (q (w 0x39e64578c27062a 0x398a73dc6810cad 0x1b4c36e87170e26 0x10141ba8de28e2f) (w 0x37cc14f81811cfb 0x132421a854d0646 0x361c0de4e7f890e 0x378c38981831bba)) (q (w 0x361c0df4e818dba 0xf5c6194e83837a 0x38ec1af4e85802a 0x3a1e58b8b511c77) (w 0x2942744c6dd0e5d 0x1012185cb470616 0x15342a786751c4a 0x39761778e5c968f))) (q (q (w 0x1f32745c15b0375 0x1f143e787b711ce 0x3a3672087ba91cf 0x3a3e318834d1325) (w 0x1c9a748c47b07e5 0x56c30e8e9384ce 0x16646a98a7f0cae 0x378c21689269d2b)) (q (w 0x1eec06886dd1d2a 0x19cc34282b10bf2 0x22fc73587cf0d5a 0xec3e68bb90612) (w 0x1c747314e6b8b42 0x3a5e2cd87690e16 0x39ca74cc1630375 0xe9448b4e7385d2)))) (q (q (q (w 0x5fc459491786fa 0x3a2c3914e9b875e 0x192c0d685ac9d17 0xd6413382d50532) (w 0x195a74ecb5106ae 0x1694393835b059a 0x7040bd8297052a 0x384c3018e9d037e)) (q (w 0x390e00a8e428c07 0x2ee63e68bb90f9d 0x6842ef4e9d8f7a 0x2cb60088b2c9d3f) (w 0x702750c0bb0da9 0x352751c011002e 0x3a1c5a881011922 0x35605287bd162e))) (q (q (w 0x1b02743c03b0da9 0x100e201867b0c3e 0x378c202867b1d29 0x6f449083810b52) (w 0x1c4c36f84a11d06 0x100c73e46c18dba 0x5ec14b8e7d8306 0x1b4c37d80d49d2b)) (q (w 0x646e480a50dba 0x121c262803b0942 0x1c8a06ac86f10a6 0x214456282f3043e) (w 0x1eea752c8f917b6 0x24847354b05960a 0x13144298cc30f8e 0x21bc24384a10032))))) (q (q (q (q (w 0x1c8a735c68f01aa 0x1741338ea7846a 0x1284360829907ae 0x1b0636986e50dae) (w 0x79c360817b1cf9 0x8c41b6831b10f6 0x1b0636f879b0942 0x9c414c80f719b5)) (q (w 0x564146826504de 0x15943608e950376 0x14a428c840d085a 0x33c3e281511cd6) (w 0x1b7c3cd8dc901f2 0x131401d84a10032 0xc2442980a5090e 0x21bc05b80d5160a))) (q (q (w 0x1b0675287cc81ab 0x245c0bd82970805 0xdec1ba83a91d06 0x1b7438986df0f36) (w 0x214c24384c50076 0x1b5c06a86c08807 0x131400c803b1b92 0x121c42980a50942)) (q (w 0xdec38b40d590de 0xf5c20146c18032 0x36ba201c487098a 0x1c5e0e080938126) (w 0x13a66dc6130b79 0x294750404f8102 0x39f600c84a09cd7 0xec7358e959c7a)))) (q (q (q (w 0x39ae4298487098a 0x100c217841108c1 0x1dd42508579027a 0xec6e486df0afa) (w 0x214c0528487098a 0x121c4378e7d1cd6 0x188c52540d581aa 0x1dd623a840c8807)) (q (w 0x1cd43b74e6b88d2 0x39ea750c3a50752 0x39ee1d28ea10e6a 0x1f5a752c23b1d4d) (w 0x16fa753c8350a5a 0x36bc0de4ea98c0a 0x1b5c3918ea50426 0xea41eb86c09d57))) (q (q (w 0x19e417586988d83 0x1ef451c87ba9d5b 0x24e04981be9d5f 0xec758c0a50da9) (w 0x214c24384c51d67 0x3ad6243886f1cfa 0x3ade0dd817b0e45 0x1fa75cc3ff1af9)) (q (w 0x105434d4ebb843a 0x3afe6be84a11d7b 0x2292760c2150e45 0x3b0e41f88390ace) (w 0x3b160e083d70941 0x39c6d7813b0209 0x30cc1ff84011d02 0x1b5c38084870942)))))) (q (q (q (q (q (w 0x29fa073c0d301a2 0x1e6c6f18ec78c42 0xb4432b4ec98dbe 0x1c8a765c29905a3) (w 0x56c2d4817b1d5a 0x1efa766c1c1037e 0x199c766805107f2 0x13141d184bf093e)) (q (w 0x214c06980d10dae 0x121c71e84a106e6 0x514169810487f3 0xa5c14a835b0cae) (w 0xf5c1e98e830122 0x7cc0eb807f0942 0x1bb4762816303e2 0x1c4c36b87070e02))) (q (q (w 0x19fc48b41f38dba 0x3a0c14a865716a2 0x1c4c25083d706ea 0x1b741d4876f03e6) (w 0x13144378e3d074a 0x3ad442980d101a6 0x51408246ed890e 0x3a940f581ed1d8b)) (q (w 0x195c169867f0e46 0x245c741817b052a 0x1bb425083d706ea 0xe941d4876f03e6) (w 0x121c262886f1c7a 0x1c4c36b87070e02 0x214c06980d10dba 0x7c407341ed9d6a)))) (q (q (q (w 0x30cc0dd8723082e 0x128414b8321063a 0x34436b84871c8a 0x121c2628e9d01a6) (w 0x3a02073c8531c7a 0x34411f8daf1d72 0x21bc0f680e701a6 0x3ad44298487098a)) (q (w 0xb3c08240e781aa 0x3a941338d690532 0x3a040c18daf011a 0x30cc1ff84171bc6) (w 0x39c74e408d8dae 0x19dc07f40e781aa 0x3a6207fc487169e 0x38e475f818305e6))) (q (q (w 0x3744619808d07fe 0x38f407384a101fe 0x1d9424384c510de 0x34436e87130dbe) (w 0x39e75a885301a6 0xa5c190831d1d15 0x39c36b8e9d1c8a 0x34c06a886f1c7a)) (q (w 0x7b675a885301a2 0xb9c1ae80fb0c05 0x8fc5a88daf063a 0x3a7436f87930dba) (w 0x38f40738d5b0702 0x34c24380d510de 0x7b475a885301a2 0xfe20f6c4870942))))) (q (q (q (q (w 0x25c414c41f39ab6 0x5ec10a85a9059f 0x3a945a88adb1d56 0x128456281f315e2) (w 0x1b740738d5b03da 0x34c0688e3d0dae 0x3ad4429848710de 0x39e243886f1cfa)) (q (w 0x38f20f6c5750819 0x12842be8019027e 0x6475841f3890e 0x4f46d743a58076) (w 0xffc2088e810af6 0x38f41d28d3d1866 0x128426280190076 0x39c2438853014a))) (q (q (w 0x121c74a43f990de 0x180e586880c8af7 0x1b7c3b28d1d0af1 0x248425083830076) (w 0xfe443780a5098a 0x19fe429848701ce 0x5641328bb90c05 0x87c0dd82110532)) (q (w 0x2b8453f81831d92 0x354743867f1096 0x39c0f98921016e 0x12841c186df0702) (w 0x121c262803b07f2 0x3564378853014a 0x15e41c180ff1b69 0x35460284a10af6)))) (q (q (q (w 0x214c05284c50076 0x21bc1fc80e7090e 0xdd41d5891681ab 0x246416b88b481cf) (w 0x2814754820314a2 0x115450c41f38d06 0x180e01b8e6887f3 0x6f233fcae70f75)) (q (w 0x180c26480390066 0x1bb606884c88c07 0x130c14e81831bc5 0x1c1e75488068e03) (w 0x2e5a425c6230d8d 0x1cd4459805516a2 0x8cc36d48b58eaa 0xe430081bf0f1a))) (q (q (w 0x22d421a84c90066 0x245e20a8600916b 0x13fc32b4ae18d36 0x167431185dc961b) (w 0x1a6c20a88b4972f 0x22d62438af5169e 0x398a68ec1830ba9 0x34f62648a0707ae)) (q (w 0x1f3a6dac7131cd9 0x4ec71d4e3d9112 0x1d5c3894e3b847e 0xe41f18e83070e) (w 0x10d421884c90066 0xe42644e638002 0x1c4c1d580551d06 0x473187350eaa))))))) (q (q (q (q (q (q (w 0x1c4c38d8d3c9cd3 0x7cc3fb4d3d814a 0x1b042644e6d95ce 0x1b0600c84870daa) (w 0x1f3c3e683731cd9 0x3a063608c329cdb 0x15042438e6d0941 0x1cd469e86c09cdb)) (q (w 0x121c00c83751cd2 0x3a1e00c87551a7b 0x181461386590b6d 0x3a561b987c71d17) (w 0x16dc316865918b9 0x1034302847b0c7e 0x3a5428c87c70f7e 0x3a1c2078d3d06e6))) (q (q (w 0x381c3e2854d0a9e 0x2c143de4c5d9cda 0x35462e87cc9cdb 0x2b9c3e74c5d90de) (w 0x39ba573c5490a82 0x3a1c2088581027e 0x150c2a4854715ce 0x2dc73684870942)) (q (w 0x3544378c5d0f9a 0x317635a865695cf 0x39b648e86311231 0x1a941058c271d85) (w 0x20d2737c6830d52 0x39be3418e6f184e 0x210c2ce86050b6d 0x34747378e95907e)))) (q (q (q (w 0x1642737c4350876 0x3445434e9988ea 0x220c7368808950f 0x3174543488d911a) (w 0x540de4c5d84d2 0x39b66bf86df0036 0x3ad600c80e71bc5 0x60475cc0371d05)) (q (w 0x60475c84c89d93 0x3ae638686d301a6 0x39b43ad81830769 0xe1c38a87511d92) (w 0x3aa2766c4011c96 0x7040f38ec302b2 0x99c0bd8b510e4e 0x1da438586571d06))) (q (q (w 0xdcc36f86cf0dba 0xc6c4e94ecf8032 0xeac3418ecf150e 0x274e1eb8487140e) (w 0x20dc767cb411149 0x3b345038e9513a6 0xdcc2a084870986 0x1b2a4e9c4ff0032)) (q (w 0x174c30c86531212 0x296274ac1831a3a 0x58c0f38ed197ce 0x99c14a8b510376) (w 0x1b7c74a87690cae 0x294367870b0dba 0x3542a086830032 0x1f3c24384c901a6))))) (q (q (q (q (w 0x274e06a84ff13a6 0x35dc769c3750769 0x3446bf84c90306 0x1dec75c87610006) (w 0x121c4e985530eee 0x1f124e9c01901aa 0x274c2168e6f1ae6 0x354573886f06e6)) (q (w 0x1b7a4e9c4870942 0x2a1c73f829f0302 0x8e46e64e6f8646 0x1b5c36e8e450466) (w 0x1e5473780d31b1e 0x2a1c24380191d72 0x37362508df30646 0x1f3273fc86f090e))) (q (q (w 0x3545738e7f13a6 0x3b0c5cb87c893a7 0x1c8c0f387cf0f8a 0x3a0c133817902f6) (w 0x1b3c3b4870b0cae 0xeac1eb86df0dae 0x1ddc2a984ff1d9a 0x29d273fc4871d72)) (q (w 0x150473f8a870636 0x395273fc7cf0032 0x281c6bf80051d9a 0x130c73f81830762) (w 0x1f221d8c019090e 0x15041d88e951d9e 0x35cc44643b18f9e 0x10b421a8e950f8a)))) (q (q (q (w 0xec62a087cf0762 0x2bb475281e915b5 0x3b2471c82670e1e 0x3ad40738d1b0c06) (w 0x642438eb90eba 0x1d8c769873481cf 0x39c0018c5d0ede 0x130c2a7854d090e)) (q (w 0x12823b7c86f0762 0x21bc4e984870762 0x6ac06a868f15ce 0x6c456e8ea48763) (w 0x3b120d8c6d71b5e 0xb4c7558ea503d6 0x3a0c14a86570cfa 0x1c0c36b8d870362))) (q (q (w 0x2236367870b000a 0x1c9c38b810103f1 0xa640bd81af00fe 0x1b7432b867d0d6a) (w 0x56457f8706835f 0x1ad613282950376 0x1fc08280910289 0x6fc0b0817b03e2)) (q (w 0x6bc33e82d30382 0x105c44686b50cae 0x10142088375082a 0x1c0c36f8373016e) (w 0x1da400c80a5000a 0x3ae436f86eb0e0a 0x132405280d31b1e 0x121c70380190ede)))))) (q (q (q (q (q (w 0x1a3c4e98ae710de 0x3541d8854f0a9a 0x1adc68e407f8356 0xa3413287010532) (w 0x6ec0ac87070612 0x274c20283750362 0xec42a7854d016e 0x1c2c7418e6d06e6)) (q (w 0x60c6bf89f70d9e 0x354437801900fe 0x12840d5868f15ce 0x99c765407f890e) (w 0x3a9435a86568123 0x3a0c6d780910f06 0x1c2c36b86df0d1e 0x90c0e041458d9e))) (q (q (w 0x58c082813d1b5e 0x1e0c16981d9059a 0x5140bd82950cae 0x1438186df0d1e) (w 0xdd420b86cf0e16 0x3ad43b484050992 0x15242a38d830dbe 0x2dc06a807f0a86)) (q (w 0x6475c872d06e6 0x121c0d5868f15ce 0x34c07384c8800b 0x1a3c5738487000a) (w 0x35403f85430a8e 0x2c1c32b40058356 0x1d943b6874d01cf 0xb4473d41058eba)))) (q (q (q (w 0x4141da83751d42 0x35fc54384c902f6 0x1400180d1014e 0x151c3478ae7090e) (w 0x35403f85430a92 0x87c14c40058356 0x34742e986210ca6 0x3aec04941058306)) (q (w 0x414261808d053e 0xdd420b8daf027a 0x15242a384050822 0x360c06a807f0a86) (w 0x3ae43758e6d0f36 0x1b3c3858e83090e 0x640c18d7f13ee 0x140d5868f15ce))) (q (q (w 0x121c25184870942 0x4fc73a8404800b 0x23600c8d830dbe 0xdd42c083571c71) (w 0x39a4264829f0822 0x1d7404680d30302 0x1a3c57384871d72 0x6ac06a85430a8e)) (q (w 0x51600c807f000a 0x5863b687850cad 0x1d741da83751cf5 0x2a1c264831d02c2) (w 0x51400180d1014e 0x151c3478ae7090e 0x35403f85430a92 0x121c25080050356))))) (q (q (q (q (w 0x30ca0a2c4870946 0x1604741841107ba 0x1b3c09f870b0942 0x27dc2518b2d1b06) (w 0x140a281831afe 0x121c3478ae700fe 0x39c54340058356 0x39b436f817b014e)) (q (w 0x39a403fc74d0032 0x151c2028dcb0ece 0x1322073c5430a92 0x346c6c7807f1b42) (w 0x1604327864b0202 0x10543e68e250d36 0x14243841106ea 0x6ac06a85490a8e))) (q (q (w 0x35424380e70032 0x7c454640e78356 0x1c7417a81d715e2 0xed43ae87650e72) (w 0x58a0a2cdc90992 0x7c40b0c6f30e22 0x5140018603017a 0x1a6c2c086790202)) (q (w 0x3a1c20884151c4a 0x121c0738ae71a7a 0x6ac06a85430a8e 0x7d40b140e78032) (w 0x121c07384a0828b 0x1804756872481cf 0x1bd43c98657017a 0x1c5438881e90b36)))) (q (q (q (w 0x3a0c0df870b0e26 0xeac02a84c90072 0x195a0d7c6030006 0x1d443ab859b1b6a) (w 0xc00c81af070e 0x13fc74341af8c06 0x3542438e63035e 0x3a5a0d7c1ab15ce)) (q (w 0x29c264865707ae 0x6424386c1014a 0x1d442cd86568363 0x6c46be8387014e) (w 0x3542438e8709fe 0x6c60d780190356 0x6bc0d88eb11c8d 0x121c0d5801901aa))) (q (q (w 0xe40198e82835f 0x180c6c38e390992 0x6c61da84c88073 0x1c343b080391d62) (w 0x25242a987770ef6 0xffc2008375082a 0x2b9c06a8487035e 0x1eea0d7c0190356)) (q (w 0x39c0d741e98562 0x3b32121c4870942 0x34c73484c90756 0xb360d580d5090e) (w 0x1ebc311848111a1 0x1802168c80f1012 0xb4e3498b4f03ee 0xb4a1d8c1511a95)))))))) (q (q (q (q (q (q (q (w 0x10140d580d509fe 0xb4e16686df0f26 0xb443d484f50761 0xf446c280590f8a) (w 0xb4c2a78e631866 0x121c25f849f0172 0x6ac06a85410cce 0xb4600c824301ce)) (q (w 0xcac0ec82c91a71 0x1da43b3874d0f1e 0xb4e6bb84ff0cae 0x23e44a481f71a1d) (w 0x2a1c0bd82d30a9a 0xb346c180a71afe 0xb446c784c9086a 0x39c0d580d5090e))) (q (q (w 0x143e680190486 0x1d8401c807e859b 0x1dec3c0870d0eda 0xe600c85530eee) (w 0xe4168c9490f99 0xffc2008375082a 0x6ac06a8487059a 0x128412180e7000a)) (q (w 0x19e45604039890e 0x1a5c179860081cf 0x1e3457d864b0d26 0x1d5439886df140e) (w 0x40434d4243880a 0x90c20884150b02 0x3542a185470172 0x121c25080190356)))) (q (q (q (w 0xb3605280bc8487 0x10143aa86f7140e 0x1c446c342d38032 0x360c37986031c9a) (w 0x6ea1d8c487017a 0xa3c1b381590462 0x5e41368e66882f 0x7a44df84170ffa)) (q (w 0xec471487bd1522 0x160434d813905ca 0x90c1698411082a 0x2dc24384a10032) (w 0x150c2a485470072 0x143e681ab01aa 0x105e57487ba8487 0x6ac06a85410f9e))) (q (q (w 0x1ad60a887c48b37 0x10d47318eb10991 0x166c3de46c187fe 0x19d47128e868b37) (w 0x12842cd854d0a9e 0x166e0d580d5090e 0x41668e843b0209 0x10d41d48ecd0aa5)) (q (w 0x1e543bb8243020a 0x35436f8b471d72 0x27dc0d58b2d0942 0x166c01c81831afe) (w 0x21bc00287cd090e 0x41606f82ac8073 0x1d6c121c17f1c71 0x132437286e30e3e))))) (q (q (q (q (w 0x6ec0e08eb100ba 0x90c0df459b8c06 0xc052805d0992 0x1b6c37486f5017a) (w 0x58c38587130eb6 0x50417783590b36 0x10542c0869b027e 0x151c7438d3d0822)) (q (w 0x6ac57a80d50a86 0x121c25080190072 0x23463288b48487 0x151c05c813f05e2) (w 0x6ac01c80d50a86 0x166e24384a10032 0x232374ce290761 0x1bae543829f0302))) (q (q (w 0xbbc0e081450d35 0x22cc3878b5107ae 0x151c6e587350eaa 0x1a6a1ebcaf50a86) (w 0x104420a858106aa 0x1324375832107ae 0x64121859b1b1e 0x121c2a385430942)) (q (w 0x90e01c81ab01aa 0x1a6c20a8e691d01 0x2ec17884a1169e 0x6ac06a84870172) (w 0x5fc0dd43d78072 0x1a6c177871f02c6 0x1df420a870d16a2 0x6bc2a98d770eee)))) (q (q (q (w 0x6457a824301aa 0x121c0d580390942 0x180c0b080bc8b37 0x8cc0dd41618006) (w 0x172c38a8729028a 0x132450386571c96 0x2f2405280a71b2a 0x166c1d8840109fe)) (q (w 0xf5c12180d5035e 0xe4250801915ea 0x6436084870356 0x6ac06a84870942) (w 0x132421a8d76835f 0x391414b81ba8763 0x13243858b51028a 0x346c21a86cf0dba))) (q (q (w 0x1a6c3bb864f0aa6 0xbc475c8b4f0d2e 0x121c05c80bb158a 0x90c01c81ab01aa) (w 0x2c342a94145835e 0x774391877b0ece 0x360c0538d7f02f6 0x363c264843502c2)) (q (w 0x1a6c20a8d7682c3 0x90c0b082ef169e 0x132421a86e915ea 0x51425080191b1e) (w 0x3542438039035e 0x3a1c25041458356 0x3542a7854d090e 0x6ac0a286751c4a)))))) (q (q (q (q (q (w 0x35424381451b9a 0x121c25180390356 0x5861908726828b 0x104405c8e690119) (w 0x4fc2c084a30942 0x3542a18547090e 0xe40d5814513a6 0x21041d18402811b)) (q (w 0x646c786e90992 0x2b9c24384a30942 0x274c2a48847107a 0x140d580d50072) (w 0x1dc2002c08d028a 0xcc2644039846a 0xe471c808d837e 0x1a6c0be81010b02))) (q (q (w 0x180c0ad85a91166 0x372c3af86d71c2e 0xe656285470a86 0x168c3018e890cad) (w 0x51627f8bc90b52 0x13240678eaf0f9d 0xe40a28d77086a 0x2ec05c81ab01aa)) (q (w 0x1284002892115e6 0x2a2201ccac5090e 0x19d45a3894904d6 0x121c2508ac50072) (w 0x2e400281ab01aa 0x5166fa82f48073 0x6be74d8d591165 0x51434d85a90bfa)))) (q (q (q (w 0x376c2cc86570cf2 0xc05280a70992 0x10143788741017a 0xe0c1bd83811b96) (w 0x121c2a385430942 0xe400281ab01aa 0x10d40d78dda83bb 0x17f43018dc90992)) (q (w 0x1a5c34d86790b52 0x2bcc0d580d5169e 0x121c25083831242 0x19e40a241af800a) (w 0x195c0538d82828b 0x2f242d485a30c06 0x514349423589fe 0x1bd42d285a90e7e))) (q (q (w 0x29475880bd0c06 0x8d46bb84350992 0xe40d580d5035e 0x12841c18af303ba) (w 0x195a0a2c005090e 0x1bdc2d180bd014e 0x51433a8b471292 0x35424384a10706)) (q (w 0x128c01c80050356 0x2941d84039890e 0x77636d8736828b 0x6fc10f8e3500b9) (w 0x1ca4001817f145a 0x2d4417780bd1c7e 0xe0c0d786e70de2 0x101439a892115ea))))) (q (q (q (q (w 0x150c250886f1b96 0x2bcc06a84870a8e 0x232121c1ab000a 0x1b6c5a8843502fa) (w 0x360c37786f50e62 0x2a244a4408d817a 0x23405381450cea 0x6bc1c182ef046a)) (q (w 0x121c43784a115ea 0x6ac0028af301aa 0x51601c808d8486 0x39140dd82190e45) (w 0x17f43018eab0dae 0x1a6c05c80bb0b52 0x2b1443789210942 0x14243814505e2))) (q (q (w 0xb2434c40398072 0x1d3403f832b0b46 0x376c72b84ff0a9a 0x35fc543817b0306) (w 0x24842518af30006 0x121c00280390942 0x1fe0d580d5086a 0xa7c0ad8ec1037d)) (q (w 0x604301803704ce 0x2f46c186f11a36 0xe0c6c784c900fe 0xe424384a30942) (w 0x3aac75b407f800a 0x168c2fe80e7028b 0x1b5c0a2417d8dae 0x192c1798698828b)))) (q (q (q (w 0x5f475685ad028a 0x2f243b541458c06 0x51436b8af30b52 0x128425180b90176) (w 0x14243807f1242 0x854167417d8072 0x1a6c08081030126 0x5ec0be8431087a)) (q (w 0x56c06a86d70e46 0x5142d485a501ce 0x248425180b90176 0x1fc24384a10356) (w 0x346a049c0050072 0x5142d4809312e2 0x248425080b90176 0xe4243807f0946))) (q (q (w 0x2cdc0a2407f800a 0x23405c80bb05e2 0x121c25189210942 0xe603f80050072) (w 0xe43de8b050f99 0x1fe24384a3016e 0xc0688e5f0361 0x38e410a8726811b)) (q (w 0x1324133829f02b6 0x346c0c086031c2e 0x1d7c04686d701a6 0x151c2a18dcb0e6a) (w 0x376c2a688e6811b 0x2e42648183086a 0x121c00180d11afe 0x51601c8e9c8127))))))) (q (q (q (q (q (q (w 0xa7c0ad83291b45 0x346c0c0860304ce 0x153c3b586d701a6 0x23404981450a9a) (w 0x248425083830702 0x354243807f0946 0x1fe01c80050356 0x1f3a049c0390f99)) (q (w 0xe43e685410cfe 0x5160d580d50a92 0x12841c183810119 0x1406a84871242) (w 0x1f3a046c1450356 0x24c04687c51d1a 0x93c31389f2828b 0x1f24569891d033e))) (q (q (w 0x1ea43018e1702b2 0x1edc05c8e3b0dae 0x199c3e287bb1416 0x1dac1c183510b42) (w 0x12841c0854f0e6a 0x2dc0a287cd0a9a 0x14243807f0946 0x6ac06a8039011a)) (q (w 0x2360a78c768073 0x24740f28c2115a5 0x1f3c53a834d068a 0xd4406a85410cce) (w 0x121c25180b70126 0x39ba049c1ab00fe 0x141c183811bbe 0x2a1c06a854f0a9a)))) (q (q (q (w 0x6ac03f80930646 0x1624384a10072 0x18ac4b940398f72 0x1fe19f86cb087e) (w 0x150400287bd0f9e 0x3561a582a68127 0xdbc1b582f904a1 0x1ef43e786b5067e)) (q (w 0x275c51f4145912e 0x5a4679417d84be 0x284c1728786835f 0x8d601983e28363) (w 0x6c60b681b1051d 0xdc41b5832f04a1 0x292412883348487 0x31c2121c24305fa))) (q (q (w 0xbe648e826b869a 0xd7c36b80d315d9 0x1c9a19ac321150e 0xcd41b7caf518ca) (w 0xdc62fe869a866b 0x1c9c16986570d02 0xc741aa818d0b96 0x9a45438d7f0642)) (q (w 0x1bc438c80bd0006 0x150c2a38dcb0e6a 0xba169c13f0032 0x8541ae43b180e2) (w 0x13221b7c36f06c2 0x2192169cd8f05a6 0xf5e712869b06aa 0x1eec19a813f05a5))))) (q (q (q (q (w 0x151c6e587350f9a 0x121c25080190a86 0x1f340d887c685a7 0x289a0d8c3730702) (w 0x6c4169826d1302 0x128405b8541000a 0xe4049886f090e 0x128420a83d68363)) (q (w 0x4fc6c783d7890e 0x10442c087cd0f76 0x128400c800505a6 0xb4e049886f090e) (w 0x1f3a21ec2b30071 0x6c6169843d0362 0x16c6c28e5b0f7d 0x1f241b7813b0f52))) (q (q (w 0x1a5c371864b0b9e 0x1f1417886cf0dba 0xa7a169cd8f01a6 0x1bbc01e86db0642) (w 0x1da22cdc0bd1b06 0xc842d185cb0e52 0x29c5438d7f0cae 0x1de43be83348b4b)) (q (w 0xbc46c7855307ae 0x10041ff80190d36 0xcd624384a1082a 0x10ec26480a505a5) (w 0x640498005086a 0xb4e43784870942 0x363c26485a50b35 0x2f245a78d9505e2)))) (q (q (q (w 0x1eec1698d7709fe 0x121c25080190362 0x1f3c0498af510de 0xa3433085ba85a7) (w 0x1a6c3ee816d05ca 0xe0420a83350fee 0x6c4049800505a6 0x12841b9886f016e)) (q (w 0x316a049c7cd090e 0x59412a828f0416 0x1f1c49087bf144e 0x33fc13687c50f9e) (w 0x2dc0d885410072 0x24c21e848710de 0x1f3c2a08b8c8127 0x33d451a40938126))) (q (q (w 0xdcc75441b190fa 0x1322169c16d0942 0xd346c643358756 0xcd606983348757) (w 0x333a1ebc2f91105 0x33c44944ff82da 0x166e04180968aa7 0x1696124825503c9)) (q (w 0x43c03a80eb03c9 0x371a2d6c303022a 0xd040f245cb82da 0x16640c54603868e) (w 0x19fe0b68ea88317 0x11541e983f30f7d 0x199c25f84f30af2 0xdcc1d18577093e)))))) (q (q (q (q (q (w 0x121c26284870942 0x89448e43d38126 0x11c46d986a70c92 0x15b40f644f38c16) (w 0x1694315864483db 0x1a9c20d8301123a 0x1a06341860b0d4a 0xe234cc93d0685)) (q (w 0x5161e98005028a 0x214c067889d0f75 0x24cc3db46c18126 0x1ba633b85048dcf) (w 0x1b06360843d0f75 0xfda375c5671719 0x1efc3d4847d00d6 0x1b741b78dd10276))) (q (q (w 0x2ec1b982f101fe 0xe425184a10af6 0x34424384c50746 0xf4c3e2885301a6) (w 0x24e04981450d82 0x1f1404986eb0f99 0x8c4462409387a6 0x5162b383d681ff)) (q (w 0x1f3a1b7c6150d55 0x9b467c40938126 0x185610c818c87a7 0x23e2360cd7f150e) (w 0x15f42bd86eb8202 0x21ec1b4457b8a92 0xa3c137816504a2 0x15ec3e683090512)))) (q (q (q (w 0x1405b87bd112e 0x121c25180930072 0x1f1435a817c8af7 0x15ee3de857b0072) (w 0x15ee2bd8005112d 0x235a082c1970209 0x2d2a379c91d0c06 0xf40c6c18d0e3a)) (q (w 0x367c14f85cd0436 0xc8c2a784870992 0x373a37ac0050126 0x86c0c6470186fa) (w 0x1afc6f684370b9a 0x131401d80050646 0x6360498853090e 0x33f44c08c450de5))) (q (q (w 0x29c39746f39a9e 0x2bd44a485a30cae 0x1cd433a80190eaa 0xe452f800c8e07) (w 0x10f43dd80df01b2 0x5c60947058f76 0x1f242cc85af0b56 0x1424387030f8e)) (q (w 0x19d4712854f0a9a 0x24c2bd8b470e2a 0xe421e83d319fe 0x1c0e3dd870510de) (w 0xf4c3818a070f91 0xe438287bb087a 0x3640064703890e 0x9b437987cc8e0b))))) (q (q (q (q (w 0x1c0c3dd843d0de7 0x2c7c0c547038072 0x2d1c38e87c70f92 0x33fc2618093000a) (w 0x10f438180cf07a6 0x10f437980390f76 0x39f2002c0390f76 0x2a1c5a386df090e)) (q (w 0x1437a80d30646 0x62e43780930af6 0x10141c0867f0f8d 0x12841b980190dbe) (w 0x153c2a68039090e 0x24c0698323150e 0x15ec37a818b0f9a 0x21ba002c86f000a))) (q (q (w 0x16002818b816e 0x19d442883251235 0x121c262803b162e 0x187a049c09310a6) (w 0x294049467f843e 0x24e4298487094a 0x121c25280b70de5 0x24c01c87bb087a)) (q (w 0x131201cc57b000a 0xe44298487074a 0x140c6886f000a 0x387c52640058af6) (w 0x24e23485908073 0x636301895703c9 0xdb21d2cacb06b5 0x5440be443d976e)))) (q (q (q (w 0x143e5417d857a 0x1bd60fb81dc8af7 0x24744d64703843e 0x1e408547078512) (w 0x1c460b4898880f3 0x25aa38bc6270bb9 0x64c0e9471d8282 0xbc434d47258492)) (q (w 0x1cbe2b280928e5b 0x191239bc9211031 0x1a8c12487398c5a 0x15b4206473f923a) (w 0x1d5e20983de8e9b 0x4d23adc05f1565 0x107c1cd47678446 0xbe617c828e8ed7))) (q (q (w 0x16e23b6c5411091 0xf46f1476f9a66 0x16e40158d328eef 0x9bc45347798b76) (w 0x1d6a3bdc289051e 0xebc265475b84a6 0xdc617783708f03 0x32b231ac6350d99)) (q (w 0x2e7c52c47838a5a 0x1cfe234873e8f0b 0x1e1e31582491429 0x1e3e303838b0b7d) (w 0x1a9a3d7c3450b49 0xfaa3fec3691626 0xc941d2483d8b3a 0x210630c85e0874b)))))))))) (q (q (q (w 0x1dda432c14108c1 0x1324429829d086a 0x27640064777890e 0x22761728a7a911b) (w 0x255a453c2191571 0xd1c15748b5868a 0x239e2388648918b 0x246e02883a307ed)) (q (w 0x4324abc5671959 0x20f43e7410d81da 0x1c646e5483d8f8e 0x21061d1884092d7) (w 0x7924c4c085013d 0x5824d6c6ad0c1a 0x19644be4161863a 0x1c5c0f249d3984e))) (q (w 0x27de22f83e293e7 0x19a2505c4f10cd1 0x34c7244a279102 0x794319840c94bf) (w 0x14f7 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,66527433515093),(14,515044718053547161499015979150),(28,14905541237436853002284),(35,1035941177416278159),(39,7305658333200229924999),(60,56825896815999337094086789),(63,140202632290344),(70,123709958094993),(72,441397847418920998),(73,1013431976714690720),(90,136903627808969),(96,117110270566547),(102,116558702747783),(106,1148519072331612326),(115,563003834994483255),(119,9224371956933029240979),(127,105015239254048),(130,855785096552456327),(132,547235391754325861582085693575),(134,8117553768722064375948),(146,8228238735114278961292),(155,1121527164602957921),(162,140204712927452),(175,1315075283132653589),(176,1819489987813892140),(190,15101075625),(196,468430991934283783),(197,9999933525),(198,67102135280663800793243798),(215,125907236135081),(216,906210194384796718875747663942),(228,139103523479709),(232,8523224525001905701000),(238,2361457992901016780828),(240,1026924081684349096),(244,12953526326),(246,17114587340),(249,1148557008570138820),(256,9335079428127295078560),(282,3837283095438648598535),(286,1825617434191872281639170223775790),(289,9334921797192467685536),(296,106115355779241),(299,106115355779217),(309,17114579119),(316,69822679752751),(329,38388006895679902000422967),(348,16912433260),(353,109960826789897),(358,1243008891860721668),(359,563009331210412070),(360,16912474220),(361,1139536611148210258),(367,124258908332187),(368,292766963879641105),(379,4575067281746162974748),(380,9408979010355736117396),(381,106115557081245),(385,139100905914525),(389,1148539963723727005),(406,4648863265240792809516),(409,140200686117036),(410,391858252457369607),(417,140200551833772),(420,9298023808193663434908),(423,628940642424331266672850813070),(439,9335178522163913654445),(440,68726255263789),(443,4612154448320548937801),(452,7969930299079226695815),(466,572024227247915055),(469,1148555359436914863),(472,59243416400319521383055493),(480,8191327264457543311495),(489,1040432681274646678),(491,140204712902876),(501,140204444541154),(502,1071986468250525893),(508,7711207437308577259537),(509,75264155684704446714396840),(513,140203236565190),(514,224306412503116),(523,140202632290358),(526,15973589168),(540,38387453479846891496267846),(542,869299194305134752),(543,106115624304680),(544,27203708975702418741567492),(546,75264155698166861782589502),(547,1144044063160664238),(571,123709689569425),(614,97311141625888),(615,2039991),(616,8302025743298780012704),(633,139104999809225),(639,127008962543785),(641,8523368657784919367830),(648,118207634522244),(656,16980336797),(666,139103053660317),(669,1135030266232471708),(671,4021840609816753848364),(681,1148519072331612183),(701,136346421878869),(714,1013427027637182621),(717,6494042131851214160008),(722,12483698857),(726,76472675441732034132869265),(740,4095641109555126394930),(741,125906699346089),(747,125909249663172),(769,12819292332),(778,10847144917140509089798),(794,9408965499558397722799),(797,140204712665272),(831,1648378493358686271),(832,140204712763561),(840,37783470230429187420225597),(844,1148548760823390391),(858,12953329760),(864,88859811269309687924940806),(871,213856219611140),(872,4827785482278566801817606686490711),(873,216055242866692),(874,243207025469734916),(875,218254266122244),(876,5704671252),(877,213858904293420),(878,222652312633348),(879,224851335888900),(880,945840594210685075),(883,10000318492),(884,563001636575395866),(885,572025874367619093),(886,391858252256043027),(888,3252501),(889,828762948092723324),(890,4021678471983831302172),(891,3350805),(892,3186967),(894,3252503),(895,3350807),(896,27203967239142594794635270),(897,33551713172779043142451228),(898,100615448477828),(899,58035486826498557083877524),(900,3318049),(902,3219749),(903,3252517),(904,1139536614974136489),(906,3350821),(907,127008761045158),(908,3252519),(910,53331213426705),(911,216057927548972),(912,1787960941527588882),(913,217707194990636),(914,828758550046113927),(915,222105241501740),(916,224854020571180),(917,167679415926828),(918,68726725025821),(919,123709823770784),(920,213861052039244),(921,216060075294796),(922,222657145061452),(923,9150485846462888058962),(924,1062963875161702575),(926,140204712845505),(927,9335065932723119431849),(928,3350845),(929,3187007),(934,140202699505868),(935,1139531116745236680),(937,3219781),(938,30226466255621554296102916),(939,4021858624766025973828),(941,6383334645811997974663),(943,3252551),(944,3285319),(945,3318087),(947,8191151602079091572878),(948,224307217989731),(949,995412079304810628),(950,1004359347591594057),(951,69219342056131922356371588),(952,3320778767723590647824),(953,3318097),(954,123709689569486),(955,2069021206831636285093404989341700),(956,8449626715836416032917),(957,846777896693735572),(958,3318111),(959,9408979012007151444116),(960,463922444504784918),(961,1139534415682797725),(962,17114579116),(963,1148541613527916713),(964,140202833862860),(965,1026930674324283433),(967,125907840344228),(972,8412544057810802081929),(974,571996610354761197641585180806),(975,130857253478605),(976,9408969986663806894228),(977,101166076821651),(978,9408668240540568223894),(979,2109620692289712716710386317246500),(981,8154420226473410658320),(983,140200551784617),(985,68725181653069),(1012,8117324066447155822632),(1022,9335178507319365796016),(1054,136904700837988),(1056,127004733988935),(1060,463922444504809545),(1061,140204511649982),(1062,101166680875141),(1063,104465954168982),(1064,69827377741886),(1065,51682885672982),(1066,8255086660),(1067,68726725189700),(1068,69825297276990),(1069,9408812373322977894601),(1070,3837386676579804168214),(1071,463922444504735766),(1072,140203706269907),(1073,140203572125872),(1074,831925025839625061987854589985),(1075,15101321420),(1076,1130524467246309524),(1077,9335115471769868869780),(1078,1148557009039925461),(1079,5839167508),(1080,846764701413171340),(1081,1013428127551529110),(1082,7969952822025367224453),(1083,972894631594893445),(1084,1035932930072174726),(1085,12953575596),(1086,495453140528439366),(1087,119305065365576),(1088,119305065463880),(1089,140204712886460),(1090,51682885673030),(1091,9408695258289840373902),(1092,140204712960220),(1093,192970331111500),(1094,7342632904285098229892),(1095,140200551858348),(1096,468429892288585764),(1097,1148519072331612310),(1098,968384434159108228),(1099,12415664168),(1100,9335025395928628043977),(1101,140204713017532),(1102,7121271971551084273725),(1103,999917878962102407),(1104,572024229194113079),(1105,8412724170455587283040),(1106,140203236507820),(1107,4648867771589668995111),(1108,387322213545590788),(1109,8117540287063462060180),(1110,106115489931424),(1111,139103590645948),(1112,139104060145843),(1113,3320765255823988736044),(1114,9408839379524223475862),(1115,7932928714643804070023),(1116,103366442328211),(1117,117110606332051),(1118,117107988676740),(1119,139104999932097),(1120,1013430876867567764),(1121,2990417),(1122,824256600089084054),(1123,121510330744989),(1124,972890232944377992),(1125,105015844151461),(1126,139102986543292),(1127,139101979811997),(1128,140203706155153),(1129,7969952819276588228755),(1130,1139511873076699284),(1131,7010591510958125162646),(1132,2039977),(1133,69825498669118),(1134,139104194699472),(1135,63777626210742464689619076),(1136,1139534415481462938),(1137,9335065933273479381197),(1138,9999917124),(1139,129756131041456),(1140,1144045712428294318),(1141,130855844028613),(1142,139102180974761),(1143,869295894495019144),(1144,1004420927826411592),(1145,14295408774),(1146,1017935026519163058),(1147,7969952819276588228756),(1148,8523849788),(1149,16711622710),(1150,16845348924),(1151,571992890495336480),(1152,571992890495352870),(1153,1031448573777617060),(1154,1017933926403367090),(1155,16711852233),(1156,105007051849766),(1157,572010484829143110),(1158,4095636601008770613294),(1159,743151116342337574),(1160,887266306565939270),(1161,572008834085085206),(1162,38387195238940657437827113),(1163,1639370194458026028),(1164,140204713033950),(1165,936859236565573641),(1166,16980091054),(1167,101167352021140),(1168,55531042127945),(1169,139102919516317),(1170,1139536614974398660),(1171,139104127500494),(1172,1139536614974398628),(1173,15905824890),(1174,486445941139349572),(1175,15905841277),(1176,101167351906452),(1177,10537312390),(1178,1126024165750956215),(1179,1062975421308117074),(1180,130855843389565),(1181,1071976571437711533),(1182,15973613741),(1183,139105067180238),(1184,1135037963283595468),(1185,833265998501306502),(1186,140204578291884),(1187,14026547232),(1188,8523849836),(1189,1031448570488660090),(1190,55531042054164),(1191,869298093920936096),(1192,14429986999),(1193,1135037963283333292),(1194,1031448570488660053),(1195,1148541614803320989),(1196,3837377677628094857224),(1197,83017289097254),(1198,1017933926738911410),(1199,68727664648261),(1200,103366442541220),(1201,1040433780048076967),(1202,1026930671908069381),(1203,1031425482019938461),(1204,136901479923860),(1205,1328615222764298316),(1206,4058752127206357917734),(1207,68726725189652),(1208,8389492787),(1209,12953559214),(1210,12685000861),(1211,8389287996),(1212,68725181546556),(1213,1148538865957093533),(1214,139103590695076),(1215,900812295524917382),(1216,101167016550548),(1217,71333560125763489279221905),(1218,136901815623844),(1219,136901949841558),(1220,7674777876553801015432),(1221,69825297104947),(1222,140203706245310),(1223,14966071328),(1224,13221142610),(1225,140204713033918),(1226,105007051751446),(1227,47834460635158),(1228,1031448573777313925),(1229,69825498636320),(1230,62870636653085369849487502),(1231,7674624745369370738828),(1232,130857723101233),(1233,1126024165952250003),(1234,140203706269883),(1235,8117553784115428565140),(1236,1013431976379195542),(1237,4649007398023202455628),(1238,1139531664621781166),(1239,15905824828),(1240,972895731307806868),(1241,140204511707361),(1242,1126024166086426771),(1243,136903627808952),(1244,8523404687681584226503),(1245,4058752127208035762198),(1246,136904298913976),(1247,140200686059680),(1248,7674638264415596716168),(1249,136904298897592),(1250,106115691372716),(1251,66497856833787026402869393),(1252,8302007728900404797638),(1253,1013430327178879174),(1254,972895730301067411),(1255,3837377677628094578708),(1256,968374535333134468),(1257,139103590645924),(1258,12953510048),(1259,106115221528736),(1260,896317493198864519),(1261,38387490413869084560539692),(1262,31435871762645741338026025),(1263,136904298799288),(1264,1071983720276615343),(1265,12953559217),(1266,9335065929974206242976),(1267,106115490054304),(1268,1013431976446255264),(1269,1013428677844271264),(1270,1013428677844263072),(1271,8302021240249377882269),(1272,828762948695810071),(1273,1040455771220181158),(1274,8523251547150365376687),(1275,3837359656632313847816),(1276,9224227824150620029085),(1277,9408708773487305965734),(1278,103366442164357),(1279,8117414171977224265876),(1280,1035937873579024425),(1281,819750800968704151),(1282,139105000005820),(1283,463918595878494230),(1284,127008760733831),(1285,1121519466880598216),(1286,140203706310846),(1287,124807187726500),(1288,140204511650014),(1289,124806919127188),(1290,130856984846512),(1291,9408852906269715513494),(1292,3837283095438514528273),(1293,8523224525002509566087),(1294,1130533264211607716),(1295,4058752127208035786790),(1296,8191210148874247389329),(1297,7674638256168252801159),(1298,1031425481684189317),(1299,136897251508296),(1300,101167352111254),(1301,9335183005970855198870),(1302,495453140528439334),(1303,9408852906269715611798),(1304,1017928977191755954),(1305,66497856797758229383905413),(1306,544992186539229222),(1307,463926292795432998),(1308,140200686051478),(1309,140203236270257),(1310,6494006103054195196039),(1311,1013416031379914924),(1312,463918596079820822),(1313,136901949841543),(1314,9335065929974743187604),(1315,125909249663177),(1316,139101174472878),(1317,130857387729094),(1318,69827377872958),(1319,9297978754048064987190),(1320,140202632265900),(1321,9298194926832661831741),(1322,1148539959025000470),(1323,9335115476717939490980),(1324,140202632134828),(1325,125355601207437),(1326,959367337890619525),(1327,463918595878346759),(1328,1013431976714764495),(1329,1148541614803321039),(1330,4361173682034490242070852326752391),(1331,131400163344446),(1332,9261305965378909757502),(1333,103366442500229),(1334,563009334029361188),(1335,3136320334185749331972),(1336,6936804491227610914884),(1337,968389381894357087),(1338,140204712902846),(1339,9335079442970970620072),(1340,752158315597078564),(1341,8818584118607547416748),(1342,1130522268155822230),(1343,495452590638030889),(1344,140199410892957),(1345,968371786755506323),(1346,14429692051),(1347,47832917008403),(1349,69825498669088),(1351,140204712845502),(1352,106115690905654),(1353,45633893752854),(1354,139102986404027),(1355,1026918033095172228),(1356,887303695062114436),(1357,1026932878649893029),(1358,1067478469435760805),(1359,3837386691973973729321),(1360,3837386693623241170985),(1361,990910679573217437),(1362,1139529467276443805),(1363,990910679573217413),(1364,122609976590540),(1365,247725470047715335),(1366,62871559003799854209179781),(1367,7674750854956036792455),(1368,1148524020469465248),(1370,106115624263830),(1371,4648867771589467684908),(1372,4648867771589669011500),(1373,564567156693471051244406833309),(1374,990910129817329812),(1375,990910129817329821),(1377,8389099579),(1378,8389091357),(1379,14429642884),(1380,118209782145156),(1381,69827176046639),(1382,76473265890680174606803006),(1383,129756332163183),(1384,8707800048278948495422),(1385,9150449855053761380500),(1386,1148524020469465245),(1387,4575283472122610548780),(1388,4575283472122811891756),(1389,2361444477154332344336),(1390,69822948237350),(1391,1040453574143418569),(1392,13429792690594187280428),(1393,117110941868189),(1394,999917329072070806),(1396,140202632290487),(1397,3837386676580274069545),(1398,30239858483222),(1399,247725470584791078),(1400,8389009453),(1401,563007134804648013),(1402,8389140539),(1403,140200686092433),(1404,1004420927289540672),(1405,468430992672219143),(1406,572025878461669447),(1408,486445941273698340),(1409,3837386691975785865248),(1412,140203236393136),(1413,486445941273698372),(1415,139101174423716),(1416,968378385771675814),(1418,1139531664621600916),(1419,69825297129531),(1420,140203236507838),(1421,1071983720075550921),(1422,1148544913740849353),(1424,990910129817288852),(1425,905332389907144840),(1426,4612154448318535409705),(1427,572024229395554336),(1428,572025876515348512),(1429,108312969494662),(1431,1148555359436914878),(1432,1040449725718405270),(1433,990910129817288861),(1434,468429892288651341),(1436,572024229395554366),(1437,69826370846779),(1438,623989487689483388551901184148),(1439,140204712927439),(1440,17114833069),(1441,932341890627543180),(1442,127008023109777),(1444,4021840617514677665836),(1446,1139521219596877969),(1447,8389353532),(1448,1819489987478298665),(1449,571992890025566240),(1450,127008761110703),(1451,140204712886429),(1452,106115490046128),(1453,68726255362108),(1454,9408879931166014644374),(1455,53331481927712),(1456,12684615805),(1457,614085967522769794793001779350),(1458,292764215503298592),(1459,562985691509088288),(1460,1148548762098712766),(1461,7969961829224622252167),(1462,314465183056012789434441646124),(1463,6107603012),(1464,9335115471767049961629),(1465,140202632290476),(1466,468430992873914404),(1467,68727664681037),(1468,106115624304785),(1469,463926292258414633),(1470,140203236368577),(1471,1139537714083315900),(1472,14631444681),(1473,68916741670855888258367620),(1474,1026939476592099475),(1475,76170591772475986719899784),(1476,139103590383803),(1477,563017030677864517),(1478,17114833118),(1479,572025878461554743),(1480,127006881996969),(1481,1067410293070143556),(1482,139104999653550),(1483,140203236565158),(1484,1148554809681100897),(1485,138004683088070),(1486,1148548762367148230),(1488,140202632257693),(1489,68727664549917),(1490,1824027674583752780),(1491,1783495277937418316),(1492,572024777003687974),(1493,436900846203641888),(1494,69827377504285),(1495,16980222109),(1496,1148536114828992690),(1497,9408965499558397796542),(1498,53331481591825),(1499,12953534641),(1500,12953043068),(1501,999917328869679127),(1502,6788964826259919642692),(1503,981902929958609095),(1504,564557483995452875874678030484),(1505,7674633752568625479820),(1506,562985691710226461),(1507,118211795820677),(1508,8389492827),(1509,972895731106570441),(1510,8523413684433464918150),(1511,972891882211819653),(1512,68916741666351189388239046),(1513,972894631594852499),(1514,3837386668332997222436),(1515,67103352950434537419497510),(1516,8523395679932774531204),(1517,69827377872990),(1518,140202162454711),(1519,1148556458747240655),(1520,66498484090639526938181777),(1521,140204712829133),(1522,936844940499099788),(1523,17114808495),(1524,959367887646474397),(1525,6493974569610130817159),(1526,116011094540436),(1527,8412665660498299224205),(1528,8154420255614764990628),(1529,3837359659931050475552),(1530,562985690770808864),(1531,490950090522533970),(1532,31435871794158843363450912),(1533,3837386682078973206596),(1534,12027664488512367419431),(1535,32946918275626545650696196),(1536,269901154846019095143719149629),(1537,490950090522583125),(1538,68726255427661),(1539,463901001544548359),(1540,468430992672694351),(1541,1765480330611507246),(1542,7674638256168252850309),(1543,1148547662855405744),(1544,1148538315999994054),(1546,631416522428858307262317821990),(1547,1076486768202145926),(1548,557139516457718221803860828308),(1549,53332622712861),(1550,8302034751047723458720),(1551,1013428677307343008),(1553,75566202636138020875944082),(1554,9335065929974743072916),(1555,139105000005852),(1556,12684599418),(1557,1067410293070250052),(1558,139102986404013),(1559,1076477972109123718),(1560,1035937876733272169),(1561,30225949719762040749342724),(1562,8412544057810802081924),(1563,62870636653085369849487496),(1564,15369781421),(1565,129757876101284),(1566,10219933115482406223945),(1567,129757876101316),(1568,6457112614906776092808),(1569,100615448576132),(1570,12282159236),(1571,972895731307823254),(1572,752157769398411337),(1573,69520245219352135872135336),(1574,1121527164602982497),(1575,4575283472122610548773),(1576,3837377684775725768740),(1577,8449622216635707965641),(1578,557139516457718228401601708180),(1579,1035925232349929606),(1580,1139540463198052540),(1581,129757473218736),(1583,1031425481684263045),(1584,7969961830873688367239),(1585,53332421566496),(1586,68723839180832),(1587,1013431976379097248),(1588,52232909922324),(1589,1126026915805282482),(1590,66498779337639293067886726),(1591,572010484829003805),(1592,140202632265903),(1593,1013431976714756297),(1594,8117540287063193264261),(1595,1013431976714305681),(1596,1071983720075485385),(1597,1148544913740783817),(1598,1148548761964372158),(1599,140202833731774),(1600,139103590588573),(1601,8449581680390569533588),(1602,8523409190731657060485),(1603,140203706294462),(1604,17114456254),(1605,9335178530960543547549),(1606,1148557008569901229),(1607,17114833071),(1608,571992890830938160),(1609,972895731106570390),(1610,571992890830938144),(1611,972894631594926228),(1612,14462468055461750177808),(1613,292768063391268881),(1614,1076417492459208774),(1615,1148541614534819985),(1616,9408852906269715611783),(1617,999917878962176135),(1618,999917878962151559),(1619,1040453574143393927),(1620,16711950551),(1621,1013430876934611104),(1623,9335178530961617600697),(1624,1139541011276013700),(1625,4686035998007800373303),(1626,1139528917520589001),(1627,8191322758109539254407),(1628,14026547294),(1629,1130525566757953671),(1630,123709488177287),(1631,68010268698602297154412704),(1632,1148541614467653792),(1633,139103590645953),(1634,139101174309024),(1635,129756332171439),(1636,9408852908468806017232),(1637,292766964349378577),(1638,1071986467646464175),(1640,8302025743848535875744),(1641,139104060408019),(1642,1071983719337238694),(1643,8302034751047790600349),(1644,999919528296767623),(1645,9335083949869669654692),(1646,1787976332609732614),(1647,7563957791726800871560),(1648,2040001),(1649,140204712960157),(1650,140201625723056),(1651,2597141),(1652,129756265054383),(1653,436884902144081949),(1654,140201692881072),(1655,569519521424225367597751271558),(1656,999919528296767638),(1659,1139534415213011140),(1660,8523224525002509721750),(1661,125909249400996),(1662,103366375317652),(1663,125906363687060),(1664,71637267500358471861739718),(1665,140199612096657),(1666,103366643876004),(1667,125907034923177),(1668,1040432680737775752),(1669,72241804197143180798927044),(1670,140203236311206),(1671,38386715538020300621275180),(1672,16711950549),(1673,981889732597473426),(1674,1148557009173799084),(1675,1139548159443722414),(1676,68723503636517),(1678,4058752127206894788649),(1679,572010484829167638),(1680,828762948495523990),(1681,1148544913942175945),(1682,140204712763580),(1683,116010826104980),(1684,139103590695085),(1685,140204712976574),(1686,1071983720276877513),(1687,4021858626415561875526),(1688,828759100070633638),(1690,77077802650529023699435670),(1691,572025879535558743),(1693,6788964835605768478793),(1695,14966595681),(1696,16711950537),(1697,8449599694789079015572),(1698,1013430876733251744),(1699,954875284611965093),(1700,139103322087600),(1702,1139534415213011092),(1703,100616656552069),(1704,544996034964398118),(1705,544994935452770340),(1706,463926291520102436),(1707,1035953266741813289),(1709,55531176370249),(1710,16711606441),(1711,139102180974737),(1712,139101979844796),(1713,3800484190580187258921),(1714,16711876791),(1715,995412079304810661),(1716,33539064520742),(1717,3837386668333064380454),(1718,4058752127208774099017),(1719,4058752127208975425609),(1720,16980345005),(1721,139103322218702),(1722,1013431976714739913),(1724,8117526774615044055174),(1725,999919528229519510),(1727,47832447107091),(1728,563017029335531597),(1729,126112335646474244),(1732,1747451633954234372),(1733,53331213131793),(1735,3209981182199673823236),(1736,9408852905719624155286),(1737,1013431975707672733),(1738,68727664549933),(1739,10256777048639016419346),(1740,999917878961578119),(1741,8523409192380991725769),(1742,8302034716959037333646),(1745,38386900045993434027507756),(1746,4464566973385440542788),(1747,1022438075987951764),(1748,119311306784854),(1749,8486529194685113376822),(1750,136903760986196),(1752,572017632325853246),(1755,14905261978522136944672),(1756,846777896022384774),(1757,4058752127205888016406),(1758,999917878961954963),(1759,139103590547632),(1760,76473265962750964663812252),(1761,8781690619463803961513),(1762,572004986935435337),(1764,126113435359428612),(1769,990909030104334469),(1770,572025878663061566),(1771,963883583378350217),(1772,130857387704455),(1773,30830929165428868883472390),(1774,3837386668332997222408),(1776,27204041026120537960800260),(1778,4095636594410358423596),(1779,954875284611965077),(1780,423386199232012307),(1781,628940642682630724100044357767),(1782,572008833883758630),(1783,9335065929974877429893),(1784,104465954168998),(1785,38387232159450402621153321),(1786,468429893160902701),(1787,4685936917166730846270),(1788,38387232159441056772317225),(1789,309512213530320782689804173358),(1790,140204511600823),(1791,1004372540053184550),(1792,69827377856572),(1793,572017632124346423),(1794,69825498636368),(1795,5839167556),(1796,3837377684774920200197),(1797,88255422209552704338198532),(1798,572024229798355023),(1799,55531444805705),(1800,572013783632502857),(1801,3837377666631099293704),(1802,3837377684775725506565),(1803,4464575992130506661895),(1804,1842033274382549031),(1805,143617668984422448746939432964),(1806,104465886945430),(1807,1819524072808636460),(1808,4685972948712528855103),(1809,982955826473883111824445194263),(1810,563017029469773901),(1811,554003234286264358),(1813,240189082819664412155060797484),(1814,14647106637931078631428),(1815,468430992672546863),(1816,1148555359436857534),(1817,563003284097843229),(1818,436884902143926289),(1819,8191322758105713942663),(1822,139103590645886),(1824,140204712927415),(1825,468412297619251205),(1826,292768063861006357),(1831,69521425837986203972141206),(1832,572025877991931983),(1833,140203236532407),(1836,140203236393105),(1838,563017030409134125),(1840,123710025187532),(1842,123709890871453),(1845,15101280465),(1848,117270416639039205540323372),(1849,68726725025851),(1851,572024230267854903),(1852,1139536614571098140),(1858,30225949715258441121996806),(1861,139103590645956),(1863,140204712976559),(1864,1013428676904665284),(1865,1819484489450373164),(1866,77077211823232327721869353),(1868,1013431976714674336),(1870,8456732736),(1871,1040455772025577607),(1873,468400752277233669),(1874,1783457341564592145),(1875,9335079443514820132892),(1876,139103590449316),(1881,319785261900931076),(1882,16949482578549265417196542980394205190),(1886,68724644683836),(1887,2535548814157015136179504292085764),(1891,906210193720700407676339077161),(1896,140204511576236)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2754684,get4 s2754684 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2754684 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2a2622584430b21 0x2862546c6591409 0x32341994ab388be 0x1b1c2288a748667) (w 0x33843de4ac18d06 0x2bfe6178bcc95cf 0xdb2582c2590c91 0x18942f04b0790f6)) (q (w 0x2c4e3128646961b 0x1f2a2bdcae70af5 0x5d42dd4b1f95ce 0x35841cd4b2d8722) (w 0x10325a3c175166f 0x14b43f14b4b8c4a 0x2e7e75385f30fa2 0xe2c20684650c91))) (q (q (w 0x304e2db8685176e 0x20d63f185f31069 0x28145c486591825 0x18c42ee4c138c0a) (w 0x30be2f987c69843 0x31763df87b91826 0x15ea646c4371d69 0x31761848b1f18ba)) (q (w 0x10343438519117d 0x23b4312862703ca 0x1f1423d8d49142a 0x22b409c87bf1336) (w 0x1f241848c5d04be 0x2d1a456c68f1d3a 0x18142dc85b70612 0x2d1e61887e50b3a)))) (q (q (q (w 0x18140b78b370b6d 0x127c3e3859d12fa 0x17dc2f88b470f92 0x1f1a0b7c49f07a2) (w 0x292431386410c0a 0x2d1c0b787c904be 0x22b41e885f70be2 0x5be58f857b093e)) (q (w 0x17943df8c130f8d 0xc240b78b1f000a 0x281432c89368af7 0x17ac00248ad8c0a) (w 0x5be0b7857b163e 0x10f22bdc47b1b7d 0x189c50a4b1f90f6 0x2d1e5c48bb6966f))) (q (q (w 0x2c320b7c16f0f79 0x258c6104b0d8776 0xe2c4924c2183ca 0x2c4e2328b12924b) (w 0x26b262ec62703c9 0x1aa432c868716aa 0x32b61a281e4935b 0x333e30681fd0c81)) (q (w 0x31e24e0c24f1381 0x8843204c798c4a 0x2c062f48b0099e7 0x345267ac8fb0cd5) (w 0xc0c18b8d158c56 0xc5e316863e8607 0x172679c22b19e5 0xc5c206405d8282))))) (q (q (q (q (w 0x21060bc88409a37 0x792447c345111d 0x19643438d3396aa 0x16e46b08d469a73) (w 0x181450286590b6e 0x351e30181349a7b 0x15fa6a4c5650b15 0x67c462445988b2)) (q (w 0x2cc289849c9a97 0x9cc49a82e30167 0x144e02a81be84e7 0x366a49ac0271531) (w 0x15a46bd4a9989c6 0x29761368a5c9ab3 0xf4a6bbc4dd1bdd 0x15cc5c643d38566))) (q (q (w 0x35ee2f68ddc971b 0x6ea121c2b70485 0xacc37942b78be6 0x35ae0c38d6a8de7) (w 0x1b02185c33f0615 0xc9c59d46c18006 0x361618a88b89afb 0x10841ce83ef0e49)) (q (w 0x5dc13781e5096e 0x16d46368007040e 0x197435586630976 0x32414785330512) (w 0x32040e443ef862a 0x16d62f38d6e8393 0x1d6a392c0371d09 0xd145ca475b828e)))) (q (q (q (w 0x32063028cae98db 0x1a14657c38b0819 0x18146408c79187e 0x162a6b7c59d0cd6) (w 0x6fa6c3c55b0a32 0x12fc5054d8d847e 0x366e32e82ae9417 0x18a467287af0d95)) (q (w 0x367e32c86aa8f5f 0x28140f286591a51 0x18fc112891d1712 0x180c510818c9b43) (w 0x3a3c6368d2a9443 0x3b40984daf8d06 0x2c4c11081a29b67 0x36842bd4db5961a))) (q (q (w 0x36fe09f87b69b43 0x371e0038db50819 0x2c346da804107ed 0x11946e383a11372) (w 0xe846aa87c88743 0x360c206838302ba 0x127c07c8baf0a42 0x1eda1d0c7c70f72)) (q (w 0x34c05283a118de 0x1f221d0c16f1a3e 0x1f3c1d08d6f122a 0x1f140b788fb0f72) (w 0x26e609f8c948743 0x19aa64ac7cf0f6e 0xe8643784cf0742 0x347e1c1815d1aa9)))))) (q (q (q (q (q (w 0x282a1d0c3a10cd1 0xe863e583a1093e 0x282e5a08c8f1501 0x24742b685391105) (w 0x2d0434184f31da2 0x282e24f8a0b191e 0x1f1c6b7cd5b0f7d 0x18ac1f64a0b9416)) (q (w 0x19a45ca85bf09e2 0x2814335830104fe 0x282c341849f0c0a 0xe863e583a1097e) (w 0xfb62ba834d0c69 0x14e411185070d95 0x309c30284f30c82 0x281448e862b19c6))) (q (q (w 0x24843e344f38d06 0x1f1c6ad8a268a0f 0x164231ac3a10aee 0x35043df4a0b8296) (w 0x14a42c38d1a944f 0x19643348c270a32 0x19ac48e827f0b72 0x289c1e886051a7a)) (q (w 0xe8631a83a1093e 0x18d668b82230c8d 0x1f2a1a7c767069d 0xe863e588d90742) (w 0x323b3c91d0ef5 0x352c0d081e502e2 0x3a40758117055e 0x9b408981150232)))) (q (q (q (w 0x3acc263477b94b6 0x12842a4890b0032 0x121c3bd8b9f0946 0x3e41d08291000a) (w 0x1e2c3ef477b862a 0xc543bd8ad28fbf 0xe84333816f06a2 0x18142ce89368ef7)) (q (w 0x1dee243877b126f 0x355c3f285e50fcd 0x1f8c2f688368fcf 0x296e2f687c8944f) (w 0x143bd8b9f8f72 0x17cc3eb477b8742 0x1441a8c6f0fa2 0x1f442f687d8906b))) (q (q (w 0x20d449b8a2718de 0xd4416284870ef6 0xe84002866702de 0x30c427987e68ef7) (w 0x1f465a083431a56 0x1dea3f3cc2f0f71 0x143e887cf0316 0x199c0b78351058a)) (q (w 0x1f923bdc49f0742 0x1f463c587df0be2 0x1f7e1d087e70009 0x16746948d391901) (w 0x1fac2f688428fcb 0x30c423d8da0906b 0x143ef86050fca 0x199c0b78351058a))))) (q (q (q (q (w 0x1afa3bdc77b0742 0x15244858ded1082 0x21066c3840c8fcb 0xe6a5a0cc790819) (w 0x18fa1f3c3e70832 0x281423d891d0c56 0x13ce302868309e6 0x1afc2508c8d10dd)) (q (w 0x1fe419180d111b6 0x1524263890b0076 0x3342637c48702de 0xc8c3f24c8d88c6) (w 0x16dc1b98e068fcb 0x33463ef86050b3a 0x29401d84111865 0x150426384c50af2))) (q (q (w 0x128400c837303e6 0x289c41a83d10946 0x142438cd11862 0x346e3ef85a10742) (w 0x33c3bd818b1261 0x33445138549098e 0xe842438d1b000a 0x170c70187dc8317)) (q (w 0x242c0c58c6f0bda 0x346c6688a270a92 0xe840b78005090e 0x11ec663857a8317) (w 0x22b449b891d1862 0x121c3ef86050316 0x30820c5c3a1000a 0x218a3bdc5a51276)))) (q (q (q (w 0xd142d281e50c1a 0x62c3e78d2b191e 0x3d607a85148fbf 0x20fe41f85e51085) (w 0x1f2241bc8a3106d 0xc6c35f48638bca 0x17843308619055e 0x131c1d180cf0bbe)) (q (w 0x1922451c5491216 0x170c26248ad928e 0x218e43187c68b87 0x1f7e1d080050fbe) (w 0x24de3db86e711a9 0x62c0cc84871145 0x1eea451c7df0f8a 0x1f7c3e284870fca))) (q (q (w 0x1f5a3efc8a302de 0x218c00247d78bca 0xb4a3efc7df0742 0xb4e0c587df090e) (w 0xe8c05b8b910ecd 0xf4c067899710de 0x7923efc18b0566 0x218a451c91d152a)) (q (w 0x1f7e1d080050fbe 0x289e2f885e5102d 0x289c40a85eb1071 0x228c1248b36944f) (w 0x28443408788952b 0x3912340c7cf0d06 0x10343db8b130462 0x2a5428c85290a5a))))))) (q (q (q (q (q (q (w 0x17c43df847b11da 0x1a043dd87c70646 0xb4c0c5800510de 0x218c1d087df02de) (w 0x370a0b7c3a1000a 0x78c3138d091bae 0x281439f840c8743 0x25f428c85290cb2)) (q (w 0xb4c0b7816d13a6 0xd40c7416f8316 0x1474297840c806b 0x63e31386468317) (w 0x1f3a169c0290979 0x8cc5a946819336 0x48423b80988e7f 0x21409a412181da))) (q (q (w 0x792476c5650fbf 0x6643ce42238446 0x180c0b381d08f3b 0x37c06c800d0546) (w 0x1c40a5812082cf 0xb9c17687268243 0x123433d850483a3 0x10641ce467b8a9a)) (q (w 0x182c6698898952b 0x31dc09d87a89133 0x152442c87e4966f 0x27942064b918646) (w 0x30861c9840c93cb 0x131a615c3731855 0x4e459b4c6f891a 0x323e2478de8966f)))) (q (q (q (w 0x1eda2d6c1470b59 0x20404c4cc799d6 0x2aae0698aaa99a3 0x1ab4343860d163d) (w 0x20c4434b1f8d52 0x103428e8882910f 0x334e31586291492 0xcfc66981ed0d95)) (q (w 0x14742064cd397c6 0x2f8c0f686c89a13 0x333c44d4d1b8d06 0x794206860d0c52) (w 0x346c68b83450a3a 0x2f8c34181ed04d6 0x1ed4236864483db 0x1ed62f789dc868b))) (q (q (w 0x277612f82bd06d1 0x333e15e8165050d 0x333a5f8cbf10b79 0x27743fe887b0cba) (w 0x1ff6184825f057a 0xa9a667ccd30f9d 0xc3c58f4c499892 0x1a14610430f8292)) (q (w 0x1f3a68bcc271d16 0x35c43014d1b83da 0x361e22886449ab7 0x1ce26d0c4690126) (w 0xbf617e8a49176e 0x1b2a39cc5591421 0x14942b186290c6a 0x149471e463588d2))))) (q (q (q (q (w 0x370e2ba826a9b6b 0x1a1420681510e5d 0xc2462c860b117e 0x5143e7472f8a4a) (w 0x345445141458a4a 0x35c43e787bb1a2b 0x2a7417c4dc78a4a 0x103424985590976)) (q (w 0x149431a877f09d2 0xb144368be30d06 0x14946b88d1485f3 0x1dfe0d687a68c6b) (w 0x182c62a8a9b0515 0x29144358c250cc6 0x27c451b486b8a4a 0x2122436c3a90996))) (q (q (w 0xcfc64449f1891a 0x169467481e49537 0x181432c86870e22 0x1f242da87be8e23) (w 0x1c463888d16953b 0x3096274846f0b15 0x352262ac2c30381 0x35c44514ce988d2)) (q (w 0x32246e18cac9a2b 0x203e667880e995b 0x333e0ef824f0039 0x214322860d0039) (w 0x10343d4862504c6 0x4e40f482009a2f 0x2d940e88db69a93 0x1c7c02b8e129b6f)))) (q (q (q (w 0x86c30f87950da6 0x216435f8ded1b8a 0x244c1918c8f01a6 0x203a069cb171ac6) (w 0xc6c6f6461f83da 0x1ea43e48b790306 0x4e43db813d1a2e 0x1474297857908aa)) (q (w 0x4e40e48309163e 0x1ee43de85491336 0x244e06487b6901f 0x1ef44078d491335) (w 0x31b230fc7c50c3e 0x203e3418c891b86 0x1e5453f8b7b0c41 0x31b6407818a962f))) (q (q (w 0x203e28e880f0819 0x1eda0d6c1ad1aa1 0x346c4cd813f0392 0x1e9a30fc7c50c3e) (w 0xd7418f86b7035a 0x1ef20d6c59906c2 0xbf40c547a79986 0x18645a3864485fb)) (q (w 0xbf450286730d72 0x7217ec5490c0a 0x1ef2104c09d0412 0x1e9c2bc845505fa) (w 0xbf630f8d1b0a92 0x15fc1b084551341 0x295c14284ba8aff 0x8c411f8344850b)))))) (q (q (q (q (q (w 0xa14610862d06c2 0x1fa468a8e79027e 0x222430285a10d1e 0xb9461386850cb6) (w 0x36fc2bf4345915e 0x7242a486b90c32 0x22bc33982e5068a 0x15f21a2c605184e)) (q (w 0x18b448e457f9b7e 0x8c44a386448f4f 0x181420687a706c2 0xd14172852f0a3a) (w 0x4fc63687da8f4f 0x115431f47e98a66 0x5cc0f2862d0b02 0x196432e840d17e2))) (q (q (w 0x1fa43d38a051712 0xd14297851d0c0a 0x11b412782088f4f 0x62c3d5891d0116) (w 0x266c09c813f0282 0x1fa629785330d1e 0x2140b98ccf03c9 0x62c3d58bf108da)) (q (w 0x266c09c813f0282 0x28145c486590cba 0x14cc29787a70fd2 0x181434782fd068a) (w 0x79217ec7c50c3e 0xd40dd4345849e 0x4f43d440358382 0x60c6dd461f8f6e)))) (q (q (q (w 0x1eae30c85b48f4f 0x4523f4c53316ad 0xbf252bcabb17de 0x8e41b04b578aee) (w 0x19fc35c4bef85da 0x131c01d8dda8cff 0x3447164c6d898a 0x1ccc10d8c0a9987)) (q (w 0x1bb2605c5b5146e 0x16c37286d3091e 0x6241ef83e3002a 0x117464c405b8752) (w 0x1ef222ec23d0e3e 0x119c4c446e599a6 0x2f8c40783d688cf 0x203e2be85410ddb))) (q (q (w 0x203c09f87e90f6d 0x1a0634086e58dca 0x1fa63de87fd16ad 0x1f2238dc7630e35) (w 0x1afc26285cd0fca 0x15241918ded10b2 0x1afe3f486e50f9e 0x235c0cb88bd0ecd)) (q (w 0x1b9652e82b3055a 0xacc37281050e09 0xacc1f7410594ba 0x1fa4340813f0f6e) (w 0x1a0635f8b570f76 0x1afe40485e5100d 0x63a372c5eb0f7d 0x1f220c7cd150492))))) (q (q (q (q (w 0x1cbc3de46e58dca 0x1f246b187c68ecf 0x1f963df87b90f76 0x14946a281510f79) (w 0x19923f4c7e505fa 0x191c34f8d0b0956 0x133423d84e918b6 0x29dc43582e504fa)) (q (w 0x13a46a28139058a 0x1fa41a882fd0a4a 0x167c33384bf0fca 0x316418487bc84fb) (w 0x12ae17e827d0c0a 0x15046d087750b21 0x4e464888a10462 0x3164172832306ba))) (q (q (w 0x181435286850ce6 0x9f46da87bb0a4a 0x1b5213ec4ab05fa 0xbf6424885f091e) (w 0x1d9c255c6810f89 0x153459b81ac899b 0xb9c3bf41ad8a82 0x1adc0d68b3706be)) (q (w 0x382417e85410a9a 0x2a7451b82110c36 0x1edc68a85991c2e 0x1efc3e487c71b8e) (w 0x72426685250522 0x1ee461884ab04fa 0x18b41108644835b 0x311468a86031b36)))) (q (q (q (w 0xe6461084691ae2 0x309c32d8685050a 0x9f40d68605115e 0x22620d6c4ab0a4a) (w 0x210213ec4e90a4a 0x13a423d827d19d2 0x12ac29281ad04fb 0xa16249897a835b)) (q (w 0xbf61fe804307e5 0x1ef21fec0df055d 0x5446a2417d82fa 0x12ac0be81ac8d03) (w 0x1a7e292827c82fb 0x37dc35884c10cad 0x281a358c5990b6a 0xa5435846d59526))) (q (q (w 0x1efa14aca370daa 0x514191829504fa 0x5f425587c70a4a 0x14946ad810482fb) (w 0x5f425581ad0f76 0x14943888c26820b 0x26ec14b85d482fb 0x6b40be84aa84fb)) (q (w 0xf2a082c7c9020a 0x5f62ed85dd009a 0x1edc0698541166d 0xd743dc87c70f7e) (w 0xb943e780d38646 0xa4417c82c514ee 0x12ac0e485250cce 0x369a0d6c4cd06a2)))))))) (q (q (q (q (q (q (q (w 0x2d5435285971856 0x35c43e385251a72 0x12ac2928d15020a 0x12aa0d6c1ad0f76) (w 0x29dc17280d3028a 0x14943338291058a 0x13341a884ab0392 0x178414089d881a7)) (q (w 0x189c0d0826d135a 0x34c3dd800d1a2a 0x4140d680c30196 0x12aa069c4ab0a4a) (w 0x2472069c0d30d3e 0x197c1628b1516aa 0x13a4522886b1832 0xff20a2c5251ae2))) (q (q (w 0x78c68a41ad8342 0xa5623d818e83c7 0xe846eb827f039d 0x169431384690bc2) (w 0x258c3548d15031e 0x63e2928d7103c6 0x63c32c87171145 0x14946b881e312c6)) (q (w 0x63e2558105097e 0xacc6f841e381a6 0x149414a42f98332 0x41406981e3052b) (w 0x63c3e840d38956 0xf0c47940d381a6 0x51432382210bc2 0x11ec68a81510c4e)))) (q (q (q (w 0xa5429286671a8a 0x34e08284ab01a6 0x16743028cf30e2d 0x22bc0698105123a) (w 0x34e06984ab0a4a 0x1cac12041058f96 0x1eec136886c828b 0x12aa0c7c91511f6)) (q (w 0x1af20f1c1051a22 0x14da120c67d064e 0x138c26942958a1a 0x24ec0f243a18abe) (w 0x1a243458b550bb6 0x188c51d86c70cb2 0x32c51244ab8672 0x14de2f685ce899b))) (q (q (w 0x169624884dd09a5 0x292a170c14105c1 0x38c4d4469f8c4a 0x1c4607182a88d63) (w 0x6ea395c48509b5 0x5ec70d47678026 0x1f960c38a2c8eff 0x17742ed804d0345)) (q (w 0x279c4f18a3e8fd3 0x11ec3a747fd93ae 0x45c678474f9046 0x1d3c0b7882f11c2) (w 0x1d3e28c858f0b16 0x203e1bd85e71615 0x1f023a7c6690e9d 0x21ae0b7884181a6))))) (q (q (q (q (w 0x21ac08b8cf10f85 0x45e28c858f0e9e 0x21ac08b88e10f85 0x13415741178e9e) (w 0xc361868c2c8e9f 0x802435c16f0f85 0xdaa100c2430562 0xac41848173138a)) (q (w 0x8060a88201161e 0x1912121ce270d75 0x2f3c006436b889a 0x118c1dc83c11b7a) (w 0x30721e0c55d09c6 0x178a231c4e30aba 0x197c26945e38cbe 0x2266221840c90db))) (q (q (w 0x319a08bc557022d 0x1a92450c56102a2 0xbcc55c48a394fa 0x147c14248bd85e2) (w 0x18bc1e285da850b 0x25ee11c8bf491af 0x262617782e91b45 0x26b66328af50e45)) (q (w 0x2e5a4ddc55f14e9 0x26624ebc403009a 0x6ea4f1c1751426 0x8dc3b849e783e2) (w 0x25e457a8dfa9427 0x230606488c0945b 0x312a51fcaed06bd 0x2072522c56704d6)))) (q (q (q (w 0x1c8a53ac16f01a6 0x1c7a53bc3b30ebe 0xecc537875d0122 0x2c040f781ba94df) (w 0x99c38f4a9382b6 0x188457d8795053a 0x30ea537c00514de 0x222c2a84a9d8c0a)) (q (w 0x222e2af89188aa3 0x2812576cc0917f5 0x14ac65f4b0f8d06 0x2cde21a88b2962b) (w 0x128a5abc4430799 0x2ff42e74bf592ee 0x157c4d445cf8ba2 0x2ff620d858e97f7))) (q (q (w 0x2302604c5170b1d 0x2a241e548c18a4e 0x30660718a209513 0x12e2539c0cf14e5) (w 0x1d40854c1d89c2 0x30ae1368664984f 0x176a616c5571945 0x1964344868b0ef6)) (q (w 0x13223bdca110c46 0xcf418c4c918c9a 0x248218cc2d703be 0x1244fd433d8c9a) (w 0x326613682b11472 0x2fe219ec33d0d25 0x33425fcc5991c5e 0x25ac6474cbf80c2)))))) (q (q (q (q (q (w 0xf1434f46c18d82 0x7ec10384468d3f 0xb4169444783be 0x284224809685a7) (w 0x25ae2488c1c8893 0x124401680291839 0x15562aa85788053 0x32aa4e4c3c51391)) (q (w 0x7bc1b04c1d8a46 0x12545e94cab83ee 0x15f4218846097a7 0x13a42c64ccf8b02) (w 0x7860f08bb68b1b 0x33c2665c2f11995 0x15ac6104cd38aae 0xaf412f81cc99d3))) (q (q (w 0x342e1df8e9099e3 0x1a4268bc51f096d 0x149c2c646918c96 0x346e27386688b1b) (w 0x1c9a6a2c7b30b01 0x239a6a4c73f174a 0x102c29e48e78c1e 0x18646434d5b880e)) (q (w 0x15ac5df84d69ae3 0x38c2488cb515ca 0x2b1e5638bd89b37 0x4da5ecc3c918c1) (w 0x2cc16f4a0d941a 0x3686133877e8167 0x772185c5730615 0x2f6a6dac3270652)))) (q (q (q (w 0xe8c5eb4dbb8c32 0x17740268a8897af 0x292e6a0859d1496 0x176c2ee804d1285) (w 0x9345248b46809b 0x2926075810a9287 0x3084544c607187d 0x304466c83cc968f)) (q (w 0x36f607184da99b3 0x370e20189d70795 0x1954245877f0539 0x36d61918db49b8b) (w 0x1aa2603cafb180d 0x643aa4dc78cb6 0xcce1998ac09b97 0x92c0a680830411))) (q (q (w 0x92e23e8c9e8413 0x11f6314856f1231 0x58c1be80170949 0x12961ba84a086fb) (w 0xf7a33fc67f0d79 0x152c22b86b9086e 0x2b060a38c188d7b 0x30662a584570af1)) (q (w 0xb24349870317b5 0x1c0e33a885111f2 0xaaa26bc3c909ad 0x135a6e6c27501ba) (w 0x3c454144d781c2 0x35266a4857c81e3 0xd7a086c51f0219 0x3cc5414dcf83d6))))) (q (q (q (q (w 0x27213ac27501e7 0x20404e4a8388f2 0x37461cc8b20813b 0x38d26edccab1165) (w 0xb6c1114ddd8646 0x378e6d484b69bbf 0x37a601384230735 0x88e16b81fd0445)) (q (w 0xe12239c473197d 0x112c5d94385802a 0xf0c74f4bb38796 0x23d624d88f49bdf) (w 0x1b82482c49b1209 0xa961368289054a 0x67c4f0822d055d 0x103452383ca845b))) (q (q (w 0x16742ef844d0dc3 0x37c624d84990016 0x9b416b82a10511 0x10845a0839a8543) (w 0x213c13f85bb0b72 0x196c004859d04e6 0x126c0588499092a 0xa846f885dc8163)) (q (w 0x2be2ce80af0162 0xabc22680dd0dc1 0x1a3400585df0bba 0x9b4057866505ba) (w 0x10845a040b18b3a 0xa0c3bc85bb0b72 0xa9406180ad109e 0xb6434682dd0162)))) (q (q (q (w 0x1674057866505be 0x30e40f240af84da 0x2c6057859d033e 0xaac0f2828319f5) (w 0x2bc13680ad045a 0xa32139c59d0162 0xa860b985b90416 0x2bc058827313e6)) (q (w 0x2892057c26d0b3a 0x2c60ba8b2d0ef2 0xa340f2849d1461 0xf2c3bc86090816) (w 0x1c0ba8b2d0b72 0x177c0248a1a84e7 0x1674058888d001a 0x16da152c0af04da))) (q (q (w 0x181469c86a90ed6 0x177c025822d123a 0x34a41368def0342 0xb7e057800d0b3a) (w 0x37bc210cb2d0019 0x142fb88130933 0x167469b881d0fc6 0x1f0c3e582b3015e)) (q (w 0x17dc24c881a8937 0x1fac4138845000a 0x1674159849b1066 0x177a152c2a5015e) (w 0x67c4f086330796 0x2cb43bc828d123a 0x167416f800702ea 0xa9615287cd04da))))))) (q (q (q (q (q (q (w 0x27840d082730019 0x9b42ce85dd0bb6 0xb7e3118273815e 0xac3bc8def0019) (w 0x16740b982a10b76 0x162a015c0af04da 0x10241cd85b70c72 0x199424e850f0a12)) (q (w 0xabc27a82a505ba 0x177c4ec804b056a 0x9b42ce8def0342 0x341398619015e) (w 0xac16f81e5015e 0x143c284858a8543 0x189431c8665081a 0xa3415284f505b2))) (q (q (w 0x16e43bc82b5072e 0x5d459680b10b76 0x16740f282df0542 0xac139861904da) (w 0x3459683ca8163 0x18cc11685df0096 0x9b42ce80b1033e 0x1032058c273015e)) (q (w 0x124c116cc210bae 0x12c15782dd0cca 0x79413685d90796 0x2c42ce8b551872) (w 0x5d400642738c4a 0x32152c1a10543 0x68415282d99332 0x2bc13985df054b)))) (q (q (q (w 0xb62139c0b10b3a 0x177216cc00d02ea 0x2c4057859d054a 0x2c424c82728163) (w 0xb62058c0af0b3a 0x3a7a139c59d015e 0xe5c5a542a58792 0xa842dd42d9801a)) (q (w 0xac0f2895d05b2 0x9b42ef85db033e 0x2c41528273015e 0x257469942a18b3a) (w 0x5d42dd8397081a 0x2bc136802b001a 0xf142ce82a504e6 0xba015c0b10542))) (q (q (w 0xc4c146402f818a 0x14bc35540af82e6 0x9ce0728a1a8163 0x336a150c86b0f81) (w 0x30842db42a582e6 0xb7e1bd892c85b3 0xaba1cbc4890dd1 0x148c20643cb84da)) (q (w 0x332a24cc5170813 0x104c459449b847e 0xd841ae869b042a 0x1bd210acc6515ea) (w 0x1c6c30a449d8592 0x359c54e44f5876a 0xcd2284c605187e 0x54c63b450f8caa))))) (q (q (q (q (w 0x25241bc875682a7 0x18744ed87270dba 0xd6c0f7869486f3 0x172407341ef85de) (w 0x15341bc84c104ce 0xea44288a870daa 0x12341bc44c18312 0xc9c35b8c8f1092)) (q (w 0x6261d481890982 0x10cc300837f07bd 0x104c69743798e6a 0x8d436b437f9292) (w 0x123c45983790866 0x2f6c26584c5091a 0x1ca43918da30f26 0x87c5ed42358e4e))) (q (q (w 0x26f2246c85106f3 0x1584358448f857e 0x3c613b80f08983 0x3092265c14f11d9) (w 0x32c4f145c98a46 0x176624b8c2c8baf 0x256230ac4e31a15 0xf427a46338be2)) (q (w 0x13d60a38a20807b 0x28fa31cc5e91525 0x32452b468d8642 0x8f6509823c8d63) (w 0xcbc4e282511a61 0x2c22128c19905f2 0x5bc3e6432f88f6 0xbc405d8ebe8dab)))) (q (q (q (w 0x341c4b18cf08dc3 0x1ba62ce8c3902da 0x1bd62508dcb0945 0x2f2438dc5f9187d) (w 0x121c72885c118da 0x1dae2a686f48eaf 0xf4470383730eae 0x394433a8e250b42)) (q (w 0x121c3b54757890e 0x5bc3ab87cc8ed7 0xe2e1c58a888eaf 0x2d3c5e48c0116dd) (w 0x2d02200c4870802 0x8843f447e38b3a 0x1f8a3f5c6430bba 0x1a2439c47e38716))) (q (q (w 0x1d5c3f187cf0e73 0x146c2ad8a0a8eaf 0x389472886f48fc7 0x121c0b787cd0cea) (w 0x1f3c27d85a107a2 0x182468381e489f7 0x1ee43c3825f0c92 0x1e1e23d87c90bda)) (q (w 0x128c05c8a5f0dc1 0x1f8c3db46e1890e 0x1f2423d83d10dc2 0x13ec3c387bd0b42) (w 0x5bc3e680050eae 0x26442df46e18f76 0xd0c3048c5b03f6 0x13ec34485590d92)))))) (q (q (q (q (q (w 0x39c227dc4870dc2 0x187439889db1312 0x2f6a01cc7350072 0xd0c52845c38b86) (w 0x1cc60b6878e8dc3 0x1e1e3e78ce50819 0x1f3c20685630f5d 0x1cc63dc84fb0e62)) (q (w 0x97c3b58dbb1429 0x7bc01c47af87a2 0x1ebc3de8b8f0646 0x39443dd87c90f72) (w 0x1cc433a84011c4a 0x1d5c2d083d1090e 0x1d5c0028a5b0daa 0x7ec3c7840c8073))) (q (q (w 0x182449e8c5b0c52 0x1f3c2b386e108f6 0x31b201cc03909f6 0x3894728876b0b86) (w 0x1401c86750802 0x1b542d083d1090e 0x2f2460184008073 0xe44314401800a)) (q (w 0x159c3bd44fb800a 0x1f3c5fb89488b87 0x5bc3e687c70b86 0x13ec01c8005090e) (w 0xe601c80050fce 0x177227dc8eb1281 0x170e32c89450442 0x188c39c8e6b1279)))) (q (q (q (w 0x75443c86c88e63 0x8c3448559039e 0x11d41cd8007081a 0x6bc0b4864908d2) (w 0x30c451382550c12 0x127c44785598e62 0x159c52880050072 0xe4002849f0ab2)) (q (w 0x13fc0b6876e8e63 0xe424f84ff8b3a 0x17dc3df4757800e 0x1d5c3dc8039000a) (w 0x1dae01587ee8eaf 0x1dac2fb802b0fb9 0x19fc2a684048ed7 0x17c43e3476f8f36))) (q (q (w 0x1efc3ab80050ef7 0xe43df47578072 0x1eea3bdc0050ef6 0xe425f879d8f3a) (w 0x1ee43bd859d0eae 0x121c19a80050bee 0x1f3a19ac0390f7e 0x3c27f47318e62)) (q (w 0xc8c3b78a870dbe 0x39442e0849f0f7a 0x1ee433a8e25090e 0x1daa27fc0050bee) (w 0x167425f84ff0f3a 0x1dec19a86e9000a 0x1ee439880390eae 0xe43df80050bee))))) (q (q (q (q (w 0x17ac3e4816f0f9a 0xcd601c87bf000a 0x185434f8a99195d 0xd260ef834889ff) (w 0x207a30ac4690819 0x2c03646e982de 0xcd440147318012 0x6ea3abc80b1002)) (q (w 0x10cc6f2476b95de 0x2f6c2bc89db043e 0xe442dd476f90a2 0xb2c164829a8723) (w 0x181450e8a048597 0x11ce03b84728ef7 0x1e7629384eb12ad 0x5d40b683e70fd5))) (q (q (w 0x30fc61d859d0bb6 0x176e09d8c9a87cf 0x27aa3bbc5c50eed 0x2f0a3d7c56117fa) (w 0x34c41047dd8902 0x157453047e382de 0x134c23783cc8fd7 0x196c203858b1976)) (q (w 0x204e049840c88df 0x2f6a40dc43515f9 0xaba219c4330862 0x87c2ea481d81ca) (w 0x156c604421f8432 0x163c20d8592903f 0xfcc20f8bd08b1f 0x21262938c74908b)))) (q (q (q (w 0x21762f6818310b9 0x1456076851b0a29 0x21e6249851718a5 0x171401e84a50d81) (w 0x3446bf8a87132e 0x1d5201ec005090e 0x188c50640d18822 0x1a242b686c8894b)) (q (w 0x122424587008b8b 0xaaa360c4a70946 0x14cc599470184da 0x23b62f28b0a91d7) (w 0x255e1bb86511241 0x101468786ff1b2d 0x256632a84890916 0x83610684290c2d))) (q (q (w 0x10a62fe8df51c01 0x15f447c80fd0e05 0x123233dc5490cf6 0xcfc58c49638a92) (w 0x266670c879a9323 0x1a4a1c4c3c30711 0x377c08849d98bf6 0x278e1ca84bc93c3)) (q (w 0x16021a2c25b0689 0x28245e649f3827e 0x2eac5b64a0b9bae 0x214418d8c48941b) (w 0x285622b85809427 0x1e4c20286011791 0x28762a08b989437 0x1a5a510ccab1c01))))))))) (q (q (q (q (q (q (q (q (w 0x289e33a8949093a 0x83a4cfc075133d 0x8542c04a319bd2 0x175251fc2f1042b) (w 0x87c1af8213042e 0x297e5bb857894af 0x2986131847f155d 0x363a543c7291435)) (q (w 0x174a544c997027e 0x1214328829d1776 0xc8436d4a938caa 0x3f607e83969533) (w 0x1aea1cbc13f147d 0x2f5c6fc485590aa 0x28fe19181830bda 0x6a2436c86d1635))) (q (q (w 0x186449c41a98082 0x11e2278046955f 0x97c184894303c1 0x113e0bd876a83c3) (w 0x1fa23b5c5630125 0x20b2577c6230b3a 0x1bc0fc4afd9a56 0x17f46fa815b0476)) (q (w 0x60c5d486ba80df 0x167461c41f98646 0x143e2878aaa8477 0x21b61df84e310d9) (w 0x269a374c0d30dd1 0x56410749a78a3e 0x11e4305842a9617 0x2c6e5a3840c8857)))) (q (q (q (w 0x325a0c2691b41 0x29dc54f4b47954e 0x245e48b84a694ef 0x2d2e3df89070f81) (w 0x225228ac55b0a29 0x3be344856901de 0x16a45aac41517fd 0x22ae29188aa96ef)) (q (w 0x333a1dec3bd07e5 0x137c6cd4ba99a8a 0x1b862af86e09787 0x1f0a5e6c4250c2d) (w 0x228401cc7c10072 0x2f5c291868097af 0x2fde2748c1e97af 0xab6020803f0559))) (q (q (w 0xe4206815117ed 0x2fdc28b868097ef 0x334c5df40398072 0x1a0627180dd139a) (w 0x22aa01cc8a10071 0xcd441048ab89d2 0x2f5c01c49cd905a 0xbec4ff40398f7e)) (q (w 0x9360a4824d176e 0x26fc574811d1471 0x230c300411d8562 0x218a17dc41308c2) (w 0x94615887e704a2 0x14230c9510f85 0x230e3db8ae30f82 0x94401585cb173d))))) (q (q (q (q (w 0x9463db83071186 0x1dba461c54908c1 0xbcc175867b14be 0x118433dc67511f2) (w 0x946461825106a2 0x1186428889d11f1 0xe43e282510f99 0x277451d8c5684a3)) (q (w 0x17fc38f476f86d2 0x10dc31087950e66 0x192c33b85d10ba6 0x210c34d8697158a) (w 0x47441a88470fb6 0x271410889f50322 0x9b4158817912e6 0x476182830705ca))) (q (q (w 0x9b415889fb0f9d 0x1dbc4fd411d823a 0x4743e783391932 0x47613682b104a2) (w 0x47418481e116b1 0x7c006411d8562 0xce63f1882c84a3 0x191a21bca751051)) (q (w 0x241420645ff809a 0x186469b87ce8edf 0x1f6e2ce83eb026e 0x7323f1c56d1b65) (w 0x1ca20fec1fd0406 0x15843c1420385de 0x140e32f85028f07 0xfac31186591365)))) (q (q (q (w 0x210e65482a0906b 0x254a423c9750229 0x1f3244ec1df049e 0x231c55348c38542) (w 0x18941e285e0920b 0xa5614a810a92a7 0xa32105c20b0c2d 0x324d9c2710186)) (q (w 0x31ba4e2c06700c2 0x138425a49dd8a86 0x24145c149f58922 0x103446389e2920b) (w 0x45408c811293c7 0x1ef203dc53100f6 0x32cc3e741139966 0x27ee6d686688233))) (q (q (w 0xe8c6f585411109 0x177e14885df0e2e 0xa442ff85871495 0x19a4335859d19ea) (w 0x2bfc5058a228bff 0x1ea42ff84810c4a 0xd74118823f0272 0x23643dc829106b6)) (q (w 0x33d41918ca91a82 0x22162ce83eb0f9e 0x4b42ad82dd1845 0x2cc5018045025e) (w 0x79400585df04de 0x52c2ff862715fe 0x8ec44282f10f6e 0x32a41f58d410f86)))))) (q (q (q (q (q (w 0x1ef467a82910b3a 0x1f1468887c111b2 0x1032059c7cd19c2 0x196432f812d8a2a) (w 0x8444a087e908d2 0x18642a089891b26 0x27640a58e7710a2 0x1f1c14883230cea)) (q (w 0xb763e682f10f6e 0x18fc49e820d13c1 0x11d420e852b0b0a 0x196420686c70d8a) (w 0xfac3118bdf0e72 0x14ac16e87ce8a57 0x1edc65486690f86 0x236467a82e505e2))) (q (q (w 0x2cc3e68ce10f7a 0x20d43e740b38f8a 0x1f343e280b311f2 0xa6c5a0829e8167) (w 0x2cc688884285bb 0x18bc63e40b38f8a 0x243428082d48a57 0x224216ac43b1bca)) (q (w 0x1042f145018bea 0x177e2498d168b0b 0x1034312846d1281 0x32435889a70a62) (w 0x5043d48dbf11b2 0x22744ba8ae70166 0x5043d48dbf0c46 0x1f0408c8ae70166)))) (q (q (q (w 0x2cc34783d1067a 0x178e2d08cf515ce 0x11fc6598e590f9d 0x5043d485e30f7e) (w 0x178e57380b319ea 0x32cc2be8a1d0f9d 0x17fe67a8ae70166 0x17fa317c1271781)) (q (w 0x47c25245e38bc6 0x46608c80b31732 0x33d457380b30bc6 0x464059411f8f86) (w 0x2b9a08cccf515ce 0x178e67a80b31966 0x13c40a0847f0f51 0x18fc2bb849f0bfe))) (q (q (w 0x1f3c33485f90c46 0x2cc3e1811f0bc6 0x32431745ff95ce 0x27cc3db85ff0f82) (w 0x198432084550446 0x188c5cc84a50c7e 0x4642f187cf07d6 0x2cc2d0811f0bf2)) (q (w 0x4663e188d915ce 0x4643e387db0165 0x12943e741198f86 0x2cc67a831b0646) (w 0x140c1fd411f95ce 0xfae67a829109ce 0x1954245877f0531 0x1a4457a8e5d002e))))) (q (q (q (q (w 0x22444bc894d1242 0x2b9c67a85f506f6 0xfee46c87b9023e 0xfac1c48bcf0a21) (w 0x1efc23f84e7077e 0x2cc71a87a907f6 0x4643dc811f15ce 0x46425f89fb11b2)) (q (w 0x19d422287c68233 0x20f408c811f0166 0x32043e641198232 0xe26335859d0232) (w 0xe24342868714f5 0x1f3469480b3189a 0x35821c4c59d0232 0x18444948c3f04fe))) (q (q (w 0x4643e6866b0712 0x9ec35543898b3a 0x1a1428e849318d6 0xe261c487c684f7) (w 0x24b21f5c2e71165 0xdec46c87b90bea 0xe263df83890f82 0x93c352841b0905)) (q (w 0x18fc32089530cb2 0x15dc3138cf3026e 0x19cc5338136849f 0x226c35387cf0cb2) (w 0xe242fc824f123a 0x1f3405982a1023e 0x36a433440b38232 0x2cc0f18667023f)))) (q (q (q (w 0x241c059c1190f9a 0x46608c87cc826f 0x19a40f1c4e70541 0x2ce05981370232) (w 0x466041834d0265 0x4645408975184d 0x4de05f80e90233 0x2a9c06582d31a4d)) (q (w 0x200c17887d4849f 0xe2621d855085a7 0xfee400816f1005 0x316a13bc2770edd) (w 0x23a411281df0c2e 0x111623d8bd11282 0x3032241c31d1531 0xafc4df44a5868a))) (q (q (w 0x12d661084b489cf 0x140e0b98305050d 0xc1c137833113f1 0x1914339892a8bc7) (w 0x169c37a45ff8d8a 0x185e2438e250d26 0x185c32787770539 0x21bc01e89970032)) (q (w 0x2b5201ec0051c0e 0x15d43ef462f976e 0x1bd633d87028d23 0x129a381c89f0019) (w 0x152c2bc476f8b52 0x303403647778866 0x10c5ab47db813e 0x11c03a899d012e))))))) (q (q (q (q (q (q (w 0x1fa65108e1e8fbf 0x2c841ca810d0819 0x4360a388c700e2 0x30fa41ac47511c5) (w 0x1b1a41ec6051842 0x1e12421c62b199a 0x15a466c47858ae6 0x39cc45948858816)) (q (w 0x4cc11180969137 0x211e06488468267 0x242a44ec5670b15 0x17366d888590b9a) (w 0x21421c8c59d0721 0xe2633a86bb0712 0xf8a3fec1510ff9 0x18ba1f1c4331036))) (q (q (w 0x10642df462f916a 0x2a0220cc6070c92 0xa3242cc975138e 0x12d245ac26f05fe) (w 0x25ca25ac4dd0922 0xba410142098412 0x1dfc28986dc8407 0x124426f885a91b3)) (q (w 0x33ac5f78e1e90b7 0x1722471c13f0e6a 0x334c20645c98ac2 0x172427180ad10e6) (w 0x12442718b46815b 0x138c25b80ad197a 0x23e43e640ad8922 0x103406d88728b93)))) (q (q (q (w 0x36e05685230a2e 0x12cc1fa8d9904a1 0x94443a800c84a3 0x138c65e83b90922) (w 0x157423d80db015a 0x2b428b8523081a 0x14642948bbe815b 0x94611f88fe81b7)) (q (w 0x27f21fac14b1b25 0x180c0b3800d03fa 0xf4c17c80d901be 0x368a0b3c1990566) (w 0x7f633a885103de 0x28bc1d18c9d10c1 0x12ce271855f142e 0x15a634485690d89))) (q (q (w 0x107c32e8de70519 0x22bc5028c130ef6 0x32c467b477b8612 0x21d60568c591aee) (w 0x22a2474c2010f75 0x1954245829d180e 0x129c20a895891ff 0xb2c17b490b8946)) (q (w 0x16fa165c32306ba 0x12545c1492982da 0x264c11186409283 0x20c41728b0e92a7) (w 0x9a406b499385a6 0x240414f803b132f 0x1bf40c185ed15d6 0xee19187231bca))))) (q (q (q (q (w 0x271e3e2861f0b01 0xef24f0c6690f95 0x10841dec40d08ca 0x23dc64185df0cbe) (w 0x10861c68bd30192 0x23de1c68bd30019 0xef61de847105f9 0x21de596865f10ed)) (q (w 0x21dc1c683bd11ed 0x108422a89c6877b 0x3417e847f10f2 0xef41c68bd310ee) (w 0xa1470287ce877b 0x16043e1840d0c3e 0x11c4232847f09be 0x1f0a210c3bd08aa))) (q (q (w 0x1814168447181a6 0x11c43e642d18bf2 0x124e249840c88e3 0xef427484210f89) (w 0x21de18d89f88843 0xfdc020803f055d 0x269404581e490f3 0x22e314857508a6)) (q (w 0x1a2447bca470819 0x12c3a749c78cb2 0x18240b985be8097 0xef427487c48e9f) (w 0xef426f87c293e7 0xe34168892893f3 0x37cc37a87cc9253 0x1f245cf80d30a92)))) (q (q (q (w 0xef426f87c30f72 0xe341688c3f13e6 0x246c2e942d19252 0x1f245cf8183037a) (w 0x1bd6210838d0f72 0x165c2db85f90571 0x34c1c686f50c96 0x6fc11886468573)) (q (w 0xe8c30c83f700a2 0x2e7c0c18a9f0ba2 0x240c2cb87b90f92 0x10841c682b902b2) (w 0x2e5c1108b088573 0x108415c87cf15de 0x342215cc29105a2 0x7cc444863f08a2))) (q (q (w 0x7ce1c6860517c6 0x2da215cc2b913f1 0x223a1fbc6290aea 0xfdc1c682b9035e) (w 0x1bd62e2840c87ef 0x6bc447878f07ee 0xae40b6838d0572 0x240a0d7c2d10f9e)) (q (w 0x6be15c81af02da 0x1eea15cc9af0b7d 0x21dc6ad42d1835e 0x186431b86bb03ca) (w 0x192431f8659044a 0x1a5c2fc82e50b6e 0x1f3c3e686751292 0x18644d043f78e9e)))))) (q (q (q (q (q (w 0xf2c0bc85d10376 0x165c2f68c450c06 0x16dc0ac81750fc2 0x181475480d30672) (w 0xac67f826d07ee 0x108427484df05a2 0xe343a783bd095e 0x22c025800c8797)) (q (w 0x142c29e840d0182 0x12a42748c2b165a 0x1d3c1a1826d077a 0x10841e581f3071a) (w 0x1a6c3e6408b8c0e 0x22c2d98ad305ca 0x12bc67f84ed023a 0xef41e5842103e6))) (q (q (w 0x1032045c5f907a2 0x2a04298851f07da 0xbc43db83438cb2 0x2d221f6c69b0f7a) (w 0x319421884130a86 0xd0c6df85810afa 0x16dc3e683ed0f7a 0x1d3c2d087c30116)) (q (w 0xf4408e84df071a 0x10841e581f313e6 0x22e0d787bb077a 0x180c0d7c04b10f1) (w 0x350c5968495001a 0x1d3c04584211b4e 0x22e168826d071a 0x108430181af11e5)))) (q (q (q (w 0x22c136838d0e9e 0xc5c48e408b85a2 0x127c1e8887e835f 0x19ea0f9c3bd0116) (w 0x11ec2c642d18a92 0xd0e3f4835c862f 0xc441c6c1710519 0xf2e0b9828c877b)) (q (w 0xfb668180711685 0x1b6c5d2837911b5 0x30643c687911692 0x14c45f043798c02) (w 0xe5c2188c1a87ef 0xe5e34b86770b02 0x297c16481f706f1 0x19d442886971292))) (q (q (w 0x1c4062811486f3 0x1ce43cf840c8843 0x10c450d44a98c46 0x14f601583e68a17) (w 0x13944e585d90799 0x16366e7835c879b 0x134c2c5846f1131 0x1d742e7446f8cb6)) (q (w 0x2cec35d871f0c96 0x2b2c1098e268b17 0x2cc20583cc8b67 0x102e0b986e0879b) (w 0x1c9c2dbc61d1499 0xdcc38d45d19c3e 0x37a420f82948bb3 0x387c67542958a76))))) (q (q (q (q (w 0xd7c13c81d08a77 0x1e4665986d48cf7 0xa3222ec27908b9 0x18842e7479f91ca) (w 0x178e34385e28b9f 0x16bc56b864b0d79 0xedc31945b18b62 0x1d7470580010026)) (q (w 0x122420287330e2a 0x18ca1dbc65118a2 0x1ab2217c3e5085e 0x151c01e4633862a) (w 0x1b544378d8f10a6 0x1eec36c8298807b 0x17dc28946bd8402 0x1b6629488cc8a27))) (q (q (w 0xa840698ce10f95 0x118c4f2475d8f86 0x1d7435a84e3022e 0xf1426d44638aee) (w 0x1f8665487ca8ebb 0x11ba397c72f0f81 0x249c32d855d1392 0x45c18488bf0d5a)) (q (w 0x1fa64f6840c88df 0x11bc294811702a2 0x214e1bd87c688df 0x1f2a43bc1511989) (w 0x21c0f24879891e 0xa9200ec407003a 0x95c00e81731462 0xc2435386590d0e)))) (q (q (q (w 0xfc07b8d9c810f 0x3de04f87db0e62 0xa96198808504ae 0x24b45b78ad907c9) (w 0x79c3df87c706f6 0x1a3c15282c310f6 0x160c2c485190f72 0x14b4216846f0b0e)) (q (w 0x1cbc43c88770fa2 0x1d743e442a588c6 0xa6c14c80cf0306 0xcc62838655090a) (w 0x1c9a3aec853094d 0x56c44847db91b2 0xca419387db0f8e 0x122c3ae87cf1d46))) (q (q (w 0x8c43df85070662 0x1f4415289bb06da 0x21dc3dc84630612 0x160c2c4872f10f2) (w 0x2c1c4a182a588de 0x79c184846f0b12 0x1f6e0c085128663 0x1cbc36081810d79)) (q (w 0x2c1a35ec8770f72 0xc2423785890462 0x2e43db485383ce 0x7244cc0030d82) (w 0x21c163861304ae 0x7040dd82c30efe 0x1c2c3ed86ce803b 0x127c198801d02c6)))))))) (q (q (q (q (q (q (q (w 0x168423785870b12 0x1ee42fb8899054a 0x21e4296842d10ee 0xb0a00ec72f08c6) (w 0x6f403e80510142 0xa34057815902ea 0x195a028c29904ca 0x19f41e287690e56)) (q (w 0x1dfc5a087c90dbe 0x1f3c02881830302 0xb7406785a1016e 0x214c1b6831b0d7a) (w 0x1624294801d0462 0xccc23785870b06 0x17dc44c8309054a 0x14b421688770f72))) (q (q (w 0x76397846310f2 0x436080bb0f6d 0x1cbc216852d003a 0x146420684630f7e) (w 0x24fc45f40018a52 0x7600083090d5a 0x42ae81510125 0x6397886b003a)) (q (w 0x347200ec0d30541 0xa4c36a40518752 0x21e063810c80fb 0x5940068a2b1369) (w 0x172c4b08a6b0b3e 0x9b445b8cf9123a 0x22dc4e840939452 0x7f41a980348143)))) (q (q (q (w 0x1ee438c89490bf6 0xa3467e872302b2 0x9b414882e505d2 0x32447c86751cba) (w 0x1f1c00287c10b82 0x1eda01ac7bd0056 0x1ef401a810d975a 0xc5c67e86b0806b)) (q (w 0x4e43db80c90a4e 0x15041af82e505e2 0x123456583a50f8a 0x1f0401a832512c6) (w 0xac33a87bd000a 0xd40b387e6806b 0xd4c0fe40358056 0x1d620b3c2e90466))) (q (q (w 0x6ec1c2817f0406 0x2dd44af81670382 0xa3467e81590f72 0xb9417887b70192) (w 0x172424f867504da 0xf4404587c710c6 0x22e3e487cd0f7a 0x5643dc816718a9)) (q (w 0x23e4172828d19fa 0x1ef41d4837f04da 0xd43e487bf0bd6 0x5fc11a8bc883fb) (w 0x59c21681bb0e6a 0x17440ac87b9081a 0xa3467e89a707ee 0x9b417282e905de))))) (q (q (q (q (w 0x51c06483a906fe 0x7f447c87bd0bd6 0x1efc01a87c90192 0x186c2a7843882cf) (w 0x59c08641fd8866 0x1f3401a87bd0116 0x218c61485ca8117 0x22c3e08005173e)) (q (w 0x1f3c3e68675006a 0x1efa00ec4bf003a 0x218c2f5803583e6 0x2974050408b8f92) (w 0x1f9c050c2b307a6 0x59e136808b0056 0x23ca050c26d0141 0xac1368c3504e6))) (q (q (w 0xc6c53486a8846b 0x2f6440e83c9095e 0x9b447982810342 0x1834058840c84e7) (w 0x352c301856b123a 0x1f1471a87a9168a 0x137418d84db14d2 0x3945ec881d0792)) (q (w 0x1ef4248826d0342 0x1ea2058c0a10f72 0x14bc38e840d168a 0x5642d883731642) (w 0xa340f38a8b16be 0x9d448e81e51b7e 0x1f140788d4b0182 0x2cc43df8b8309ba)))) (q (q (q (w 0x8d4139800d01ba 0x1f1c248868f04da 0x2840b387bd0056 0x2fbc6a441a18162) (w 0x1edc6df82c716be 0x2cac0b888eb03ca 0x38c6a5891d051a 0x2f1c6bb87bf0f8a)) (q (w 0x2c40d088f30012 0x9b43de80a10f72 0x23cc223828c8013 0x6860e8853a8163) (w 0x28c06086dd0f6e 0x26c6df89468147 0x34595802511d6 0xb0c02a80570146))) (q (q (w 0x6ec0de82110472 0x5e40d28c570452 0x2405886031622 0x25fc3df87b902b2) (w 0x59c43a87c51786 0x743e187bd0f9e 0x9b4479828d19fa 0x2e945d58404804b)) (q (w 0x1c9c3948a8b16be 0xd8418f82390147 0x2c63de8dbf06ba 0x324c2cf83991591) (w 0x1474350840d0cca 0x12444d884b7192e 0x1bcc05887b8846b 0x1f1411a84df0f7e)))))) (q (q (q (q (q (w 0xc5448e82111a9a 0x9b4479802505ca 0x743e180090d1e 0x84405840258f9e) (w 0x2c61728315123a 0x8d6072819d1189 0x103423c860b0c85 0x15ac11882c30c6e)) (q (w 0x136c0dd81bd0ae2 0x1244588804b02f2 0x8d40ac87b901ca 0x2b5c3398e0c84e7) (w 0x2c0433285af082a 0x2bc3e3859f0b32 0xc6c30188db03ce 0x2c4146815904e6))) (q (q (w 0x1a3c13684df0f7e 0x243e481670922 0x1ee46a687c50f9e 0x9407289310566) (w 0x3422058c01d0f86 0x2c425b8c971926 0x1f0c01280e50922 0x15fc3e240b1803a)) (q (w 0x22342a0828110ea 0x9b43de8c611946 0x324003800b0922 0x276c33986ba8017) (w 0x163430682e70d56 0x2a2c18d860306ba 0x2fbc2a08a0c84e7 0x12c3dc84db0e7e)))) (q (q (q (w 0x8d448e82731c3a 0x1f146df8a8b16be 0x12bc26f84dd0f7e 0x2c406487b70016) (w 0x243e4802501ca 0x124413687bd0f9e 0x26c2004c01d0f86 0x383c3df400b803e)) (q (w 0x10ec2fd886d0aa2 0x1f0c52689490c32 0x962a087c5066a 0x1ea40ac83451305) (w 0x2b2c10d8e350376 0xf4c6f287b90fce 0xb9417480e30bf2 0x1f0c4a48a4d0f6e))) (q (q (w 0x15245d186970a96 0x17042d08675004a 0x180c1a0885103ce 0x9619b87bd0636) (w 0x195c39080a70945 0xba439189db09fa 0x23e430e85fb0bfa 0x16644288a4d1292)) (q (w 0xa4418d80250f92 0x9633a83370f7a 0x5cc4af88e515a5 0x180c30e85cb0a7e) (w 0x293417282e905de 0xac3e486971292 0x199c18d80250f8e 0x9633a83370f7a))))) (q (q (q (q (w 0xe8c5d2837f0f7d 0xa8c26d87c515ca 0xa2424888c10a82 0x22c06487c310a2) (w 0xbc43db826d003a 0x2bd434b872705ca 0x1abc19b87bd0636 0x7bc01287c10cea)) (q (w 0xc6c2e08a4d0c3a 0x22e33a83370f7a 0x284569890f0f71 0x1f0c0648acb0436) (w 0xbbc00e87b71bca 0x10ec17282f105d2 0x199c4288a4d11f2 0x1f2433a86af0f7a))) (q (q (w 0x740b387c28143 0x1f1c2f887be814f 0x22c05380a08163 0xcdc18d80250f82) (w 0x172c3dc40258d5e 0x941a587ce8117 0x4401b8d82804b 0x20ca01bc3e507be)) (q (w 0x452050c82702de 0xcd43f940a7852a 0x1fca0b3c7f50fe2 0x2d4a139c0010402) (w 0x10141a182031596 0x5045da8a8b0e6a 0x7543dc42758cea 0xa4e183828e83ab)))) (q (q (q (w 0xa2214acd81150d 0x97c3dc42a38cc2 0x5b60b687b884bf 0xb8a152c77712b1) (w 0x5c0dc42c784de 0x340c61b8a80862f 0x17b400243319382 0xd0e47787b88667)) (q (w 0x15bc46b86591421 0xf4e2b98990874b 0x3fe36380ff0839 0x37921f2c62719a9) (w 0x262c73b84398876 0x84620443b8c9e 0x26040068a8100e2 0xa9c37380d912d2))) (q (q (w 0x9b415a8a43130e 0x1e6404b44478696 0x2a0404181910442 0x344268c5f00e2) (w 0xa9c06f80d90dce 0x118e1a5826d1126 0x4d40ef80810349 0x11be1a585731582)) (q (w 0x211c04182211505 0x1f0c00287c10a62 0x1a44206807708de 0xd2c13682af0fc6) (w 0x492237c7cb173e 0xec2092c575118e 0x4541ca806704fe 0x278c463840d09ee))))))) (q (q (q (q (q (w 0xa141f6827f80e2 0x1b9c00680050f82 0x38c06f80d90f86 0x118c1598b9f08de) (w 0x1ea46df84470f96 0x4e42bb813f0282 0x149c2428dd28763 0xcd43df87c1140e)) (q (w 0x4843e580670046 0x33c2b38119088e 0x31407c80e30f86 0x19e06c80df001a) (w 0x374a223c4e91091 0xea424283e106e6 0x111c3df82c3140e 0x1e743dc87cb0bda))) (q (q (w 0x34067852714ba 0x38c3e180d901be 0xad46a78a4488c7 0x118c3e083350f96) (w 0x1f2413680c500ce 0x3407187c30696 0x1f2a033c0d901be 0x11be19a8463899e)) (q (w 0x312a27ec2b51385 0x14ee1368a6b0692 0x11de40f8477193d 0x13a43df8977140d) (w 0x11bc3e084770f8a 0x1edc178813b0f52 0x33c07187c300ce 0x39043e687c90272)))) (q (q (q (w 0xaba033c3b10f8a 0xd2c0338e1d1c9e 0x1f1409c826d0ace 0xec672980678762) (w 0xb941f6827f0511 0x4943e68b2f11fa 0x1f0403880d3050a 0x1f9c0a080050f52)) (q (w 0x1f0c00686e70f8a 0x6b406c82f90f96 0x2cc09c826d0696 0xec407180670056) (w 0x36fc3e2412581f2 0x4961d8812504ff 0xbe60338e5304fd 0x21c4237c38d0019))) (q (q (w 0x1b9c0a087a900ea 0x2a0409c80f90f8a 0xd2c0d68d4b12ea 0x49413682f90762) (w 0xd4400e406780ce 0x1f0a092c7c300ce 0x484085401d803a 0x6f2085c07113fa)) (q (w 0x232c1028a650586 0x25843dc87d102b2 0x136446f800d09c6 0x21344b3888d1b7a) (w 0x5e4301834112ea 0x2a14380884f1452 0x9b409280e30ac2 0x5043e241218272))))) (q (q (q (w 0x3412d8a64824b 0x180c426807504da 0x4e40718a85109e 0x7409081250f52) (w 0x2612090c06706a2 0x1d43ad8a3d152e 0x314373897512ce 0x24c41558a290c06)) (q (w 0x4e413687cb130e 0x4943d4812101f2 0x8462082a685f3 0xa2c038860312ea) (w 0x1b9c00689810512 0x37c06c80f904da 0x4e409287a905f2 0x20c03887dc8043))) (q (q (w 0x31408542f9988a 0x8417c8975188a 0x8fc53c410b8272 0x1f1c3dc82a70bd2) (w 0x28946a7860302b2 0x1b9c006898112d2 0x2cc3e480df01b2 0x3e413687cb0f52)) (w 0x85c10b0242 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,139103321989175),(2,66527433515093),(4,9372085517261051715705),(5,7969961830873553772677),(14,1144031965982679161),(16,8264970107969165860897),(18,105015642398841),(20,1121514519010779269),(21,15504023735),(23,7231862353554092130437),(26,15369674824),(27,31435023117832310143229970),(28,123708011126856),(29,172883549220833401560516293576421726847017),(30,20106541052833911133917054279555973124),(35,126457260597391),(37,896320791733747847),(38,8781690634856899723441),(39,7305658333200229924999),(40,33249297426088229165522985),(45,257522661221307970811783872528),(46,653661659850430338636724617220),(51,140200013996065),(55,309516445619338729477898477585),(60,56825896815999337094086789),(61,64382863919840119001161876),(62,4685909891720541708343),(63,140202632290344),(67,7933059331675972051077),(69,125906699345960),(70,123709958094993),(72,441397847418920998),(73,9335020876384269836438),(78,7674638256168252833927),(80,1144053407936053374),(81,38386973769909437672554528),(83,41875225651923098187490784342059417740),(86,123709488275657),(87,1139536611752910996),(88,125357748330601),(89,2040039),(90,136903627808969),(96,117110270566547),(102,116558702747783),(104,30226466269133452689842180),(105,139102516093015),(106,1148519072331612326),(109,9335065932723656401095),(115,563003834994483255),(119,631415919036265033522105000068),(120,118210050556051),(121,986406527840714899),(122,9224371956933029675195),(123,2509136041802203018347078125176060371335782542),(126,37782400260717318534078493),(127,9408965508354355503136),(130,139104865656919),(132,547235391754325861582085693575),(133,6789226064178720546849),(134,85770430816321),(137,7084121750183130882103),(139,1139534415481471191),(140,77077212075463599306473617),(142,106115153993800),(143,136903492829270),(144,6789226064176707280929),(146,123149664657425),(150,9224385462233481183389),(153,549702505091337370937511215240),(155,9408839364680615092369),(162,2140043014223769698320),(169,1013431976714281105),(175,1315075283132653589),(176,1819489987813892140),(179,7896161326732369723446),(182,15369281576),(183,16979255381),(190,8781690634858846077128),(196,2576175538225112369901912153579564),(197,139103053717710),(198,67102135280663800793243798),(199,41374797489871347355100178566301098025),(208,122106193690957169941643293),(212,1035927981531652233),(214,1040435979809603719),(215,1139540462057152701),(216,906210194384796718875747663942),(228,16980287645),(232,1819489987679600669),(234,828759099466383400),(238,2361457992901016780828),(240,139101174431921),(241,1139547609486753993),(244,12953526326),(246,17114833109),(247,563017027993190445),(249,15369674953),(252,4685968447310448222249),(254,4686036001306335371334),(256,139103321989303),(257,1842040971433844782),(260,7674764375102713987217),(261,1135037413527748797),(262,138554371768461),(266,37782510936674313141977120),(271,468430990793498671),(273,12819341489),(278,1031448574113259726),(282,968374537145409671),(285,15504023725),(286,222853690697250034379781521457),(288,69825297080375),(289,4685968447862754230310),(293,1148541614534762641),(294,990898032773144724),(295,990910679573004421),(296,4685765758937326682129),(299,106115355779217),(303,12953460776),(309,17114579119),(313,1139534415145738326),(314,4686035998007196393489),(315,1017926779175133331),(316,69822679752751),(317,76473265994285508911079589),(318,33249297426088228964261943),(319,123155771826209),(322,140202431127709),(329,869295894159401108),(330,2535603288052326241976796079046700),(336,16980295892),(337,124807187726484),(338,2576175533993207837397064383651884),(342,855785096552194183),(347,4464566955791106752548),(348,1031432077814243388),(353,109960826789897),(355,1126004373065261210),(357,2576173048440578835925082298351638),(358,1243008891860721668),(359,563009331210412070),(360,4686035998007800365085),(361,7896071240446439505981),(362,20272978535754455203817894705942085676),(364,8707894651365021622478),(366,2287643987311497232388),(367,486445941139349577),(368,436884902009708561),(379,4575067281746162974748),(381,32946918298147842523758608),(382,972891882211803271),(385,1148557005885464733),(389,140202162528413),(390,139102986444973),(391,139102986444957),(395,1771072099552969424901),(396,9408974489714014150812),(406,4648863265240792809516),(407,1148544913673625776),(408,9408776314285831889032),(409,544992185599828009),(410,123703179010133),(412,1139537163924217958),(414,563009333827903561),(417,869295894293446696),(418,12483698833),(420,1135012671898640540),(423,628940642424331268322118254734),(437,1062963875161890992),(439,9335178522163913654445),(440,68726255263789),(443,4612154448320548937801),(444,4686035999657739141193),(446,88255274563533724866412581),(447,4686036001855420047430),(450,11953868503918762827785),(452,38388006891177951707627582),(453,127008962617545),(454,846774598091571333),(456,1040457421494190213),(459,4612122903329397538845),(464,9408852905719624179910),(466,140203236450511),(469,1148555359436914863),(475,1349336658925447493042737410831333123315761192),(478,801735851965055109),(480,1013428127551529143),(485,1031427680707649684),(486,1121520016971981000),(489,140203236450497),(491,140204712902876),(497,4686036001855554265096),(498,1040449724912885926),(499,8781713155606768681142),(501,222852783929048801468572074013),(502,9408771810686204518533),(503,139102516609181),(506,123709957972125),(507,64382863906313925882445969),(508,7711207437308577259537),(509,1139528367697559616),(510,855784546461073543),(512,4612231004015917965384),(513,140203236565190),(514,224306412503116),(516,1013431426824708302),(517,9408870925616027197605),(523,140202632290358),(524,125907840139428),(526,15973589168),(528,8117414157133615865989),(532,4686036001857030864941),(533,9335043405928150999180),(535,299612925304997159177395142664),(537,69827377635407),(539,1139533865389334624),(540,4095636603756207259692),(541,2576118579079108587659262788223020),(542,869299194305134752),(543,106115624304680),(544,27203708975702418741567492),(546,5152356030628971475908617729310921),(547,1013427027636887685),(548,7637744768020833730696),(551,3837170492802037260324),(556,436900846203306001),(558,1416229364620517914509950446743378447099592744),(560,58337459990946486665846878),(561,1499256),(563,7637857366808617689224),(567,6936777507566152466566),(568,117662039375993),(569,7564070381717485133959),(574,140204712845519),(577,1751935993403334700),(582,69827377741871),(583,136904298913985),(585,117112150016204),(588,123709890928846),(589,562985690300915729),(590,4021678473083544256540),(594,7674683292164526555269),(596,1148544913942257870),(597,140203236270263),(601,631417430045902520780191490146),(602,69219305198682468769243342),(608,123709488275639),(613,1013423728363749521),(614,1031441425005691013),(615,2039991),(616,8302025743298780012704),(619,1040450275608510599),(627,140204444229792),(633,1148557008570056905),(634,8191178622027387027601),(637,1135037963283595461),(638,136904298897591),(639,1040457423105220809),(640,454910296507883556),(641,1031430429889413293),(643,125350030491721),(644,9335092958719869878472),(645,123315045737122798183743532),(647,391853303446970375),(648,118207634522244),(649,4464440855001540378631),(650,1126023616599310493),(656,16980336797),(661,1148544913673674942),(666,139103053660317),(667,4464607518428148318249),(669,5111736730573742154774318962409605),(670,1071986469190279380),(671,4021840609816753848364),(681,1148519072331612183),(682,105785658232685275244003406),(684,77077322990138862961893481),(692,140203706245335),(701,1139536614907257008),(703,85768417296449),(706,8781690626611434561671),(709,21103725755664602350500046195415957548),(710,35738289020960),(711,1013431976446238880),(714,1013427027637182621),(717,6494042131851214160008),(722,1013431976379195590),(726,9335043388883103547537),(729,4685968447862754123823),(730,495452590638293065),(731,572025879065509935),(737,9408970011955728621740),(738,17114554558),(742,38387195238944507204976679),(743,60818793184683017401603868676751687726),(747,125908377075845),(748,127008961830981),(749,292768063391244305),(751,986407079945412756),(753,139101174456477),(767,9408911456362936270973),(769,12819292332),(778,123709689569484),(779,2535603289563668006457667412885573),(783,85771571437601),(791,77077212224099429842657430),(793,139104060407965),(794,1148557008301629623),(796,463926289976598566),(797,140204712665272),(829,1000293937535716012892723871773),(831,13503588686185123004494),(832,8302003219252859297939),(838,292764215503224854),(840,9408771827179080302737),(844,1148548760823390391),(847,127008962699471),(858,12953329760),(863,8486529200182671515712),(864,382848854179086342),(871,213856219611140),(872,4827785482278566801817606686490711),(873,216055242866692),(874,8322211925),(875,218254266122244),(876,139103322087612),(877,213858904293420),(878,222652312633348),(880,1148541614467506348),(882,126457259958377),(883,10000318492),(884,1139536058171293783),(885,572025874367619093),(886,140204712902869),(888,3252501),(890,140201558638782),(891,3350805),(892,3186967),(894,3252503),(895,3350807),(896,101167352037526),(897,8191327264457543008388),(898,100615448477828),(899,58035486826498557083877524),(900,3318049),(902,3219749),(903,3252517),(904,968378385838825650),(906,3350821),(907,127008761045158),(909,127008962543725),(910,53331213426705),(911,216057927548972),(913,217707194990636),(914,3689691127350883926025),(915,222105241501740),(916,224854020571180),(918,68726725025821),(920,109962438271113),(921,216060075294796),(922,222657145061452),(923,9150485846462888058962),(924,140203236532443),(926,140204712845505),(927,571992889958408224),(928,3350845),(929,3187007),(934,140202699505868),(935,15369535661),(937,3219781),(938,30226466255621554296102916),(939,9150598488138068787264),(942,125350030417940),(943,3252551),(944,3285319),(945,3318087),(947,3837138962656239099909),(949,1148541614803247264),(950,1004359347591594057),(951,490947890425143316),(952,3320778767723590647824),(953,3318097),(954,123709689569486),(956,8449626715836416032917),(957,1139536614034776228),(958,3318111),(959,17531453724441157293981700),(960,463922444504784918),(961,1139534415280136349),(962,17114521772),(963,981896882443124862),(964,140202833862860),(965,1026930674324283433),(967,125907840344228),(968,4685909891720541642807),(975,846774597487075396),(976,9408969986663806894228),(977,101166076821651),(978,9408668240540568223894),(979,4058752127205888040982),(981,1076416942569087049),(983,1013428677844246688),(985,68725181653069),(986,3800452665382795665449),(1003,8412417925680926089244),(1007,569512871704852527901645709457),(1008,15101255800),(1010,4058752127208975163439),(1011,125355600846953),(1012,8302016736649750872224),(1013,1013430876934693071),(1022,15101075640),(1031,486445391383535689),(1033,8302034753247484936352),(1037,69827377619015),(1039,1013430327178862752),(1050,1139534415682797773),(1051,8486529217774857560160),(1054,9335092958719668560078),(1055,9371981942711529709673),(1056,139096341798996),(1057,1148555359772344495),(1058,68916926151808524284928198),(1061,140204511649982),(1062,101166680875141),(1063,104465954168982),(1064,69827377741886),(1066,572017631520391230),(1067,68726725189700),(1068,77077138351539348720222353),(1069,1148536116775346377),(1070,4464575975085928947734),(1071,463922444504735766),(1072,140203706269907),(1073,126459139006569),(1074,831925025839625061987854589985),(1075,15101321420),(1076,1130524467246309524),(1079,5839167508),(1080,846764701413171340),(1081,1013428127551529110),(1085,12953575596),(1086,495453140528439366),(1087,119305065365576),(1088,119305065463880),(1089,140204712886460),(1090,9408875425917187055816),(1091,9408695258289840373905),(1092,140204712960220),(1093,1148557009174143191),(1095,17114325164),(1096,468429892288585764),(1098,968384434159108228),(1099,12415664168),(1101,309517654139239919536956620844),(1102,1148541614803321040),(1103,999917878962102407),(1104,123709488177345),(1105,76473265944738765915865238),(1106,140203236507820),(1107,4648867771589668995111),(1108,387322213545590788),(1109,1013427027905683604),(1110,129754184032288),(1111,139103590645948),(1112,139104060145843),(1113,3320765255823988736044),(1114,102815344337044),(1116,103366442328211),(1117,117110606332051),(1118,4649142491166938611741),(1119,139104999932097),(1120,123709488275613),(1121,14363033724),(1123,121510330744989),(1124,972890232944377992),(1125,105015844151461),(1126,139102986543292),(1127,139101979811997),(1128,140203706155153),(1129,7969952819276588228755),(1130,1139511873076699284),(1131,1148544913740849359),(1132,67294276837966923028887300281303449604),(1133,69825498669118),(1134,139104194699472),(1136,1139534415481462938),(1137,2576106207235092483328596299292701),(1139,112713432170669),(1140,139103321989174),(1142,544994935452770372),(1144,1004420927826411592),(1145,14295408774),(1146,1017935026518900883),(1147,1031448574113202377),(1148,8523849788),(1149,16711622710),(1150,16845348924),(1151,2109625644049722315817837926858756),(1152,571992890495352870),(1154,564565947767651439914572292244),(1155,16711852233),(1156,105007051849766),(1157,314469716380293918000402497556),(1158,4095636601008770613294),(1159,743151116342337574),(1160,887266306565939270),(1161,14295408668),(1162,38387195238940657437827113),(1163,13429720633001222963220),(1164,140204713033950),(1166,16980091054),(1167,101167352021140),(1168,55531042127945),(1169,139102919516317),(1170,1139536614974398665),(1173,15905824890),(1174,486445941139349572),(1175,15905841277),(1176,101167351906452),(1177,10537312390),(1178,108313439338637),(1179,1139511873076510748),(1180,130855843389565),(1181,1071976571437711533),(1182,15973613741),(1184,68916741670850387210559620),(1185,139103590424753),(1186,140204578291884),(1188,8523849836),(1189,1031448570488660090),(1190,55531042054164),(1191,869298093920936096),(1192,14429986999),(1193,1148557009174233277),(1194,1031448570488660053),(1195,4612154448319676522569),(1196,314462765019928638537383469100),(1197,83017289097254),(1198,1017933926738911410),(1199,68727664648261),(1200,103366442541220),(1201,572025878663061551),(1202,1026930671908069381),(1203,1031425482019938461),(1204,136901479923860),(1205,1121514519011033236),(1206,4058752127206357917734),(1207,68726725189652),(1208,8389492787),(1209,12953559214),(1210,12685000861),(1211,8389287996),(1212,68725181546556),(1213,562985690569449504),(1214,139103590695076),(1216,101167016550548),(1217,71333560125763489279221905),(1218,136901815623844),(1219,136901949841558),(1220,314474552415622775944287592494),(1222,140203706245310),(1223,14966071328),(1225,77077470573094252705398845),(1226,105007051751446),(1227,10256777044790457065478),(1228,1652882090032988199),(1229,69825498636320),(1230,62870636653085369849487502),(1231,7674624745370176069774),(1233,1126024165952250003),(1234,140203706269883),(1235,8080633274370245238932),(1236,1013431976379195542),(1237,4649007398023202455628),(1238,1783494176277905440),(1240,972895731307806868),(1241,117110606168211),(1243,136903627808952),(1244,4685909879624235933725),(1245,1148557008301646014),(1246,136904298913976),(1247,140200686059680),(1249,136904298897592),(1250,110510717673609),(1251,1148555909058379977),(1252,8523409190731657134287),(1254,8486515701484524347494),(1255,3837377677628094578708),(1257,139103590645924),(1258,12953510048),(1259,140203236565127),(1260,68727664844877),(1261,38387490413869084560539692),(1262,53332421566486),(1263,136904298799288),(1264,1769592),(1265,65894427121817113412665477),(1267,3837197513300155637798),(1268,1013431976446255264),(1269,1013428677844271264),(1270,1013428677844263072),(1271,8302021240249377882269),(1272,463922444773285961),(1274,1121517267924459716),(1275,3837359656632313847816),(1280,1035937873579024425),(1282,139105000005820),(1283,463918595878494230),(1284,127008760733831),(1287,124807187726500),(1288,140204511650014),(1289,30575956024755575324993231794471624777),(1290,53331616145440),(1292,3837283095438514528273),(1293,15053106169081231933484),(1295,4058752127208035786790),(1299,4686035979864247746588),(1300,101167352111254),(1302,309512213788584212968776409134),(1304,584371778990724007074964283556),(1305,66497856797758229383905413),(1306,544992186539229222),(1307,463926292795432998),(1311,4503229787092090940668270696914985),(1312,463918596079820822),(1315,125909249663177),(1316,6936818032816577216652),(1318,69827377872958),(1319,9297978754048064987190),(1320,140202632265900),(1321,9298194926832661831741),(1322,1148539959025000470),(1323,3837386676580475330592),(1324,140202632134828),(1325,126451958226985),(1327,563017030140936269),(1328,905329638712156295),(1329,1148541614803321039),(1333,103366442500229),(1334,563009334029361188),(1335,6328060360181115262208229231664379880652867770237225066086404),(1336,6936804491227610914884),(1337,968389381893906455),(1339,1159778962943551258738346680586494669800939526),(1340,752158315597078564),(1342,1130522268155822230),(1343,495452590638030889),(1344,140199410892957),(1346,14429692051),(1348,1967609158813304191036119685701636),(1349,69825498669088),(1350,139103590703292),(1351,140204712845502),(1352,106115690905654),(1353,67103315556994605969236006),(1354,1026935627428962436),(1357,17114456257),(1358,139103724937380),(1359,3837386691973973729321),(1360,3837386693623241170985),(1361,990910679573217437),(1362,1139529467276443805),(1363,990910679573217413),(1364,122609976590540),(1365,391843407506776071),(1366,62871559003799854209179781),(1367,114357733138543),(1368,1148524020469465248),(1369,3837359656632179826705),(1370,106115624263830),(1371,4648867771589467684908),(1372,4648867771589669011500),(1373,564567156693471051244406833309),(1374,990910129817329812),(1375,990910129817329821),(1376,8191322743263783526545),(1377,8389099579),(1378,8389091357),(1379,1040453574210543748),(1380,118209782145156),(1381,69827176046639),(1382,76473265890680174606803006),(1383,129756332163183),(1384,8707800048278948495422),(1385,9150449855053761380500),(1387,4575283472122610548780),(1389,2361444477154332344336),(1390,69822948237350),(1391,1040453574143418569),(1392,13429792690594187280428),(1393,117110941868189),(1395,2039872),(1396,140202632290487),(1397,3837386676580274069545),(1398,3837386691974577856580),(1400,8389009453),(1401,563007134804648013),(1402,8389140539),(1403,140200686092433),(1404,1004420927289540672),(1405,468430992672219143),(1406,9408979005958091751510),(1409,3837386691975785865248),(1410,129756332302509),(1412,140203236393136),(1413,8707709976289488240677),(1414,127007486189734),(1415,140204712960188),(1416,968378385771675814),(1417,127007486189744),(1418,68010268680581851062206621),(1419,118479379365666524575940649),(1420,140203236507838),(1421,1040457422635442382),(1422,1148544913740849353),(1423,1139531664957341856),(1424,990910129817288852),(1425,905332389907144840),(1426,4612154448318535409705),(1427,572024229395554336),(1428,572025876515348512),(1430,125909249630341),(1431,1148555359436914878),(1433,990910129817288861),(1434,468429892288651341),(1435,28715308972093318854197292),(1436,572024229395554366),(1438,623989487689483388551901184148),(1439,140204712927439),(1441,932341890627543180),(1442,127008023109777),(1444,4021840617514677665836),(1445,16710795336),(1446,1139521219596877969),(1447,8389353532),(1448,1819489987478298665),(1450,4021840607618468773892),(1451,1035942826683719814),(1453,68726255362108),(1454,9408879931166014644374),(1455,53331481927712),(1456,12684615805),(1457,614085967522769794793001779350),(1458,292764215503298592),(1459,562985691509088288),(1460,1148548762098712766),(1461,7969961829224622252167),(1462,314465183056012789434441646124),(1463,6107603012),(1464,9335115471767049961629),(1465,140202632290476),(1466,468430992873914404),(1467,4021714505177957179396),(1468,106115624304785),(1469,463926292258414633),(1470,140203236368577),(1471,1139537714083315900),(1472,14631444681),(1473,68916741670855888258367620),(1474,1026939476592099475),(1475,76170591772475986719899784),(1476,139103590383803),(1477,563017030677864517),(1478,17114833111),(1479,572025878461554743),(1480,8522967772538641850423),(1481,1067410293070143556),(1482,139104999653550),(1483,140203236565158),(1485,138004683088070),(1486,1148548762367148230),(1488,140202632257693),(1489,68727664549917),(1490,1824027674583752780),(1491,1783495277937418316),(1492,101554380970543175994441744),(1493,436900846203641888),(1494,69827377504285),(1495,16980222109),(1496,1148536114828992690),(1497,77078245336349749439611014),(1498,53331481591825),(1499,12953534641),(1500,12953043068),(1501,999917328869679127),(1502,6788964826259919642692),(1503,981902929958609095),(1505,1139528917520556215),(1506,562985691710226461),(1507,118211795820677),(1508,8389492827),(1509,972895731106570441),(1510,1135037413527888044),(1511,972891882211819653),(1512,68916741666351189388239046),(1514,3837386668332997222436),(1517,69827377872990),(1518,140202162454711),(1519,1148556458747240655),(1521,140204712829133),(1522,936844940499099788),(1523,17114808495),(1524,959367887646474397),(1525,6493974569610130817159),(1526,116011094540436),(1527,292758717542432797),(1528,584376917884796161217611055268),(1529,3837359659931050475552),(1530,68725181480980),(1532,3837386693622905561120),(1533,1148541614467752086),(1538,68726255427661),(1541,311992023466418580665611681865),(1542,7674638256168252850309),(1543,1148547662855405744),(1544,1148538315999994054),(1545,1139536613296578748),(1546,631416522428858307262317821990),(1547,1076486768202145926),(1548,69825498570825),(1549,53332622712861),(1550,1013428677710028960),(1552,1031444175731146949),(1556,12684599418),(1559,125352446599209),(1561,30225949719762040749342724),(1564,15369781421),(1565,129757876101284),(1566,10219933115482406223945),(1567,129757876101316),(1569,100615448576132),(1570,12282159236),(1571,972895731307823254),(1575,4575283472122610548773),(1576,3837377684775725768740),(1581,129757473218736),(1582,131407143190700),(1585,53332421566496),(1586,68723839180832),(1587,1013431976379097248),(1588,52232909922324),(1592,140202632265903),(1593,1013431976714756297),(1594,8117540287063193264261),(1595,1013431976714305681),(1596,127008761307337),(1597,1148544913740783817),(1599,140202833731774),(1602,8523409190731657060485),(1603,140203706294462),(1604,17114456254),(1605,9335178530960543547549),(1606,8302025743848468717728),(1607,51682885427219),(1608,67625804152854),(1609,972895731106570390),(1610,9371648604316998533175),(1611,972894631594926228),(1612,140200686051463),(1613,292768063391268881),(1615,1148541614534819985),(1616,9408852906269715611783),(1617,999917878962176135),(1618,999917878962151559),(1619,1040453574143393927),(1620,16711950551),(1622,17114456236),(1625,4686035998007800373303),(1626,1139528917520589001),(1627,8191322758109539254407),(1628,14026547294),(1629,1130525566757953671),(1630,123709488177287),(1631,7674750846158937096327),(1632,1148541614467653792),(1633,1787976884513071108),(1635,702614872546328636),(1636,9408852908468806017232),(1639,12396648908482947579920),(1640,7674566190327542120583),(1641,1013430327178879126),(1642,1071983719337238694),(1643,8302034751047790600349),(1646,1787976332609732614),(1647,7563957791726800871560),(1648,2040001),(1649,140204712960157),(1650,140201625723056),(1651,2597141),(1652,8449613206687674122437),(1653,436884902144081949),(1654,140201692881072),(1655,569519521424225367597751271558),(1658,2039862),(1664,71637267500358471861739718),(1665,140199612096657),(1666,103366643876004),(1668,1139532216055480524),(1670,140203236311206),(1671,38386715538020300621275180),(1672,16711950549),(1673,981889732597473426),(1674,16980345006),(1676,68723503636517),(1677,16711868617),(1678,4058752127206894788649),(1679,463926292660953093),(1680,828762948495523990),(1681,1148544913942175945),(1682,140204712763580),(1686,1071983720276877513),(1690,77077802650529023699435670),(1693,6788964835605768478793),(1694,1139536614034833596),(1695,14966595681),(1696,16711950537),(1698,563003285440143392),(1699,8191178622027588354190),(1704,544996034964398118),(1705,544994935452770340),(1706,463926291520102436),(1707,1035953266741813289),(1708,1148538315932745878),(1710,16711606441),(1711,139102180974737),(1712,139101979844796),(1713,3800484190580187258921),(1714,16711876791),(1716,33539064520742),(1717,468430989786751023),(1718,4058752127208774099017),(1719,109957941485653),(1720,140202833592431),(1721,139103322218702),(1722,1013431976714739913),(1724,8117526774615044055174),(1725,4464575966839121977352),(1726,69826370822199),(1727,47832447107091),(1728,563017029335531597),(1730,139100570230931),(1731,1062972121566273712),(1732,1747451633954234372),(1733,53331213131793),(1734,3837215523849904463880),(1735,3209981182199673823236),(1736,9408852905719624155286),(1737,1013431975707672733),(1738,68727664549933),(1739,10256777048639016419346),(1743,1139540463332327612),(1745,38386900045993434027507756),(1746,4464566973385440542788),(1748,119311306784854),(1749,8486529194685113376822),(1750,136903760986196),(1751,17114833127),(1754,4685756755037546446876),(1755,14905261975772418277405),(1756,846777896022384774),(1758,999917328870719671),(1759,85768417058849),(1760,76473265962750964663812252),(1761,9408879935014238273736),(1762,210474894029341685010047090692),(1763,139102986592444),(1764,126113435359428612),(1766,968375087236694163),(1768,8449599695888791535749),(1770,572025878663061566),(1772,130857387704455),(1773,269898132273188613892830773280),(1774,4685909879623900274705),(1776,27204041026120537960800260),(1777,8117526774611486638166),(1778,4095636594410358423596),(1780,116561655931021),(1782,572008833883758630),(1785,38387232159450402621153321),(1787,4685936917166730846270),(1788,38387232159441056772317225),(1790,140204511600823),(1791,1004372540053184550),(1792,69827377856572),(1795,5839167556),(1797,88255422209552704338198532),(1798,572024229798355023),(1799,55531444805705),(1800,572013783632502857),(1802,3837377684775725506565),(1803,4464575992130506661895),(1807,1819524072808636460),(1808,4685972948712528855103),(1809,982955826473883111824445194263),(1810,563017029469773901),(1811,554003234286264358),(1813,240189082819664412155060797484),(1815,468430992672546863),(1816,1148555359436857534),(1817,563003284097843229),(1818,436884902143926289),(1819,8191322758105713942663),(1824,140204712927415),(1825,468412297619251205),(1838,563017030409134125),(1840,123710025187532),(1842,123709890871453),(1849,68726725025851),(1851,572024230267854903),(1865,1819484489450373164),(1866,77077211823232327721869353),(1868,1013431976714674336),(1873,468400752277233669),(1874,1783457341564592145),(1886,68724644683836),(1891,906210193720700407676339077161)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2754684 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8fc3e385e90375 0x26143dc896702b2 0x5e44ba81970c06 0x1f241558a290dce) (w 0x1ea405989871262 0x48407c826d0f96 0x1dc66841218216 0x180c27a82ad10ce)) (q (w 0xab62408081133e 0x25d442688b90019 0xab442783470c06 0x4e4010810b0242) (w 0x130406689808043 0x19c1a8826d003a 0x42e010860304fe 0x1f2c49889c30199))) (q (q (w 0x8406f827f0216 0x1efa085c0df109e 0x1f1c3f38121939e 0x2b1c0ac817309c6) (w 0x29ac4b081a5016e 0x1f3448e80930e0e 0x213c3e08603004a 0x158426087011452)) (q (w 0xd44136801d01c6 0x42c010827f00ce 0x28a46ae81a48127 0xaae059826d0556) (w 0x4a4039801f0265 0x180c383812b0246 0x270c150853b0692 0x3640068a6b1aba)))) (q (q (q (w 0x4ec3d489bd0556 0x4e41a8826d0f6e 0x1f2c059810b04fe 0x23b200fc0210126) (w 0x232010c5fb12be 0x1cc404c40738ac2 0x3dc09781ff1a26 0x11ac2b0808510e6)) (q (w 0x132c6b980728127 0x1f2c00e80e300e7 0xd44033801f056a 0x1edc09d87a904fe) (w 0x1464049840c8133 0x180c1a0808d0a52 0x38c15981390132 0x1edc09d87a90ac2))) (q (q (w 0x9fc1a88067003a 0x24e00f82b50f96 0x1edc0498bad0f99 0x632049c0670f9e) (w 0x1b9c0068975071a 0x158409a80450452 0x9b41578a8501f2 0x254017409981c6)) (q (w 0x5c4212841f041e 0x1b9c006840d022a 0x214076831100ea 0x4d40988ac1008a) (w 0x9b41578a8501f2 0xd54428409581c6 0x2542a086750d2e 0x9404c81250f52))))) (q (q (q (q (w 0x1f2c00e87cf0272 0xd44033801f056a 0x29f41b740958126 0x49c27c81e50096) (w 0x44411a847301d6 0x10342108077001a 0x38c13685710a6a 0x3664918315150a)) (q (w 0xa0c306825b041d 0x1d40ef83150b5a 0x1efc1f88ca481ef 0x2244006899d012e) (w 0x1f9c0ac817103f6 0x41c0578ad30f8e 0x3dc29a8085025e 0x1ea406c8ac100ea))) (q (q (w 0xacc09c826d024a 0xc5400e8a8501c6 0x1f3400487c10126 0x1f2c1a88067012a) (w 0x18ca004c01f056a 0x264301852d0c1a 0x7404a87cd0012 0x19c09c83510f96)) (q (w 0x26049801f056a 0x7607480bf021d 0x2db200fc47b11b9 0x1e7a033cb271516) (w 0x78a049c97905ca 0x15c4652409589da 0x26609287a8812f 0x278a05fc14d14c1)))) (q (q (q (w 0x389436a40c7818e 0x3a60f984f281b3 0xb7a07bc61d0fc9 0x100436a41078be2) (w 0x43e10b85b28217 0x6c2092c3070411 0x51c08c41278bca 0x4a60a388588233)) (q (w 0x10ba095c6a3035d 0xebc0fe41338be2 0x6262f5818882e3 0x1ee20c6c2530f71) (w 0x5943dc41af84aa 0x6c612287b882cb 0x1ee20efc25d0f71 0xaf43dc41e38576))) (q (q (w 0x7f613087b883f7 0x1ee20ffc2490f71 0x71c3dc4209848e 0x1ae03587b8838f) (w 0x1ee2032c0650f71 0x18c3dc405f80be 0x5ae0b587b880c7 0x1ee211ac2b30f71)) (q (w 0x64c3dc41918322 0x6560ca87b88327 0x1ee20cdc19b0f71 0x5a43dc41998332) (w 0x1a603487b882d3 0x1ee20e1c1c30f71 0x65c3dc41c5838a 0x91616087b8832f)))))) (q (q (q (q (q (w 0x1ee20e6c1cd0f71 0x74c3dc41cb8396 0x73e0e787b883a7 0x68a0d3c1ab034d) (w 0x6ac0d241a38356 0x5de0d58176834b 0x1b2123c1ab0589 0x185c36a406d8356)) (q (w 0x9262fc89708357 0x2c8a129c16d0b75 0x89c0d1425580d6 0x2f461e8036844f) (w 0x25e40ae80a905e2 0x2244707894d1242 0x10ea054cc0506f6 0xa6c14f82670436))) (q (q (w 0x10c45a782148437 0x25244d542158b02 0x8542be425d9792 0x39dc72e821a84c3) (w 0x2e6a10dc6750646 0xef2155ca110c46 0x1e2156c65d018a 0x46c44781230622)) (q (w 0xfa426a4079818a 0x7ec1b4412389b6 0xaee05987c88567 0x79215ec1af03a9) (w 0x1032160c1af03fe 0x163c4f68c67079a 0xe4c2df42c589ca 0x32414942df8c0e)))) (q (q (q (w 0xbe642087cc8527 0x3ba1a0c8c718e9 0x216c1a08c110a3e 0x14c41c984bc81df) (w 0x194c48486cc868f 0x60c68e8a9f0c32 0xf0c0cd85e08693 0xe3615f866c86df)) (q (w 0xa221c9c3991361 0x144426c43af9852 0xef66ff8a3e8763 0xa6065802912d1) (w 0x2a1e1c043188d 0xfc1e1400b8046 0xfe0b6891e8047 0xf0e2648435098d))) (q (q (w 0x7321e6c05f17d5 0x16da111c2a70446 0x38bc59b4325864a 0x276c35d887d17b6) (w 0xb621f4c6750b32 0x304c284869f04f6 0x181454e859d115e 0x110c1b543f18612)) (q (w 0x10066c384da86d7 0x97c20fc33f0565 0x247420d8842884b 0x1a0c3058d250d4a) (w 0x103431585688837 0x10be23e841b123a 0x203c5ba8aed189d 0x188c1b744358b32))))) (q (q (q (q (w 0x3a542a087b486df 0x30842988b208877 0x10ee1d4843a88d7 0x72a239c5690819) (w 0x2e540c984af0046 0x1974137800d0d52 0x26cc14782870196 0x8e12f830903f6)) (q (w 0x1c5a0c9c36b0801 0xc2435341cb832a 0x11de0c1896c8803 0x200400082010fe1) (w 0x4ac546897c8403 0x181429e412b82da 0x18240d78648895f 0x132e0b685be898f))) (q (q (w 0x13ce2af8ca119dd 0x142661086070995 0x28d443e8999024d 0x146649e85c28a23) (w 0x13ca28fc6231612 0x13742d286cb089a 0x1032226c55f0922 0x31fc36484f38d12)) (q (w 0x21846c845298abe 0xa7c1d18619019e 0x157c0c18e9508ee 0x1f2402887be8a77) (w 0x2c2420e861480a3 0x14f6311873904be 0x1912155c55f0555 0x10342a8c4750c1e)))) (q (q (q (w 0x1fa21e2c2ab078a 0x5442b7c7af103e 0x13742b7458389ba 0x161e40f8e608adf) (w 0x163e0b486091875 0x16b660e85870b25 0xa2a2d7c16512c1 0x39438045b182d6)) (q (w 0x16ba072c235032e 0x1122189c2350626 0x143f945af80ea 0x305c26945b38fe2) (w 0x1b24365865b1976 0x17e41b984ca8b6f 0x172620d840c8997 0x13e43e1847d110a))) (q (q (w 0x2f722e5c0050cce 0x243dd45d1846a 0x2f2426587c68bc3 0x144d58e0f16de) (w 0x16042be84311a8a 0x1d3c3c244cb8f7e 0xb9405b80a68bd7 0xdcc6f48979094e)) (q (w 0x5e00b8440814f 0x31444a685fd15da 0x3014707833d0b32 0x29c2f587c706f6) (w 0x4e413f87bf0f92 0x1f0c35787cd0996 0xbea220c0050b96 0x9944b8809307b6))))))) (q (q (q (q (q (q (w 0xd7c11b82130532 0x10c450d87290642 0x15f46a28c650b02 0x1b94220421395ea) (w 0xbee5a4889a846f 0x8de3de82370f81 0x17aa220c3750a7d 0x8dc3e244cb86e6)) (q (w 0x172e72087cc846f 0x18561eb8b3f1ae5 0x11f43068d730d59 0x79416d88e08c2f) (w 0x1b6430b862b081a 0x185e4dd888b08fa 0x1bd2319c2e50f9a 0x2e343e6465398fe))) (q (q (w 0x1a86042840c8ccb 0x1064206846919d9 0x28c42f5441982da 0x6be0b281af0c12) (w 0x1d3a2e8c5d10f75 0x25dc4bc850706e6 0x5c3ae45078f0a 0x383c2cc889115da)) (q (w 0x5e3e3837b180a 0xbbc00b81af0f09 0x19943e4850705ca 0x1a2424b8514802f) (w 0x5e00b87be835f 0x8dc00b85590f09 0x5e11b83350f86 0x1f0211bc55f0c29)))) (q (q (q (w 0x35c413e4017802e 0x5c3de427d8636 0x141e39e87cc802f 0x13e419f85730b6d) (w 0x1f3228ac0170cce 0xc1420f455991d2 0x157c5b9801704be 0x1b3200bc0170a2a)) (q (w 0x1b9400245158c32 0x5e3e080170f86 0x173a268c47b09a1 0x143e145cf8f36) (w 0x1a8e13086d48c2b 0xaf2352c3350f85 0x38409142bd82ca 0x9c41298b2d001a))) (q (q (w 0x2dba091c6610cc6 0x160421889ab0996 0x143578d450afa 0x11fc03583308997) (w 0x4e413f86a78132 0x173a265c7c70996 0x2fe44d687290ebe 0x319421887c90b32)) (q (w 0x141e8857d0b02 0x1eda2e7c6af15ea 0x173c09c813f0d4e 0x5c3e286650996) (w 0x48c1b980928997 0x1ef2049c16d0bd6 0x48e00287c30996 0x16e41b986610f3d))))) (q (q (q (q (w 0x16e62fc84cb8b7e 0x2e8a2e7c4c70f09 0x399406787b714aa 0x1f1c5ef85990966) (w 0x31cc23d87cd0b9e 0x2e342e887c90abe 0x48e09187bd002e 0x25d2259c2d30d35)) (q (w 0x5b404582230322 0x1f0a2e7c23504da 0x24a091c0050246 0x1f3409188630ae6) (w 0xae2049c017171a 0x20aa15cc97906e6 0xce467185d18bca 0x4e435346a982de))) (q (q (w 0x5b43e287bb0426 0x6401e46a78b42 0x1aae0858e0710de 0x36ac35585d11059) (w 0xf4435386ad906e 0x173c43146a781f2 0x5c35487cd0d4e 0x17422e7c0930246)) (q (w 0x3a60b7833901d2 0x9fc3e282130f75 0x5be3e685a102da 0x84e178813f04c1) (w 0xf440b788370d5a 0xb94351416f8f9a 0x2404587c50f86 0xbc43eb8a5284c3)))) (q (q (q (w 0x98441b857d042a 0x3a43e6816f0012 0x24c09180170b9e 0x264c15c416f8f7a) (w 0x1e3c3c4826b1502 0x3a40b684c70f9a 0x27342f2882b08f6 0x48c049816f066a)) (q (w 0x752049c7c1002e 0x16e2074c1df00d6 0x10743a6412385ca 0x25cc18c862b18e2) (w 0x1094183830919ca 0x24c10ac25f02df 0x235c3ba4017802e 0x157c50886590a3e))) (q (q (w 0xe9420640938e72 0x2552130c6230ad2 0x11ca18cc59d02da 0xa2a19cc47d0836) (w 0x72c3bc81e504de 0xe962ce823b02da 0x340b5822312c1 0x8d40cc8dcd01ca)) (q (w 0x106e00b87bb04da 0x1a603180690019 0xce631183390f99 0xeae0e586590755) (w 0xedc1788457006d 0x24844a689790916 0x1f1c2f8837b12ae 0xc6425f85c10f7e)))))) (q (q (q (q (q (w 0x2da40678994876f 0x2c740bc857316ba 0xce431183b719aa 0xede00b841b0f7a) (w 0x74e0ff819503a5 0x3520ffc3b70f89 0x35613682350332 0xf66c789dd0079)) (q (w 0x1aac09f82f10d45 0x106e6d787cc876f 0x9dc0064425802e 0xe440e58c7b03ca) (w 0x167411d816d0716 0x3543dd427786de 0x2a242c040d5802e 0xe4600283db07aa))) (q (q (w 0x205401e85a70e59 0x381c43789650722 0xf618c87c3000a 0xf41e883b70f85) (w 0x109400b81ff01aa 0x98201ec7c50f7a 0x35612f8623083a 0x17e434d82e5083d)) (q (w 0x188c31d86410f9a 0x5c01e81fb04be 0x17c070804e807b 0x1722027c3c90336) (w 0x71c1d241ff967e 0x1ce45cb841904ee 0x4e408884b2838f 0xcd4333875701fe)))) (q (q (q (w 0xb5c23a863f0bf2 0x2f34425820d05b6 0x24f428f863f0582 0x2f7c2068475083a) (w 0x24c0ff87cd038e 0xf400b86230e72 0x5e00b803d0a7a 0x1f0201ec18d0b5d)) (q (w 0xb0449d4017802e 0x159c4d288a5173a 0x8ba07fc7390c46 0x6541a680830412) (w 0xe8c1a440838c62 0x44626a84d90cb6 0x14520c6c2290349 0x60c14f87a70636))) (q (q (w 0x7fe6e484a2838f 0x3160628a330519 0x71c1d1865b0741 0x444067855f10ba) (w 0xc441e541118abe 0x8be137895c838f 0xc540b986131305 0x17b4271811084ef)) (q (w 0x9a424586568223 0x15b4076811885af 0xa741338ab68233 0x1140c642db853e) (w 0xc663b381be831b 0x1f3214bc2971c45 0x2a3c3e6434995fa 0x1b5418d87c3069b))))) (q (q (q (q (w 0x1fe469187f68723 0xac3e343a18fde 0x5c1dbc5f314b6 0x4c1ee8b768793) (w 0x6ec0df8b6f1792 0xcb421882191356 0x16046328d450afa 0x1abc57a87bb0012)) (q (w 0xe461c884bf002e 0x17dc2f983c90741 0xe4600b83910bda 0x16744c683bb11ed) (w 0x1fbc3fb86230806 0x17b42fb85f30ff2 0x18521ddc0170b66 0xc6c1c883bb076e))) (q (q (w 0x1ffa1c8c7c5002e 0xede25588071a46 0xeee5748d3f13a9 0xe441e4c7bb0f7a) (w 0xc6c1a643918f8a 0xf2e2418d88869b 0x4c1e582ef1a31 0xf566bd81830376)) (q (w 0x16021edcae112f1 0xd546a2857d0a16 0x120c394878d07b6 0x1f2220cc321063a) (w 0x10646ca86731c62 0xe441a6831b07aa 0x385453743d5802e 0x2dec2cc8a350c72)))) (q (q (q (w 0x17220ec18314fe 0x16a405e81c10006 0x25e434d8ea3027e 0x1bbc3718bf506c2) (w 0x390c16b80bc8007 0x2dbc33b8c690b46 0x160421888b304ba 0xc17883550afa)) (q (w 0xc8418e84830dde 0xdc4001caf30152 0xe441a684bf07aa 0x3354478405d802e) (w 0x5e43e48623165e 0x1abc05e80a5053a 0x10541c387590dee 0x4fc32786730032))) (q (q (w 0x36545fa89790d36 0x17cc20c82ef18ca 0xd3402e85ed0bee 0x1761c880170636) (w 0xc7438f8b170795 0x338c3ea434d8642 0x18e41b0882b027e 0x6ec009834d03e2)) (q (w 0x1f342f68d7b0306 0xc6c35786d50692 0xd2602e8391002e 0xe00280030831) (w 0x6ec5408179110d 0x1ec40fa87d51a06 0x3194170869b027e 0x1400181e705de)))))))) (q (q (q (q (q (q (q (w 0xe441a4805d0636 0x2e5c4154003802e 0xa741e18179105a 0x1d6437b80bd014a) (w 0x6420a8755070e 0x1a6c09f864f0c9a 0x36545fa8979169e 0x17cc20c82ef18ca)) (q (w 0xd2400185ed0bee 0xe1c8801700ba 0x1f0c54785071019 0x176001831b0daa) (w 0x113a1a4c0331151 0x2d5436d871506fa 0x193c33c878d0f26 0xf6c34d89771d46))) (q (q (w 0xd365fa869712f2 0x333a1aac91712dd 0x1b3c46c8d4500a6 0xbd41aa80b90202) (w 0x1c3c3b987930e76 0x58c38587130e2a 0xb2445381bb037e 0x3a8c253434d869a)) (q (w 0x113c55b43719c86 0x1a6c32786790b52 0x25ba1bec69712f2 0x29414e43cb8ede) (w 0x339c05e43d584d2 0x16a45b7441985ea 0x1604218825d1356 0xf5420c81010afa)))) (q (q (q (w 0xb2445381bb0796 0xdc41a68af306fa 0x1640a1858084bb 0xe1c05c814387ba) (w 0x1d2c3a986d30e12 0x7040c0832b0e8a 0x1a6c20a81f50376 0x7641b88bf512f2)) (q (w 0x1ecc2aa418183ae 0x50c1a6c38707fe 0x1d2c3a987090efa 0x2f2442b832b0e8a) (w 0x7c417981f70382 0x75c0ec83710302 0x56c2fe8a6c8287 0x2d520a1c25d0286))) (q (q (w 0x2fd44bc869b0032 0x4040478ba88303 0x1cec1aa82f50206 0x1c5438787730f26) (w 0x17dc0db81630e26 0x2d54253408f8be6 0x2d544b8410392de 0xd246e2829d0942)) (q (w 0x23c0dc810307aa 0xb244538ab7043a 0x50c2fb85f30302 0x1e3405d8354811f) (w 0x6e2081c6db03ba 0xc5a00ac01b002a 0x5ec00a84a70022 0x604164808f0206))))) (q (q (q (q (w 0x460a185f30bee 0xe1c3a887430655 0x1abc4bc869b082a 0x5600b85f30bee) (w 0x1d2c3a9877d0699 0x2f2442b832b0e8a 0x12fc357801503ee 0x76400b85f30bee)) (q (w 0x644bc401583ae 0x6442b401b97ea 0x5400d81f712de 0x1abc25f81430022) (w 0x1740018391002e 0x202431787d88023 0x4042bc8541165e 0x33c6a287b30272))) (q (q (w 0x19cc555829d1866 0xb946bf869312e2 0x1abc0c088a716aa 0x17cc2fb85ed0636) (w 0x21bc7038019000a 0x193c5554015802e 0xf0c26480d9076a 0x1d4c3b08cc3070e)) (q (w 0xcac3a287490e8e 0x6400a81d903ae 0x381c2f685f70be6 0x1f0c002848710de) (w 0x1abc001805d0022 0xe3e28391002e 0xc6c008c9bb0f99 0x172c3f9405d8006)))) (q (q (q (w 0x176001833500ba 0x1c543c986010d25 0x6ec0df801302c6 0x1a5c174832d0432) (w 0x19cc02e80170d5e 0x1b24344840d081e 0xc18d8c7f0abe 0x23e1fa8a528027)) (q (w 0xba419682191aa2 0x1034009868f0d2e 0x19cc34486190c46 0x1abc2af86c90d96) (w 0x17418d800318fe 0x19cc16986968027 0x159c3298dfd07ea 0xd4400183350636))) (q (q (w 0xcd402e80130fe6 0x146419740138006 0x17623d86231096 0x1f0c2af84170f79) (w 0xc009833501b3 0x192412c87bc8027 0x1a4a080c60f08ea 0x23a081c40f0a7e)) (q (w 0x1f3434b810314fe 0x188c3398689081a 0x157c36586c90c32 0x1f0c00b8c7f1376) (w 0x23e18d831d0642 0x201c1238173050d 0x1a5c1728b050522 0x19cc32e80170cce)))))) (q (q (q (q (q (w 0x1a24206860f08ea 0x157c5288c7f0d92 0x2942081c3350f86 0x1b24344840d0202) (w 0x31fc19a87c30abe 0xcd4009808f0203 0x2802009c31b0006 0x24c3648d57138e)) (q (w 0x23e63f80170abe 0x23c4e6805d1021 0x17600b85ed0bee 0x79c3e1855f14a1) (w 0xc19a805d0026 0x17841af40038636 0x23e3de80030027 0x23c3e283bb0f75))) (q (q (w 0xcc54981fe811f 0x50e1b88d7b0306 0x18641d180cf1a69 0x60c23b8aeb053e) (w 0x6de58c87c88303 0xc04780170302 0xd2c3fd41818ae6 0x2a441a587ec8373)) (q (w 0x60400180130d5e 0x186423b87c88027 0x1a0c00b89191422 0x275c11341c18ae6) (w 0x2a43e341d7972e 0x1f245ae81d70f7e 0x1f3409f82910286 0xc00b835f0382)))) (q (q (q (w 0xdc416e8573019e 0x4c00180170302 0x186423b41c18f8a 0x2ee43e688091232) (w 0x15cc19c80170d5e 0x12842d4872483b3 0x2e432789711b02 0xa640dd8a930946)) (q (w 0x35ec0c18aeb0286 0x50e19f88088173 0x188c5ae886116c5 0x76433380b90286) (w 0x2e606780170006 0xb7405c833f15f1 0x60400186af06e2 0x1f0c0e08013002e))) (q (q (w 0x1e143e14013800a 0x4e00981e7000a 0x2e634b81f70d25 0xd6c17286170371) (w 0x4600980030022 0x1f0a0a1c00906bd 0xa1a008c0050022 0x1a2c2ff82471196)) (q (w 0x11a431486c50cba 0x364c29481af081a 0x4e400482e5149e 0x5c333835f06b6) (w 0x442af868f06a2 0x59a008c0030026 0x15dc00180110286 0x18cc1ad40118026))))) (q (q (q (q (w 0x1f620a1c0130006 0x1b2c29486231b26 0xdac20641678abe 0x5dc2a882070556) (w 0x91c53582871196 0x75c508865d0d16 0x1f242af86230e72 0x14ec0a182f102ce)) (q (w 0x4e414883510cce 0x441ad82e506be 0x185400180170026 0x40419f87bd0023) (w 0x296c008c0130022 0x4744044013802e 0x17dc2f683a1076e 0x5a0a1c0170be6))) (q (q (w 0x112c279416794b6 0x2c645be84031096 0x6aa0c0c7ed0fee 0x15042a38b2f0ce6) (w 0x381c20183a3098a 0x6042558805100e 0x75c3fb4181890e 0x42c0c0834b0357)) (q (w 0x1f0c00b85f30bee 0x14fa085c1670286 0x19540a1c9711b02 0x68c14c82110c9e) (w 0xa445cb89d702f2 0x6be61780168303 0x1f346b482ef0301 0x6bc5cb8b0f02f2)))) (q (q (q (w 0xc1ad82e502ce 0x23c00b80110be6 0xf9c30382608303 0x5c2f987c70c46) (w 0x30fc1248298835f 0x1bd20dccb9702f2 0x201c5be833f1536 0x1b5470383730372)) (q (w 0x60400981af0f86 0x17cc001808f0522 0x1fe2001c0170022 0x17400b85ed0696) (w 0x23e0018011066a 0x6ac408847b0d31 0x17dc04786230126 0xcd402e80170be6))) (q (q (w 0x20aa047c0030022 0xa44009809303ae 0xc19a805d011e 0xe00b80110be6) (w 0x160466784571435 0x1e341ed83591a8a 0x1c9c36d87290ee6 0x1784667401195ea)) (q (w 0x30140548b510ee6 0x8cc11f801115ea 0x19943e280138472 0x1f1202ec003002e) (w 0x143e1805d0792 0x10bc587405d82ce 0x6063328614811f 0x3014054841d0f91))))))) (q (q (q (q (q (q (w 0x2bc411f82330022 0x6ae35780170006 0x193c32a82670285 0x2adc55c8ac28287) (w 0x60c6b581430532 0x23fc490414395e2 0x30142cc841d1c2a 0x1f240c18d6b0286)) (q (w 0x5c00186af0356 0x1740c087c5000a 0x8fc119801080bb 0x2d54167401195e2) (w 0x21bc70380150032 0x59c02e40158f86 0xf2202ec41b0033 0x17400180170026))) (q (q (w 0x2f405282dc8027 0x4fc1ac8bf50036 0x1dcc0548ccf06ae 0x1c8c3938c050de2) (w 0x8fc119801115ea 0xf4c3de401b95e2 0x5c009801b0f86 0x17400280190006)) (q (w 0x6d409940138f8a 0xdec4488e0f145a 0x42052cc050466 0x5c00180130be6) (w 0x2a6009810b00ba 0x2bc400881af0029 0x6402e80a90522 0x4c0d985f30bee)))) (q (q (q (w 0x463e280170006 0xcd43e187cd046e 0x1ce41e240138022 0x182462d40158c46) (w 0x83c03a87a88033 0xbc447e405d8622 0x943db86c90153 0x18242af840b00ba)) (q (w 0x4c11f87bb0dc2 0x5c00880030462 0x294001405d8f8e 0x1ea2052c0170026) (w 0x1efc23d84e3193e 0xc00b823f014a 0x1b8202ec05d0022 0x1fe440b88390032))) (q (q (w 0x17b42fb85f30126 0xc118801700ba 0xd4c60a405d8022 0x1f240c1853b0636) (w 0x5c02e80130abe 0x1ea202ec0110006 0x24c02e40a58496 0x24c3e4405d8022)) (q (w 0x5c008805d0bda 0x36402ec0110d4a 0x40a05ec011066a 0x14ec549831b1242) (w 0x157c00987c90306 0x1743e18017017a 0x402009c011066a 0x1f0c40b853b0636))))) (q (q (q (q (w 0x5c008833500ba 0x2022009c013017a 0x4c0888cc102a2 0x1743e18017017a) (w 0x2dca009c011066a 0x8c43de855f002a 0xcd402e87c30006 0x645b940158022)) (q (w 0x17b46ab8a011012 0x1f0c2af80150026 0x8c4008833500ba 0xe3e080170006) (w 0x277439a854708b1 0xc840b08723052e 0xb8471a8bb505d2 0x460a0897b047e))) (q (q (w 0x4e311833f190d 0x74200ac0e1196d 0x34241eb40179ad6 0x144200ccbe308fa) (w 0x38426d8af50746 0x16ac581800d0bfa 0x2ccc2cc8373072a 0x103428485310f8e)) (q (w 0x12443578285150a 0xbc41cb405d8006 0x382c3868794817b 0x1f1c1b98599024e) (w 0x3243578dd11666 0x1f1a007c00f0006 0x2bd463285eb0a22 0xf1c006800f095a)))) (q (q (q (w 0x1abc26a84db0746 0xc00c87cd0922 0x1a52007c42d150a 0xa341728b4f1bb6) (w 0x1e4366865d0ce6 0x1a345b3800d02d6 0x18a400780cf01c2 0x324542805d085a)) (q (w 0x1f345af80bd0f6e 0xf32007c0030032 0x21c206800d00ee 0x114c1e3800c80bb) (w 0x18a4236808507da 0x4dc14281fd00ba 0x3c09c827f0132 0x1eec3df87c90dca))) (q (q (w 0x3e3de87c50006 0x17603280710891 0x3bc44a88d3177d 0x1e642d84df0682) (w 0x2f600180190f99 0x35e413888f51679 0x167c44a88f300f2 0x7cc5e38ca309a6)) (q (w 0x6424884df00f3 0x3e03f8003001e 0x2cbc46b807b0819 0x3414682ad0cc2) (w 0x1edc542828512ea 0x329c3de88f30426 0x5943e680030922 0xeac31189a503ca)))))) (q (q (q (q (q (w 0xc00c800f01aa 0x23cc498400f8f8a 0x1ee06585b08033 0x39400c80dd001a) (w 0xc007826d046a 0x24c08d844c801f 0x3c0568bfb0ade 0x1f7c6de400f8006)) (q (w 0x24e10987b680ff 0xfb404340d58f7a 0x38471b40d9828e 0x51c19880d9001a) (w 0x124422a845f0f52 0x10c66f40dd950a 0x38400a84db081a 0x26468180d9001a))) (q (q (w 0xa1406e85810272 0x1ef410987b7150a 0x36605e80030922 0x2de43db8d8b0f51) (w 0x2dcc182833f0616 0x1e206cc7bf01b2 0x36424884df15be 0x1f1405e80030d1e)) (q (w 0x1eec74a87c880f3 0x325c28b840d1392 0x3c2fb88f3096e 0xe8c26e84911942) (w 0x1efc00180790b4a 0x13040018079015a 0x3e2b980790006 0x1a8404f40798f9e)))) (q (q (q (w 0x103204fc14719be 0x337c04f80bd88da 0x15c46a3409f83fa 0x38c2368085133e) (w 0x192c29b40d9828e 0x376706861b074e 0x15602a81850379 0x249204fc147013d)) (q (w 0x3792077c6111b3e 0x78c3354101842e 0x42e2b88ce88207 0x125c2b5807f1581) (w 0xfd4409407f828e 0x32088c5610296 0xfd4206412780be 0x1032099c14b0ed6))) (q (q (w 0x50e41a81170fd6 0x1ce444241618ac2 0x298c23d8475081a 0x8242cd41679992) (w 0x52419d836c8303 0x155c2ae84b4830b 0x2f2c1a0800c8357 0x137c24880c116d6)) (q (w 0x6ce235840c835f 0x1a4c24483751691 0xaba0dac4a3094e 0x11c6de8663031a) (w 0x14940d58142808f 0x14940b0418d89ba 0x36c422416189ba 0x38c02381348373))))) (q (q (q (q (w 0x5fc08781be8383 0x76604b800c821f 0x6ae2ae84090355 0x7520eec597153d) (w 0x26f20d4c1cd0352 0x157c16285b706ca 0x13d20f1c0b309ca 0x1fe2b5807f04b6)) (q (w 0x16b20f8c5451165 0x220a0ffc47b09d2 0xa1409942078606 0x231c12641338a4e) (w 0x792104cab11536 0x14cc10341818302 0x22cc33c8ba2840f 0x85e0328126841f))) (q (q (w 0x207c2c389e90819 0x1a6210ec4eb183a 0x1eea113cc7f0c52 0x24442df41038206) (w 0x131c0b4860908aa 0x2d6c10741698752 0xb0c4fb87a8841f 0xea42f783d1029a)) (q (w 0x9264a0800c8467 0x92e2a185471815 0x9663df81f30f8d 0x1f2a12ec7ab190d) (w 0x21942bc42618cd6 0xbf41e742878afa 0x15c400a429787e6 0x9ce1398802853b)))) (q (q (q (w 0x20c2100c2011049 0x329c006427384e6 0x156400087cc8557 0x147405e8d5e8003) (w 0x5345bc8b1f10f6 0x4464918110858b 0xb3e3cb8ba70cfd 0xb4e26e85250285)) (q (w 0x1cd216ec5610381 0x2d7c5458ba51756 0x3fc3e242fd827e 0xc0e38e87a881ff) (w 0xc2e22d8ebd07bd 0x1912188c69f1079 0x89c0eb43179972 0x89e6e184690a56))) (q (q (w 0x1864328876d0d95 0xc761d48a1f0ba6 0x27a139c2731051 0x180c588406b80d6) (w 0x28600180a08657 0x9cc19a80d30401 0x389c35c4201886e 0x209a0bfc61d02fe)) (q (w 0x5440ff42738006 0x21a4249812c83ff 0x149c27488ab191a 0x159c099412d8296) (w 0x35d45ef84988267 0xec2197c56703e6 0xe3c5df8571012e 0x2af425c851d0316))))))))) (q (q (q (q (q (q (q (q (w 0x103219cc49109be 0xbe2077c53501de 0x89431b43418daa 0x31e429a42258782) (w 0x28421a4c65f1b8e 0x10cc6d2434d8a3e 0x158c1a643539036 0x37b21a6c4a908d2)) (q (w 0x14b408843558b9a 0xce665a83388223 0x10321abc05707c5 0x276a1acc9a707ee) (w 0xef21b2c5b51c22 0x238a1b5c3230306 0xc6436941d183a2 0x35c01d86fb0472))) (q (q (w 0xa7c1d682670156 0x60c6fc861d1202 0xc8c2fb81f90c36 0xc6618a8c8a8473) (w 0x30841b8c22f03c9 0x8ec34f81cb04a6 0x1fc0d942538b3a 0x1fe071802b01b2)) (q (w 0xdb206cc7a30019 0x6ce2938307049a 0xbf44dc801706bd 0x1ef200bc32304fe) (w 0xc643db80170046 0x1f1437287c90cb2 0x634302825312fa 0x1efc00787cf02da)))) (q (q (q (w 0x1f3406987c303e6 0x394479803e802f 0x1f0c00b87bb046a 0x2a9200bc7cd01a6) (w 0x936064831517da 0x8d4136816d0445 0x9ec54e427f8116 0xaaa13dc6050622)) (q (w 0xaae24883990216 0x88449a809b02ad 0x3403681a5150a 0x704023804b16ae) (w 0x12441cc810b1b7a 0x9b4195860301c6 0x6941108192808f 0x16042b8801508aa))) (q (q (w 0xcac0238b210316 0x18141368491015e 0x42c651401581c6 0x32c00684910962) (w 0x2de416140478186 0x5640b981bd10f6 0x2814458865917e2 0x8e43de8309115e)) (q (w 0x181413d87c90306 0x3c3e783d101a6 0x7a41b4404b8bee 0x1eec19b89430612) (w 0xbf45f781a08137 0x5406480af8f6e 0x26c3de80090e7e 0x15dc00787cf07a2))))) (q (q (q (q (w 0x1f3402587bb0056 0x1f1200ac017006a 0x563e68015031a 0xc6200bc0c900fd) (w 0x11c2025c53310d2 0x32c1c94015802a 0x26e08f87ca80ff 0x274a065c4bf002a)) (q (w 0x324025410b82da 0x5600a87ca8097 0x19aa08fc4b10e9d 0x24543de4157848a) (w 0x19ac3e288fb057e 0x55c05987c91a22 0x5606580150f86 0x1bb44a984510315))) (q (q (w 0x1f3c3028b0f1112 0x2e2200ac7cd002a 0xb941ac40cb8602 0x51c2fc846d1c02) (w 0xb043d486410c8e 0x186c06488b504ea 0x2e8c52687b70c32 0x5412986750f92)) (q (w 0x4320c6c32302da 0x540d0c7c51182 0x1f0c3de818d0f86 0x283c02385bc831b) (w 0x23e42fc82e5051e 0x6340fd80151292 0x7920c6c16d0f86 0x1edc10880c9116a)))) (q (q (q (w 0x380473982f11bca 0x1f2461d858f0bf2 0x7bc42881890a9e 0x19d42d08259149a) (w 0x1ef4191801502da 0x1f120e0c18d0f96 0xa4c3db82d10ffa 0x6340e0835103f6)) (q (w 0xa320c6c01502da 0x24040dd826502b2 0xba40808de502f6 0x37cc47c81ef05ca) (w 0x7061918675149a 0x2d1465380870019 0x1edc3e487a9150a 0x19d45d182391c6a))) (q (q (w 0x21442a087c30922 0x9640d082118646 0x6863e180150b42 0x153c17889130381) (w 0x9642fb885111f2 0x68419180150b42 0x6860c687cb0f7a 0x2bac14f85411775)) (q (w 0x60c00a849110a2 0x541948a268443 0x1a7c58d425381f2 0x269c12982210f92) (w 0xd4406483070292 0x8862d082590bee 0xeb40558cdd0e45 0x2bac14f82990c3a)))))) (q (q (q (q (q (w 0x2ae0c185f7149a 0x6ec387805702c5 0xca456d87231af6 0x58e2fb81830156) (w 0x11c079c27101e5 0x1a7c61f82d90556 0x17e40b187c90b3a 0x362c4a480b9158a)) (q (w 0x19d43e282210f6e 0x168412c87c306a2 0x11e3e18583002a 0x60c5758e210ba5) (w 0x17dc3e480510752 0xb444b18a2680a3 0x3240d942219baa 0xdcc1fc87a88367))) (q (q (w 0x126425d808d0b22 0x94e24c8e990926 0x94c23486251271 0x156c58d42538bee) (w 0x12c42c942658aca 0xdb461d85bb0c7a 0x99412982810506 0x8843e286b50ffa)) (q (w 0x1442ce823b10f6 0x542d081f304b2 0x6843e5804706a2 0x23cc06c4047831a) (w 0x175c0e681d50082 0xc2a028c16d04be 0x1e543cd87330406 0x150c57583210c42)))) (q (q (q (w 0x1ed41d48a1f0a8e 0x190a06cc5f70306 0x2ecc33985c31256 0x275c0eb86230886) (w 0x63611d8dc30806 0xc2c34988bd0939 0x192c31087950e66 0x150c5758a9f043e)) (q (w 0x1ed41d48a1f0a8e 0x49a0d0c5f70306 0x21409b846d181a 0x1c743d4809f028e) (w 0x22d414287c50582 0x10342ba816d0192 0x1edc0648285068e 0xf4427b80150426))) (q (q (w 0x1f3c00787c5006a 0x142093c7cb008e 0x14609387bd112e 0x124c4a280f503c9) (w 0x159c6388499081a 0x1b940b4888f195a 0x5b416f834d0f92 0x3c3e1803507a2)) (q (w 0x1f2c02380510f9e 0x3d606c81a080a3 0xa4407a818d0f91 0xf443e7800f0f86) (w 0x11c00a87c5006a 0x1f2207ac0510f96 0xf443e182270876 0xa6c0bd8e92824f))))) (q (q (q (q (w 0x17dc0934169853e 0x3c02880f5006a 0x11e02387cb0f9e 0x14613880c30515) (w 0x30e207ac1fb0525 0x104c5a441278cc2 0x26a466981aa831b 0x65c13f41a189ba)) (q (w 0x1eec11a803f11e6 0x1edc00b87a8807f 0x1ef406e821304ea 0x7a43e487cf0f8a) (w 0xfc00783d1002a 0x1eec01587c3006a 0x94564884e802f 0x1eec1368017099a))) (q (q (w 0x68200bc7c3002a 0x137403f87bb1592 0x5e02387c3002e 0xbea03fc0470f75) (w 0x2d7c4bd8a5718c6 0x1ef420685e1085a 0x2b8c06483470bbe 0xea42fb80150b42)) (q (w 0xd4015803f0f92 0x1e9464c87048343 0x7a428187cf099a 0x1edc10987bd05a2) (w 0xd41e884f70342 0x1fc13684bf0f8a 0x68600a8017008e 0x38441bf8b291165)))) (q (q (q (w 0x5c61d48a5702e2 0x1f3c15781790639 0x9b4004897b02e2 0x27520d5c0250bee) (w 0x6ac3de81d78d6a 0x6ae01587c90aee 0xdcc1f081530585 0xf4406485270976)) (q (w 0x1ef20a9c3a90bee 0x54c0eb87b71746 0x281c6488541090a 0xea40d580cf10be) (w 0x6842bb80350f92 0xfc00a807f0056 0xff200bc017008e 0x1f2a01ac26d033a))) (q (q (w 0x3240e34017802e 0x11e3348016807f 0x1fe00b849f1b5a 0x2a8c54281d9118d) (w 0x49c01f40cf8922 0x2f9c32c822c807f 0xa1401f8a81195a 0x49e0ab8016807f)) (q (w 0x1ea20a9c5271545 0x87409c814f04a2 0x49c03f8cb30f8a 0x1d3a03fc017002a) (w 0x294464485c51842 0x306c67585410636 0x1f3c01f87b705e2 0x5427587c500fe))))))) (q (q (q (q (q (q (w 0x2b9c3dd8017008e 0x47c3014015802e 0x359462289871262 0x5c15a826d099a) (w 0xc546634015802a 0x5e30284cb05ca 0xfe15c81231291 0x1f3c19180170f9a)) (q (w 0x1f2c3dd87c10006 0x1f2a023c16d002a 0x17b45ea407f8006 0xde2458036823f) (w 0x19d46c086551201 0x2bd46ca86930a7e 0x16840c18e770c3a 0x1d92091c7cd0cea))) (q (q (w 0x2bec1d980d70dfe 0xa7c30d85c704d2 0x7e411c8df91202 0x36da093c3230306) (w 0x1cfc0e8419d85fa 0x4fc17e8b5f1516 0x1f345578a4c8343 0x29c38d89488357)) (q (w 0x29e2bb80150f9a 0x1842338571069d 0x3407780e10102 0x36144918147062a) (w 0xec208885480c3 0xb9c2c0854b174a 0x1cfc2be8db717de 0xc8c6df87b706ba)))) (q (q (q (w 0x5c0ba80608077 0xc8c1a8847f0356 0xc3e087cf0f76 0x2dc200bc7cb002a) (w 0x14d430284af0c4e 0x1f2434f823b014e 0x51c00b84f906d6 0x1f3c6ee87a90076)) (q (w 0x1f043e182470006 0x15dc00a87cb0f76 0x1ef200bc351008e 0x1046dc40478ef6) (w 0x23e40ea81cd05ca 0x5b43e687bd04be 0x5b400a8047112e 0x10600a80030f9e))) (q (q (w 0x103c07680890819 0x15045a48131026a 0x214459c88db01c2 0x5245428db5001a) (w 0x11e0fb867501f2 0x35ac3758d450a7d 0x7dc706811f1216 0x19d434b82eb1292)) (q (w 0x1034313837080c3 0x167434f8d2d0716 0x1f242f680608113 0x21ec02387b70112) (w 0x132c0ac817302ea 0x1a5c4a482e50bf2 0x1f3433a87c10f7a 0x5400187cf0b42))))) (q (q (q (q (w 0x1ef41848c12808f 0x1bac01b4047808e 0x35141ba845b1b02 0x2e42a281b51692) (w 0x17dc1bc8c191292 0x1f3433a87c10f7e 0xa6201bc0150b42 0x1863278e270d66)) (q (w 0x217435b83d90af1 0x1bec06b87a7053e 0x1b0402b83d50da6 0x17dc0c18055037a) (w 0xfc40ac87c91832 0x1f043df87bd0ef6 0xc3e78047006e 0x1f0c3dd8041002a))) (q (q (w 0xd0200bc7cb002e 0xc3dd87cf1966 0x34201bc017002a 0x121c43784a10176) (w 0x151c09f8c630b02 0xdc3e540419836 0xc1c30f899a806f 0x3a40ea80631b72)) (q (w 0x1ef40b6889704be 0x25242ec87c8808f 0x121c02385ed0942 0x1f43df80050682) (w 0x543e080030f9e 0x1f2c01b87bb002e 0x16042a2818c802f 0x252a01bcb270afa)))) (q (q (q (w 0x51c1984047941e 0x15e078800c80ab 0x1f63e680950cd1 0x1ef2044c0150f81) (w 0x33841728315192a 0x1f3400a8d3d011e 0x22436a87c300fa 0x1f600b8cf5002e)) (q (w 0x1bd2047c0971551 0x291c61c888f195a 0x5cc30484ca812b 0x19645f389751502) (w 0x1043e787b7012a 0x1ef468d87c30f22 0xf4467085a10f76 0x11a020c0170112))) (q (q (w 0x19d40b6824516c2 0x33843de8123002e 0x5c05987c90f76 0x1f400a87c10d1e) (w 0x5cc3048982808f 0x15cc3c28d031742 0x1ef43df871d0f52 0x1b2432c8c38812b)) (q (w 0x38cc18d85730f0a 0x13c43de80950f6e 0x11c3e7866919c2 0x1f400b8577002a) (w 0xbfc68240178082 0x11e36a87c28083 0x42c6b984690255 0x1f63e680170f8a)))))) (q (q (q (q (q (w 0xdac27182390f7d 0x465487bd0f96 0x5c00a87c50542 0x1f404486d50f9a) (w 0xa8411b87ce80fb 0x1f3400b80150f8a 0xfc3e7407d80fa 0x1f2c0b680150006)) (q (w 0x1f400b87c51952 0x55c3e5403f8112 0x1f1401f87c3066a 0xa5201fc089002e) (w 0x206c0f7865504ce 0x37e41918901064a 0x2562f686750306 0x28640878ac50881))) (q (q (w 0xb0c3db89490172 0x115424089ef0f52 0x27ac3d7840d0f7e 0x168435a89ed1142) (w 0x5400187cf0cea 0x1f1465487cb0bda 0x99c05c80aa814f 0x2ee33a81830532)) (q (w 0xdb402c8231037d 0x23e405c82e502c6 0x2ec18d83270d6a 0x1ef405384e30f7e) (w 0x17b43e78675012a 0x12fc65487cb0006 0x22403e80150b42 0xfc00b87c50306)))) (q (q (q (w 0x1f619a89e080b3 0x2562f783a91bf1 0x9ac52c81dd1871 0x29e2f783a90ace) (w 0x2543de82bf0ff9 0x1f444080a70f9e 0x1643e183350f96 0x22400b803f0f8a)) (q (w 0x5e00b87c4807f 0x5411d8c5d07cd 0x1f3430280cb0f92 0xba4177843880b3) (w 0x1f647c8851149a 0x293430c892f07cd 0xe92053c0150646 0x68a05dc015112e))) (q (q (w 0x3462ee8dd9129e 0x15041178d930819 0x18643138bdb03ca 0x3460aa830701a2) (w 0x103c52683290a7d 0x30fc1f3839b0c32 0x255405c85f902ea 0x3443db8ac51292)) (q (w 0x1a7c05387bd0176 0x1f3c3e1867509fe 0x8ec3e5834d066a 0x1643e480b30b3a) (w 0xfc04480150b42 0x46c2944017802e 0x146c5df8bce807f 0x32f42688b15001a))))) (q (q (q (q (w 0x2a142b0847b09c6 0x9144ef40598296 0x2ee0fd87fc814f 0xa2200bc0170f75) (w 0x9bc0f240d1860e 0x1f2c24787bc81af 0x3be139882281d3 0x3c63e580030f9d)) (q (w 0x1f3448e81910445 0x22c11a816d04da 0x94388410b802e 0x8d413687cb021f) (w 0x5c11a866b002e 0x266c078410b8216 0x5433383350f8a 0x22408582610f86))) (q (q (w 0x42e00b8009046a 0x97c4b981910399 0x22c0b687bd046a 0x2522045c10b002e) (w 0x152c2c54037806e 0x11fc321857d0c32 0x163471a82310f52 0x2439f84bf06be)) (q (w 0xf4404585ed002e 0xc41d9410b8c0a 0x8ac2a585d5034a 0x11fc321857d0c32) (w 0x8fc5a887a90ec6 0xac25f80090462 0xf4404585ed002e 0x132a08dc1790c0a)))) (q (q (q (w 0xd840dd82e502b2 0xc7c58881790236 0x18143e2810b0636 0x1f34004808904da) (w 0x42e00b808b0bda 0x1ea413b854109e9 0x163471a823116da 0x5c004873f06be)) (q (w 0x279c1b0411b8116 0x387c5888b5102f2 0x1edc08d831b063e 0x3745af81a10e6a) (w 0x38c3e287bf1516 0x2413685ed0216 0x1f243e6808b002e 0x3763e580170056))) (q (q (w 0x374085c01501e1 0x7c112857a81bb 0x2e5200fc0170056 0x35cc31681930cb6) (w 0x1ea4240808d0c8a 0x2362b08231047e 0x35cc32d85891925 0xc6c4578a0505ba)) (q (w 0x2341b0835f05ca 0xac045800901c6 0x7c0658605002e 0x42c06e87cd0d5e) (w 0x1f1433a8036803f 0x5c004897b0b42 0x52c16e40378116 0x1a5c17887b700b2)))))))) (q (q (q (q (q (q (w 0x22c00b802b004a 0x7c08580370cea 0x259c301401f8f96 0x69400b8015019a) (w 0x261c49887011452 0xad4045802b01c6 0x563e18017003e 0xac3e483330f95)) (q (w 0x7e044808b002e 0x5600b84cf002a 0x7c3e189510f79 0x5c2678015002e) (w 0x2f1c26f8702802b 0x4bc076809e802f 0x51c070808100be 0x3402e8086803f))) (q (q (w 0x1ea40fe8147003e 0x2e3c59c854104ea 0xc8c5d187b7150a 0xae12387cd0cea) (w 0x30c479808f002d 0xde19c84df196a 0x16617e867b19d5 0x17619187b71b7e)) (q (w 0xc5455d81470605 0xdc3df805d0a66 0xae00a84910056 0xfbc01b805d0f7d) (w 0x2f1c26f80ce80bb 0x1c4020818080bf 0x340b5884d00ca 0x9d43d48147003e)))) (q (q (q (w 0x214410885410a96 0x1edc542805f0f7e 0x1743e686751746 0x7e3dd83230056) (w 0xae191813f00b1 0x1f0c3e5801f0f81 0x2ce4080401f8f7a 0x2aea020c675149a)) (q (w 0x16600a83150a66 0x6200fc01f0f89 0x1ea200cc23501ca 0x1641b981471566) (w 0x1efc24885331666 0x1cfc5e187bf015e 0x5400487c70be6 0x28c0d787be80b3))) (q (q (w 0x84c72e8b290f6e 0x1cfc02c87cd0cea 0x38c00487c70032 0x7c3e587c1002a) (w 0x663de87c50f86 0x7e17b890d1af9 0xd7c2a58b350479 0x1661738c1b0b02)) (q (w 0x2fcc13c8435003d 0xd7c1ae858d16be 0xdec015832311b6 0x26e40158058803f) (w 0xae19188db027e 0x86c37b83830599 0xa944ed84050942 0x29346028b391216))))) (q (q (q (q (w 0x19d46ca869315ea 0xac19188db0f9a 0x2b5a02cc0150f8e 0x5645ba8d530702) (w 0x186466a81cf0f92 0x35a46be8b3902f2 0x8c413c82f70cfa 0x2641af835d0b1a)) (q (w 0xc8c46d806900d6 0x1f1c01587b7150a 0x85c04f405d802a 0x1743df801f0132) (w 0x2a1402c868f1246 0x643e3802b0f6e 0x372200fc7bb002a 0x3a8c14f81bf0066))) (q (q (w 0x1f459c890b02f6 0x84c6ca86930036 0x6e09383230cea 0x10ac0068cbf073d) (w 0x14d423c80770842 0x248c0a38b45081a 0x1ea43e48a85062a 0x49c00d87cd0076)) (q (w 0x7c00c849f1bba 0xfac471401b802a 0x6c3dd401f966a 0x11fc04c835e8037) (w 0x19d46ca8af50082 0x902015c7cd0356 0x7ac17b82cb14e6 0x2641af835d04f2)))) (q (q (q (w 0xc544918349013e 0xc8c3db8a8500d2 0x1172019c68f077e 0xd7c17682e70a96) (w 0x4fc4dc8c1b0b02 0x17942f8802b0066 0x236c3e388630162 0x30bc00a801b0646)) (q (w 0x6e3dd80150036 0x57c6cb86f90e15 0x224432a848b03ea 0xdec25084a7125a) (w 0x383c60283888057 0x6e00d87c48067 0x1f2a01dc54b08b1 0x1f3200dc7bd0036))) (q (q (w 0x8d41368937021e 0xc4c301404181ca 0x84c07187cd0552 0x10611a826d0082) (w 0xbdc157815b14f1 0x8fc71a82e10636 0x242be405984da 0x38d418f805880bb)) (q (w 0x1f1a02cc0090e7e 0x80c34b4065802a 0x1643b8407d8cea 0x17cc59a840500fa) (w 0x1742a5858100ca 0x2a2c39f80e301f2 0x160202cc3d10012 0x1edc2f98bef003e)))))) (q (q (q (q (w 0x1642bf854b0f8e 0x540048a8b0e7e 0x13542428920803f 0x15043e384f90f7e) (w 0x7c071849f00ba 0x6c00c8041002a 0x1f0c3e587bd0f8a 0x52443d83668033)) (q (w 0x7940d8801b860e 0xc1c0b2828904de 0x7e0fd80c901ea 0x10fa020c1fb0685) (w 0x59443d40598612 0xa3a011c02300b2 0x22ec479800d02d6 0x8e01187cc80fb))) (q (q (w 0x25c2b588c90819 0x1f40348895002e 0x2cf200bcbc71176 0x1244479800d01e6) (w 0x137c5b080168103 0x17ec2a283e8802f 0x13c34984610f92 0x1ea403e814d03be)) (q (w 0x362c17282f305d6 0x5c05887bf11f2 0x7c3db80230cea 0x540fd87c10f8e) (w 0x21ec0b281a8802f 0x5c00c401f8676 0x8e06480d0802f 0x243200bc0170f89)))) (q (w 0xbd40ed8d690306 0x236c35d84050e82 0x2e460c8db50bf6 0x17c3df88f91292) (w 0x1edc0e487cd0cea 0x13e00a83510f8e 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,15101075580),(1,17114497145),(2,66527433515093),(4,12281454625),(5,972895731307323525),(7,17114521721),(8,309516445471715248288376889361),(9,140203236532417),(10,229),(11,614085967264119010957757939752),(12,1117015865776136278),(13,869295894964830365),(14,990895282853224595),(15,69520355931342325545304104),(16,4612235524109293625421),(17,959372835851485341),(18,105015642398841),(20,1121514519010926725),(21,257522056721527193348384153640),(23,7231862353554092130437),(25,314474552637024242724348960830),(26,104465886994567),(27,139102651064521),(28,123708011126856),(29,572010484291862545),(30,62568294459168825069862952),(31,9408852905719221198999),(32,106114013265960),(35,14362312789),(37,1139540462594072733),(38,8781690634856899723441),(39,532378599313623220144744767516),(40,117110337732755),(42,1148532264726044808),(43,968376734155063428),(44,139101174480936),(45,257522661221307970811783872528),(46,100611824271425),(48,4686026994657909989414),(49,110510113611816),(50,100),(51,2576168106353267232478300077391904),(52,110510717607976),(53,981895230222639144),(54,900795251014271017),(55,309516445619338729477898477585),(57,9335065929423443378321),(60,14429438073),(61,959367887646138408),(62,959370087072055336),(63,17114792148),(64,623989487615691908653811548292),(65,1148544910317723688),(72,441397847418920998),(73,85770296369217),(74,38387195193896964582727721),(76,123154966519841),(77,14295171158),(78,7674638256168252833927),(80,1139528367697019001),(82,1148541614534762512),(83,136904298799144),(84,137997098426397),(85,172884214037697482434451957799257033244713),(86,123709488275657),(88,125357748330601),(89,2040039),(90,136903627808969),(92,8389607469),(93,15101075496),(94,119860794851473),(95,110513871790215),(96,117110270566547),(98,8117414167029421940869),(99,8043753310768690602117),(102,116558702747783),(105,139102516093015),(106,105563586273377),(107,12013912236),(108,20937876534425504383015261436434112553),(109,9335065932723656401095),(114,118209782013992),(115,563003834994483255),(116,123709487513664),(119,136353669955668),(120,16644735102),(122,959372834509135912),(123,4685941425715099918383),(126,37782400260717318534078493),(127,140203235475496),(129,16710549544),(130,139104865656919),(131,544994935318421577),(132,547235391754325861582085693575),(134,85770430816321),(136,139103322169501),(137,7084121750183130882103),(139,1139534415481471191),(140,1148538312040022161),(142,106115153993800),(144,7379166059376108929044),(146,936860885632655505),(148,9408830365177941754001),(150,1013427027636887700),(153,140202833780893),(155,9408839364680615092369),(161,9335065933273747882199),(162,2140043014223769698320),(169,1013428677710069917),(171,2039848),(176,139103322169557),(178,11611185192),(179,1148541614803321047),(180,14905248464973737566230),(181,11074052136),(183,1148528418851520552),(184,2576175536109455220022872522457120),(187,1026915284114505769),(190,8781690634858846077128),(191,4685941425714630090793),(194,869298093988110493),(196,2576175541247685173355517024067628),(197,139103053717710),(199,41374797489871347355100178566301098025),(200,100617059360808),(202,127005338427432),(203,100616522227752),(204,127005875298344),(205,127004801294376),(206,314466089123129643558559285277),(210,1035923583015108649),(211,1035927981061619753),(214,1040435979809603719),(217,8301994206005552218269),(219,140202632265830),(220,5132014198392018537763210515841225),(224,3002111095893194886914563761430569),(225,101716034101288),(226,91820295004200),(229,127008761045032),(233,1040432680737505320),(240,139101174431921),(241,9408960997608574746817),(244,12953526326),(246,17114833109),(247,563017027993190445),(248,314466089934844941142948429868),(253,12953526312),(255,123709353959617),(256,9335016339795132284992),(257,1842040971433844782),(259,1148557007496077469),(260,77076880182706103070728340),(261,1135037413527748797),(262,138554371768461),(263,2535551291548103375980555370070045),(265,68725986828317),(266,140201223004200),(267,80274080735272),(272,572025878663061568),(281,58336611111921685927370793),(282,12416639016),(284,314473343784946561245570850857),(288,69825297080375),(289,4685968447862754230310),(290,16711622696),(291,1116998273120780329),(292,68916741670850387210453124),(293,311992023466450110261653766217),(294,1139529467276066973),(295,990910679573004421),(298,905332389907144744),(299,106115355779217),(302,77077322891006340013678665),(303,12953460776),(316,69822679752751),(318,631417425950283949016290418743),(322,140202431127709),(323,101553347939360401355505729),(331,69521204585165703364550852),(334,118211594543239),(336,16980295892),(337,124807187726484),(338,2576175533993207837397064383651884),(342,138000320405637),(345,869299194305052712),(347,4464566955791106752548),(349,2039910),(350,101166680703016),(352,12483698728),(353,109960826789897),(354,9335011880180802617489),(355,1126004373065261210),(359,119688342164338246664437836),(360,4686035998007800365085),(361,1139534415682789589),(362,20272978535754455203817894705942085676),(363,549493036313665555),(365,38083524748825525051768854),(368,436884902009708561),(380,68177841807444),(385,79171347357761),(390,139102986444973),(391,139102986444957),(395,1071986465498210398),(406,4648863265240792809516),(407,1148556458545815753),(410,123703179010133),(414,563009333827903561),(416,8322490455),(418,12483698833),(425,38388007003773989236056132),(426,38387195238944507204976695),(427,38388006927200700539936773),(434,314467903544975824368878174252),(437,534855081420106551980911419433),(439,1148544912062472232),(443,4612154448320548937801),(450,11953868503918762827785),(454,16711876801),(471,828760197904179322),(498,1040449724912885926),(500,2576175536109455283082613892792364),(502,9408771810686204518533),(509,1139528367697559616),(512,139105000063169),(532,4686036001857030864941),(542,869299194305134752),(546,5152356030628971475908617729310921),(547,1013427027636887685),(561,1499256),(567,6936777507566152466566),(582,69827377741871),(588,123709890928846),(589,562985690300915729),(594,7674683292164526555269),(615,2039991),(616,1013430876867469472),(619,1040450275608510599),(627,140204444229792),(637,1135037963283595461),(638,136904298897591),(640,454910296507883556),(647,391853303446970375),(649,4464440855001540378631),(656,16980336797),(680,1071980420131061933),(681,1148519072331612183),(695,123709488275616),(703,85768417296449),(706,8781690626611434561671),(714,1013427027637182621),(738,17114554558),(749,292768063391244305),(751,986407079945412756),(752,4362518561),(753,139101174456477),(783,85771571437601),(794,1148557008301629623),(796,463926289976598566),(832,8302003219252859297939),(840,9408771827179080302737),(858,12953329760),(863,8486529200182671515712),(872,4827785482278566801817606686490711),(874,8322211925),(875,218254266122244),(876,139103322087612),(878,222652312633348),(884,1139536058171293783),(894,3252503),(896,101167352037526),(910,53331213426705),(913,217707194990636),(915,222105241501740),(916,224854020571180),(923,9150485846462888058962),(924,140203236532443),(953,3318097),(959,17531453724441157293981700),(960,463922444504784918),(961,1139534415280136349),(962,17114521772),(963,981896882443124862),(965,1026930674324283433),(976,9408969986663806894228),(1007,569512871704852527901645709457),(1008,15101255800),(1022,15101075640),(1050,1139534415682797773),(1055,9371981942711529709673),(1058,68916926151808524284928198),(1061,140204511649982),(1064,69827377741886),(1069,1148536116775346377),(1073,126459139006569),(1080,846764701413171340),(1085,12953575596),(1087,119305065365576),(1091,9408695258289840373905),(1095,17114325164),(1099,12415664168),(1102,1148541614803321040),(1103,999917878962102407),(1104,123709488177345),(1105,76473265944738765915865238),(1109,1013427027905683604),(1110,129754184032288),(1113,3320765255823988736044),(1114,102815344337044),(1119,139104999932097),(1120,123709488275613),(1121,14363033724),(1123,121510330744989),(1126,139102986543292),(1127,139101979811997),(1128,140203706155153),(1130,1139511873076699284),(1139,112713432170669),(1145,14295408774),(1148,8523849788),(1149,16711622710),(1151,2109625644049722315817837926858756),(1154,564565947767651439914572292244),(1155,16711852233),(1159,743151116342337574),(1166,16980091054),(1168,55531042127945),(1169,139102919516317),(1176,101167351906452),(1177,10537312390),(1188,8523849836),(1190,55531042054164),(1192,14429986999),(1196,314462765019928638537383469100),(1197,83017289097254),(1200,103366442541220),(1201,572025878663061551),(1205,1121514519011033236),(1209,12953559214),(1210,12685000861),(1213,562985690569449504),(1216,101167016550548),(1220,314474552415622775944287592494),(1223,14966071328),(1227,10256777044790457065478),(1233,1126024165952250003),(1243,136903627808952),(1247,140200686059680),(1250,110510717673609),(1260,68727664844877),(1261,38387490413869084560539692),(1263,136904298799288),(1272,463922444773285961),(1274,1121517267924459716),(1284,127008760733831),(1288,140204511650014),(1289,30575956024755575324993231794471624777),(1290,53331616145440),(1299,4686035979864247746588),(1300,101167352111254),(1307,463926292795432998),(1312,463918596079820822),(1316,6936818032816577216652),(1318,69827377872958),(1319,9297978754048064987190),(1324,140202632134828),(1327,563017030140936269),(1329,1148541614803321039),(1333,103366442500229),(1336,6936804491227610914884),(1339,1159778962943551258738346680586494669800939526),(1343,495452590638030889),(1344,140199410892957),(1346,14429692051),(1349,69825498669088),(1354,1026935627428962436),(1360,3837386693623241170985),(1361,990910679573217437),(1362,1139529467276443805),(1363,990910679573217413),(1366,62871559003799854209179781),(1369,3837359656632179826705),(1370,106115624263830),(1373,564567156693471051244406833309),(1375,990910129817329821),(1378,8389091357),(1380,118209782145156),(1381,69827176046639),(1382,76473265890680174606803006),(1383,129756332163183),(1384,8707800048278948495422),(1387,4575283472122610548780),(1389,2361444477154332344336),(1390,69822948237350),(1395,2039872),(1402,8389140539),(1403,140200686092433),(1409,3837386691975785865248),(1413,8707709976289488240677),(1414,127007486189734),(1416,968378385771675814),(1417,127007486189744),(1423,1139531664957341856),(1426,4612154448318535409705),(1438,623989487689483388551901184148),(1441,932341890627543180),(1442,127008023109777),(1445,16710795336),(1446,1139521219596877969),(1458,292764215503298592),(1459,562985691509088288),(1463,6107603012),(1466,468430992873914404),(1468,106115624304785),(1469,463926292258414633),(1470,140203236368577),(1471,1139537714083315900),(1472,14631444681),(1473,68916741670855888258367620),(1474,1026939476592099475),(1475,76170591772475986719899784),(1477,563017030677864517),(1478,17114833111),(1479,572025878461554743),(1480,8522967772538641850423),(1481,1067410293070143556),(1482,139104999653550),(1488,140202632257693),(1490,1824027674583752780),(1494,69827377504285),(1495,16980222109),(1496,1148536114828992690),(1498,53331481591825),(1499,12953534641),(1502,6788964826259919642692),(1506,562985691710226461),(1507,118211795820677),(1512,68916741666351189388239046),(1517,69827377872990),(1522,936844940499099788),(1524,959367887646474397),(1532,3837386693622905561120),(1533,1148541614467752086),(1538,68726255427661),(1541,311992023466418580665611681865),(1543,1148547662855405744),(1548,69825498570825),(1549,53332622712861),(1569,100615448576132),(1585,53332421566496),(1586,68723839180832),(1593,1013431976714756297),(1595,1013431976714305681),(1599,140202833731774),(1602,8523409190731657060485),(1607,51682885427219),(1609,972895731106570390),(1613,292768063391268881),(1620,16711950551),(1625,4686035998007800373303),(1633,1787976884513071108),(1643,8302034751047790600349),(1647,7563957791726800871560),(1648,2040001),(1650,140201625723056),(1653,436884902144081949),(1664,71637267500358471861739718),(1665,140199612096657),(1670,140203236311206),(1671,38386715538020300621275180),(1674,16980345006),(1677,16711868617),(1679,463926292660953093),(1680,828762948495523990),(1693,6788964835605768478793),(1696,16711950537),(1706,463926291520102436),(1708,1148538315932745878),(1712,139101979844796),(1713,3800484190580187258921),(1718,4058752127208774099017),(1719,109957941485653),(1721,139103322218702),(1724,8117526774615044055174),(1726,69826370822199),(1727,47832447107091),(1733,53331213131793),(1734,3837215523849904463880),(1745,38386900045993434027507756),(1748,119311306784854),(1750,136903760986196),(1756,846777896022384774),(1759,85768417058849),(1760,76473265962750964663812252),(1776,27204041026120537960800260),(1777,8117526774611486638166),(1778,4095636594410358423596),(1787,4685936917166730846270),(1799,55531444805705),(1802,3837377684775725506565),(1803,4464575992130506661895),(1807,1819524072808636460),(1813,240189082819664412155060797484),(1815,468430992672546863),(1817,563003284097843229),(1818,436884902143926289),(1838,563017030409134125),(1842,123709890871453),(1851,572024230267854903),(1874,1783457341564592145),(1891,906210193720700407676339077161)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2754684 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x124445f829d0315 0x62c466840c80bf 0x124402f8685053a 0x117c3d4405f8612) (w 0x183443d858116f2 0x5da043c3090802 0xc3425d802d805a 0x1a744564089802a)) (q (w 0x1a1c1468bb70112 0x1efc18480870cba 0x2c7c29782c4810f 0x124404381390c3e) (w 0x17c47980370612 0x29da01bc04f01f2 0x1f245bd859902fe 0xc444f84d70a82))) (q (q (w 0xf445e384df0102 0x272018c5f30922 0x1c1ce8a950846 0x1adc18b4007802a) (w 0x1f2453f80ab0c32 0x19d434985fd0bf2 0xca46f2405f8f7e 0x265a040c85117b6)) (q (w 0x5ec56582990a26 0x2e944598d0f02d2 0xb3c37e80810a8a 0x1ea4131805f0b82) (w 0xc43df8d8b1832 0x1a4c56285fd0bf6 0x3e401b87cd0cea 0x5400c87c7009e)))) (q (q (q (w 0xde4a887ba8063 0x5c00c87c10062 0xaf400d40178f8a 0x7ec542806904be) (w 0x2a2c2a280fc8037 0x11545678a4c8063 0x187c01d85811a1e 0x1f241df82550f52)) (q (w 0x97c2fc803107d2 0x30145de869306e6 0x7ec47c82f305d6 0x543db86750f8e) (w 0x18c0cd80408063 0x72c02b81e48077 0xa3c151816502d6 0x13e0ca83e48083))) (q (q (w 0x19d405b8b8b094d 0x25cc02080150f8e 0xc4431803b009e 0x540fd87cd0036) (w 0x97c00f80588037 0xaf200fc29103f6 0xec43d81651b72 0x7c18481fb00b2)) (q (w 0x6e00c80170036 0x34ec3e6830914e1 0x6c05887bf06f6 0x640fd80170f8e) (w 0x1f1400c8037002a 0x3a9402986d68037 0xadc0de827915b6 0x168c16b80e70efe))))) (q (q (q (q (w 0xa9425083830b52 0x19d460289490172 0xd443e385f30f9a 0x1194568401f802a) (w 0x103418d86730d3a 0x2edc21e8185172a 0x52418488cf061e 0xab400640318bc6)) (q (w 0x6145ca810910f6 0xc24467830f087a 0x95c4918a850292 0xdec55987a90bc6) (w 0x17cc49180310f7e 0xc600a801f0f8e 0x103c1c08b931b81 0x2444ed403b893e))) (q (q (w 0x29fc31c859911fe 0x143416340418306 0x1a74206887b03ca 0x1924313860b0c1a) (w 0x187c2c084550c8e 0xefc5898b7f169a 0x3ec28240538612 0x128c0208a8b0a8a)) (q (w 0x166403089591c2a 0x17cc0c18b7b0c72 0x143430585388083 0x9bc34382e30802) (w 0x14c0f08bb706c6 0x14e18483bf16fe 0x30645b7815b15ad 0x1efc1bd81070a02)))) (q (q (q (w 0xec02087c900a6 0xc2434785f3093e 0x1f1c01887b7003e 0x643e28037002a) (w 0x1f2c3e180170036 0x1f3408687bc802f 0x6e0ab80168033 0x124427080c91705)) (q (w 0x2d400b401f802a 0x326c3d440318f7e 0x1eec5c383230132 0x2c013801b0f7a) (w 0x7c4b589050052 0x12440648aa51546 0xc41e8801709c2 0x35841ce400b802a))) (q (q (w 0x378c4fa8aa70502 0x5427084910cce 0x62c4ad8c92803f 0x1f241918183003e) (w 0x124405988fb0f7a 0x6433683d109c2 0x5c270801b0016 0xafc4db400b8062)) (q (w 0x5a005c0170016 0x7c200cc7bf1a36 0xcf457a8b8f0bf6 0x18741bd87cd164a) (w 0x17a40c182430c36 0x7e00a83230f8e 0x340388a490949 0x114c1e381471266)))))) (q (q (q (q (q (w 0x11b45428571010a 0xc545d78521081a 0x38d43d482430c32 0x1f1c2f483230306) (w 0x5c00d80b30f92 0x36fc0ce4027802a 0x1f2400f80270f6e 0xad43dd87c10f7a)) (q (w 0x2c00d80170166 0x9c00f40298032 0x1f0400b80b30f92 0x2ef43e6401f8036) (w 0x1f043e3837b0bd2 0x9e00a80b30f92 0x9c46a80b71299 0x1f043e3801f0f76))) (q (q (w 0x64014801b002e 0x7e3de80150016 0x24c451480cd0349 0x6743dd80e30e02) (w 0x7c3de8dbf0f6e 0x6c05980190052 0x5c670800b002e 0x1f32005c7c30f8a)) (q (w 0x20ec40386e91966 0xc8c1aa4017802a 0x2c2a484bf07f6 0x6600587cd020a) (w 0x289a00dccb30015 0x1afc42882d101ee 0x170400585491016 0x5c00c801b002a)))) (q (q (q (w 0x2e4441040178016 0x41400584bf07f6 0x2c36a87cd002e 0xaf406b8be8802f) (w 0x44c00b401983a6 0xd043e540178016 0xa1a013c00b003f 0x297c70f83650ee6)) (q (w 0x2f6c18f861b0852 0x15242f2859910a2 0xa600a87c70cea 0x9b411a8025054d) (w 0xa43e487bb0332 0x2c01387cb0f7a 0x6446904017802e 0x9143384029846a))) (q (q (w 0x21fc6fb87c88063 0x15243de80310646 0x11c00586670166 0x40c00584bf002e) (w 0x6c3de4017802e 0x9b45094017802e 0x152402e87ba806f 0x5c00587bd0077)) (q (w 0x12f4306802c802f 0x54299804b049a 0x10665987ba805b 0x297c4b1897b00cd) (w 0x102025c5490cea 0x1ef4005804b0012 0xb2020c027002e 0x26040bb402d8192))))) (q (q (q (q (w 0x13b4016857e8097 0x63c3e4402d8a92 0x1f3401687bf0f8e 0x2cc00b800b0a92) (w 0x5e3de80150082 0x1efa016c9070081 0x1f1c3e487bb006e 0x1524016801b11f6)) (q (w 0x5c02080b30016 0x230a00bc7bd002a 0x32cc01d401b897e 0x1ef400580170036) (w 0x6e1a88220802f 0x2a016c6631705 0x2e00b80270036 0x324011816b0059))) (q (q (w 0x6e00a81fb01ea 0x2a011c2050519 0x2e3e2801719c2 0x138c23d81b918e5) (w 0x228a00bc01505a6 0x321468088451592 0x54271847b077e 0x2f441dc8e64804f)) (q (w 0x138c0a58cd709a2 0x4b2016c01508f6 0x310c01440378192 0x9b403d8be90182) (w 0xee0b087c28053 0x2eb43db88c10f85 0xee005803b0f9a 0x158400b802b0f7d)))) (q (q (q (w 0xec032800b0f82 0x345200bc3230f9a 0x11ec1df804f108a 0x5c058886309c6) (w 0x543e6803b0016 0x2d142ed87a8802f 0x20d43e4840d0f6e 0xc8c1b581170f06)) (q (w 0x31da015c00b0ac2 0x1ea40a78b451ae6 0x1f2408887b70bb6 0xac27187bf0472) (w 0x1f3419180170ac2 0x48200bc00b0f86 0x56400680b70d02 0x1b644b08a6b0512))) (q (q (w 0x28a2015c26d0f82 0x2c015891d01c6 0x2c401388628057 0x1eec11a80e50056) (w 0x9e00a80650016 0x36c24289210f7d 0x1f0426c84d50286 0x2b342fc81068057)) (q (w 0xb9411887a90902 0x2c1ae835f0bb6 0x1ea41618d8c8083 0xc6c588817900e6) (w 0xac27187bf0082 0x38c2b081110f6e 0x1eec3e0826d0012 0x1f0c00b80270be6))))))) (q (q (q (q (q (q (w 0xec032800b0f9a 0xb401987be802f 0x15dc1918b8f0a82 0x4343e087c30016) (w 0x9e01d801700ca 0x7944ba893308dd 0x4d40758229008a 0x52c54281311622)) (q (w 0x9b401280e30ac2 0x1f0c08680270f76 0x1f0a00bc00b002e 0x5e00580170fc2) (w 0x343a013c5fb1291 0xcc70783530172 0x22843e087bf06f6 0x15dc01386b50ade))) (q (q (w 0x433a80650f86 0xae00580170f7a 0x34ec3e088f3075d 0x941538ab50092) (w 0x1eec0f4826d0072 0x1ef400086750056 0x3a400b80650016 0x600580170f86)) (q (w 0x2aec43d86630045 0x32418381b3022a 0x5e00a81510a4e 0x5f402684690c85) (w 0x4543e4865f041a 0x1efc17281891576 0x3240a5803711f2 0x8d43dd84bf0a4e)))) (q (q (q (w 0x1a3c00583350f82 0x43400a86190682 0x1eec1918a4d03de 0xd0433a8897046a) (w 0xa8c50440238002 0x1f24172801900fa 0x1eec73b818911f2 0x32401b80290f7e)) (q (w 0x2c19a87c10cea 0x19d472e810d0682 0x403280230682 0x8c05d87bc8047) (w 0x1f32011c7cb0016 0xa625f85770402 0x702015c3410001 0x1942f98b8f0a9e))) (q (q (w 0x314006402d8002 0x1f2447c81ad05ca 0x149c06087bf02e2 0x3974005814b006e) (w 0x94004826d0cea 0xce086800100ca 0x434064802d0f75 0x8c2f9802b0066)) (q (w 0x2c19a87c100ca 0xa4005402b8002 0x2dd2014c02b0002 0x1b740ae81bd070a) (w 0x2b7439487270eb2 0x840c184291afe 0x16646b18e1701ee 0x1942f9800b066a))))) (q (q (q (q (w 0x1ef2010c6750002 0x5e0058037002e 0xb612381ff0f7d 0x323c04083570db9) (w 0x1942f987271b46 0xbac16a40338002 0xc9c13382411afa 0x19401386750066)) (q (w 0x15340ae8de08067 0x123414f82b70a9e 0xcc194817b1596 0x9c01086750a1e) (w 0x1ef2010c0650002 0x1eda013c02d0ffa 0x9c05c80170042 0x19d4011800b0f76))) (q (q (w 0x1ff200bc02b0052 0x8614887bd03d2 0x1f04015800b002e 0x1f2c000800b066a) (w 0x54025828a802f 0x9e42886d48047 0x276401389890d2d 0x2ec3de832301ee)) (q (w 0x1eec36a85e70cea 0x1943e487c10f7e 0x13ac05380b30002 0x5c00584cf0062) (w 0xa64838016804f 0x1efc3e48d630f75 0x2cc00080650052 0x13ea014c027002e)))) (q (q (q (w 0x101c73b82970c32 0xa8436a84450cea 0x13bc23d88fb0f82 0x425f86af13be) (w 0x5400580170166 0x404a87c88017 0x5c00587bf0166 0x2b9c01487bb004e)) (q (w 0x133c00b4001802e 0x1e43e140018002 0x5e3e5800b8002 0x231c55f4027803e) (w 0xae53187ce8053 0x38aa016c0010f9d 0x2c0c5da857d18ca 0x17942cc8b6717f2))) (q (q (w 0x1ac3d480990063 0xce0168577050a 0x22ac2ef802b0819 0xcc3e284e90a4e) (w 0x1407780c9004e 0x400b80650bca 0xc60a080308057 0x27c2015c02b0f7d)) (q (w 0x16c22b8c0b0496 0x17942cc83770062 0x4cc3e740318002 0x9c01580310f8a) (w 0x179400b800501de 0x1f3a015c00100ca 0xc6000868f065e 0x79c09d8ac50289)))))) (q (q (q (q (q (w 0x9f44478bc506b6 0x1edc2b382f10d96 0x35b40c386190f9e 0xc43df83a9146e) (w 0x166401580930f8a 0x5c00280ef004e 0x1eec00080650bca 0xae2a38c1a804f)) (q (w 0x1e02013c0270f95 0x34c05040318a8e 0x43e6800b097e 0x343d089a28067) (w 0x6440cb8be911e6 0x1ec01287cf054e 0xde000826d046a 0x3bc001883f0009))) (q (q (w 0xd44019800b006e 0x5401385c10b3e 0x1f0a002c7cb0002 0x231c6bc4027801e) (w 0xa32019cd0d161a 0xcc0e1819512ea 0xdbc0648271092a 0xb041068c0e806f)) (q (w 0xe3c5c088b5005e 0xdc034800d02d6 0xa1400a80c906de 0x1edc3e4800301a6) (w 0x143e4402f800a 0x1440e28032806f 0x641b78069092a 0x1edc0178003006e)))) (q (q (q (w 0x1f2410980fe8033 0x1f3400c802f800a 0xb4005800301a6 0x2a0401e88c68033) (w 0x20c10b81470252 0x15dc27b8b850606 0x1efc00287c9001e 0x3fc00a80030192)) (q (w 0xb400287c90f6e 0x34c3e6802f0032 0x1f2c01680030016 0x6642d8028800b) (w 0x32002c1570009 0x2e1412784bd000e 0x143de4007802a 0x97c0b787be801b))) (q (q (w 0x1ea2014c02d001a 0x1edc4df8d8b029a 0x7ec27b801b005f 0x15dc016800f001a) (w 0xc14159401b87a2 0xce12f833f0f0a 0x3bc014801b0f95 0x2ec3e2401b8002)) (q (w 0x202a006c01b001a 0x127c00180050066 0x202a00dc00d005a 0x3424f8003042a) (w 0x20ec39b802d000a 0xb424f8003090e 0x6c4178015001a 0xb4006849f0006))))) (q (q (q (q (w 0x7b43e6400382ae 0x6440c4005805a 0x38bc16d400d801e 0xc0008183053e) (w 0x271413880228033 0x11fc0a38055155a 0x17cc00887a91a06 0x1ef412387bf0f86)) (q (w 0x3406480650f96 0x62006c0030f82 0x1664550806f0986 0xc8471940118006) (w 0x1400680d48033 0x363e2802d0f82 0xc1c06481490411 0x150400881b68037))) (q (q (w 0x1f1c2f9813d0afa 0x54001800b06a2 0x2df40d388868023 0x2de409280bf12e6) (w 0x443d4826308fe 0x1efc19f801b0f6e 0x1f04002800d0f96 0x1eec00187c5005a)) (q (w 0x86448740059696 0xb24172832d051a 0xc11f8e3505c2 0x271402a400d8002) (w 0x343d4801188fe 0x84c3db80c90182 0x17cc3de85e112f6 0x1efc3e3801f023a)))) (q (q (q (w 0x1f043e280170f96 0xb4002826d0522 0x19ba00bc0150006 0x5c33382b510fe) (w 0x198c0114005800a 0x3240a98447048e 0x5e00184e90b2a 0x8e001849b0149)) (q (w 0x1edc01181ff0f79 0x2b43e1801f002e 0x227200bc4e90cd2 0x5c0128c7f0932) (w 0x19a43e187cb003e 0x1efc05684e908f6 0x163e08005005a 0x31c09480350491))) (q (q (w 0x3242ef834b118e 0x337c05e4017802a 0xa140a38d0300aa 0x8e5b28002803f) (w 0x9245c180430b09 0xc0c3e24029802a 0x231c1f680288067 0x13dc3e480070c46)) (q (w 0x51c681801f048e 0xd441e880c90066 0x1edc001800f0cce 0x34c3e6821301b2) (w 0x1401687c5004e 0x1e3dd80010006 0x2cc3e48d630135 0xc3e387bb0f96)))))))) (q (q (q (q (q (w 0x1e0028007002a 0xfb434880df00d9 0x1ea40a3801f002e 0x13dc012897b001a) (w 0xa4410380c90f9a 0x1e2c007800904da 0xc33387c507a2 0x24c17c4009802a)) (q (w 0x118c3e280090016 0x1e0168005000e 0x2cf2004c01b0f79 0x212c2e282810cb6) (w 0x1ea419f8af7005e 0x362c3de84f70f92 0x34c6b180090f6e 0x199c00787c50f86))) (q (q (w 0xc3e387bb07a2 0x8cc6d64009802a 0x1f143de84e7071a 0x1400487cb0576) (w 0x260018007005a 0x1ef400d82b1005d 0x1c004802d0f8a 0xfa003c7c1000a)) (q (w 0x2fec0b3856f0a46 0x2600587c31b52 0x4cc50880a90f6d 0x1eec6b187c90ace) (w 0x2406987cd0f8e 0x1f22006c0150006 0x1eec3e580b31ac6 0x1f04004800d0f8e)))) (q (q (q (w 0xc0038005005a 0xb0c0df4009802a 0x7942a88231068a 0x15043688179033e) (w 0x1b2c20686590d16 0x9b431187391096 0x1f22006c00318fe 0x17d4005800d04ba)) (q (w 0x1f343e387cb004a 0xb43e0863509fa 0x1c00283d10012 0x1f2a004c0150006) (w 0xb43e1800b03c6 0x4c3e4400b8f7a 0x1ef400580031ac6 0xb43e383d10f76))) (q (q (w 0x140048021002a 0x1e24f8005800e 0x26003807f0059 0x400180311d8d) (w 0x2c68f8cc28017 0x2d9c10187230f36 0x504170897b0046 0x2e00280030daa)) (q (w 0x3643884270039 0x25ec00c802b041d 0x4fc36a82f118c6 0x25d2007c003000a) (w 0x3603b800d17ca 0x38d41748bf90659 0x4001897b05c2 0x440a3800c8027))))) (q (q (q (q (w 0x8c70788b2801b 0x146028a1516ce 0x183c5858d54802f 0x340c03a8b43081a) (w 0x24ca00cc003028e 0x6408c8d5901c2 0x2e840a38d030fbe 0x79c00b8dbf0f0a)) (q (w 0xdec38e87a90f0a 0x1f1c3e487cd0f76 0x5400287bf0f8a 0x5e2b98d1b0166) (w 0x5c13682b51761 0x1ef40168009171a 0x1e1a00bc0091952 0x3409b86c30b8a))) (q (q (w 0x340c0a3801111a2 0x1edc00587a908fe 0x5c3e187c5001e 0x2e000802d00ca) (w 0x360a388710021 0x24059800b0f91 0xc2f480128017 0x1f4c5278cea801f)) (q (w 0x82c2e2831b001a 0x1924473840d041a 0x5423f825b19ca 0x18ac4c78a58801b) (w 0x1eb423f88d1001a 0x1fd43fc85e1001e 0x2cc267800b0fee 0xb400b80470d1e)))) (q (q (q (w 0x2e00a80050012 0x5c3e18d6f00c9 0x2e3de80050016 0x22006c0170f85) (w 0xa005c00b1a82 0x2c3df40039ac6 0x1f2400680650006 0x154a001c0090166)) (q (w 0x1eec3e78a4104da 0x2c00487bf11f6 0x4002800d0006 0xe00480b30f92) (w 0x1c0018ce101e1 0x2 0x0 0x0))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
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
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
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
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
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
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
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
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h15 h26 h28 h44 h46 h58 h59 h64 h76 h79 h116 h120 h122 h123 h128 h188
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3920 u12 12) u76 76)
  have u81 := (R (R Z3921 u12 12) u76 76)
  have u90 := (R (R (R Z3923 u12 12) u26 26) u76 76)
  have u33 := (R (R Z3926 u12 12) u76 76)
  have u97 := (R (R Z3927 u12 12) u76 76)
  have u53 := (R (R Z3934 u12 12) u76 76)
  have u117 := (R (R Z3935 u12 12) u76 76)
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3394 u210 210)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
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
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2754684 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4068,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 Z1106 85),(R u37 Z1875 37),(R (R Z2776 u53 53) u56 56)⟩,⟨(R u79 Z331 79),(R u90 Z1326 90),(R u120 Z2057 120),(R Z3129 u53 53)⟩,⟨Z683,(R u90 Z1533 90),(R u37 Z2291 37),Z3445⟩,⟨Z944,Z1729,(R (R (R (R Z2461 u44 44) u46 46) u64 64) u176 176),Z3757⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4117,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1156 85),(R u101 Z1937 101),(R (R Z2830 u53 53) u56 56)⟩,⟨Z405,Z1372,(R (R (R (R Z2138 u44 44) u46 46) u58 58) u170 170),Z3194⟩,⟨(R u79 Z761 79),Z1558,Z2365,Z3519⟩,⟨Z982,(R Z1763 u97 97),Z2541,Z3867⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4152,(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z1205 u56 56),(R Z1983 u167 167),(R (R u120 (R Z2907 u116 116) 120) u128 128)⟩,⟨Z492,(R u90 Z1435 90),Z2183,(R (R Z3237 u59 59) u191 191)⟩,⟨Z797,(R u79 Z1591 79),Z2382,Z3604⟩,⟨(R (R Z1015 u28 28) u148 148),Z1800,Z2594,(R (R Z3929 u12 12) u76 76)⟩⟩,⟨⟨Z174,(R u120 Z1227 120),(R Z2034 u56 56),(R u121 Z2943 121)⟩,⟨(R u79 Z556 79),(R u85 Z1493 85),Z2252,Z3328⟩,⟨(R Z906 u17 17),(R (R (R Z1632 u28 28) u64 64) u160 160),(R u79 Z2415 79),Z3647⟩,⟨(R u85 Z1062 85),(R (R Z1842 u44 44) u164 164),(R (R Z2645 u116 116) u123 123),Z4024⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4072,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1110 85),(R u101 Z1891 101),(R u120 Z2792 120)⟩,⟨(R u79 Z344 79),(R (R u90 Z1337 90) u122 122),(R u57 Z2070 57),(R u121 Z3143 121)⟩,⟨Z706,(R u90 Z1539 90),(R u101 Z2307 101),Z3473⟩,⟨Z956,Z1749,Z2474,Z3773⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4124,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1167 85),(R u101 Z1941 101),(R u120 Z2840 120)⟩,⟨(R u1 Z415 1),(R Z1390 u123 123),Z2144,(R (R Z3207 u122 122) u128 128)⟩,⟨(R u79 Z767 79),Z1571,Z2369,Z3525⟩,⟨(R Z988 u81 81),Z1773,Z2560,(R (R Z3895 u12 12) u76 76)⟩⟩,⟨⟨(R u65 Z128 65),(R u120 Z1215 120),(R u101 Z1988 101),(R (R u120 (R Z2911 u116 116) 120) u128 128)⟩,⟨(R u90 Z504 90),(R u21 Z1449 21),(R (R (R Z2194 u44 44) u59 59) u171 171),(R (R Z3260 u123 123) u128 128)⟩,⟨(R u79 Z806 79),Z1597,Z2388,Z3610⟩,⟨Z1026,Z1811,Z2607,(R (R Z3933 u12 12) u76 76)⟩⟩,⟨⟨Z183,(R u57 Z1251 57),(R u120 Z2045 120),(R (R (R (R Z3099 u116 116) u122 122) u123 123) u128 128)⟩,⟨(R u79 Z645 79),Z1504,Z2260,Z3357⟩,⟨Z922,(R Z1654 u128 128),Z2420,Z3663⟩,⟨(R u21 Z1077 21),Z1846,Z2651,Z4032⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4104,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1129,(R u37 Z1906 37),Z2796⟩,⟨(R Z376 u136 136),Z1341,(R u121 Z2093 121),Z3167⟩,⟨Z721,(R u90 Z1543 90),(R u101 Z2317 101),Z3493⟩,⟨Z967,Z1754,(R Z2485 u128 128),Z3816⟩⟩,⟨⟨⟨Z88,Z4131,Z88,Z88⟩,Z1182,(R u37 Z1960 37),Z2850⟩,⟨(R u65 Z447 65),(R u90 Z1421 90),Z2158,Z3225⟩,⟨(R u79 Z773 79),(R u79 Z1582 79),Z2373,Z3559⟩,⟨Z995,Z1785,(R (R Z2567 u58 58) u178 178),Z3908⟩⟩,⟨⟨Z141,Z1219,(R u101 Z1998 101),(R u57 Z2926 57)⟩,⟨Z528,(R u21 Z1462 21),Z2205,Z3318⟩,⟨(R u79 Z813 79),Z1606,(R Z2404 u15 15),Z3632⟩,⟨(R Z1039 u116 116),Z1818,(R (R Z2616 u59 59) u179 179),Z3943⟩⟩,⟨⟨Z284,(R u121 (R u90 Z1271 90) 121),(R u120 Z2049 120),(R (R (R Z3104 u116 116) u122 122) u128 128)⟩,⟨(R u79 Z656 79),Z1516,(R Z2271 u76 76),Z3415⟩,⟨(R u90 Z926 90),(R Z1658 u128 128),(R u79 Z2426 79),Z3689⟩,⟨(R u21 Z1081 21),Z1862,Z2661,Z4054⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4111,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 Z1140 21),(R u101 Z1932 101),Z2806⟩,⟨Z401,(R (R (R Z1363 u28 28) u59 59) u155 155),(R u121 Z2106 121),(R (R (R Z3183 u46 46) u58 58) u190 190)⟩,⟨(R u79 Z753 79),Z1550,Z2358,Z3501⟩,⟨Z971,Z1758,(R u57 Z2490 57),Z3823⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4141,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1193,(R u37 Z1971 37),(R u120 Z2888 120)⟩,⟨Z466,Z1427,(R Z2167 u122 122),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z777,Z1586,Z2377,Z3599⟩,⟨(R (R Z1010 u28 28) u148 148),Z1796,(R (R Z2589 u116 116) u122 122),(R (R Z3922 u12 12) u76 76)⟩⟩,⟨⟨Z160,(R u120 Z1223 120),Z2020,(R u121 Z2939 121)⟩,⟨(R u79 Z550 79),(R u85 Z1482 85),(R Z2221 u123 123),Z3322⟩,⟨Z883,Z1620,Z2411,Z3641⟩,⟨(R u21 Z1046 21),Z1825,Z2639,Z3954⟩⟩,⟨⟨Z290,(R u90 Z1315 90),(R u120 Z2053 120),(R u57 Z3112 57)⟩,⟨Z671,(R u90 Z1527 90),(R Z2275 u76 76),Z3422⟩,⟨Z936,Z1725,(R (R (R (R Z2456 u44 44) u46 46) u64 64) u176 176),Z3753⟩,⟨(R Z1102 u150 150),(R Z1868 u116 116),Z2753,Z4058⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4069,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u85 Z1107 85),(R u37 Z1879 37),(R (R Z2777 u53 53) u56 56)⟩,⟨(R u79 Z334 79),(R u90 Z1328 90),Z2059,(R u121 Z3132 121)⟩,⟨Z688,Z1536,(R u37 Z2296 37),Z3446⟩,⟨Z945,Z1732,Z2462,Z3765⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4121,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1157 85),(R u101 Z1938 101),(R u120 Z2837 120)⟩,⟨Z406,Z1373,(R (R (R (R Z2140 u44 44) u46 46) u58 58) u170 170),Z3204⟩,⟨(R u79 Z762 79),Z1560,Z2366,Z3521⟩,⟨(R Z983 u81 81),Z1765,Z2547,Z3868⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4153,(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z1206 u56 56),(R u101 Z1985 101),(R u120 (R Z2908 u116 116) 120)⟩,⟨(R u90 Z495 90),Z1438,Z2188,Z3257⟩,⟨(R (R Z798 u12 12) u15 15),Z1592,Z2383,Z3606⟩,⟨Z1017,Z1801,Z2600,(R (R Z3930 u12 12) u76 76)⟩⟩,⟨⟨Z177,(R u120 Z1228 120),Z2042,(R u121 Z2944 121)⟩,⟨(R u79 Z557 79),Z1496,Z2254,Z3351⟩,⟨(R (R Z908 u17 17) u26 26),Z1637,Z2416,Z3649⟩,⟨(R u85 Z1066 85),(R (R Z1843 u44 44) u164 164),(R Z2646 u123 123),Z4025⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4076,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1111 85),(R u101 Z1895 101),(R u120 Z2793 120)⟩,⟨(R u79 Z346 79),(R (R u90 Z1338 90) u122 122),(R u57 Z2074 57),(R u121 Z3144 121)⟩,⟨Z718,Z1540,(R u101 Z2310 101),Z3488⟩,⟨(R Z957 u17 17),Z1750,(R Z2482 u128 128),Z3774⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4125,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1168 85),Z1957,(R u120 Z2841 120)⟩,⟨(R u1 Z420 1),(R Z1391 u123 123),Z2152,(R Z3209 u122 122)⟩,⟨(R u79 Z769 79),(R Z1577 u15 15),Z2370,Z3545⟩,⟨Z989,Z1774,(R (R Z2562 u58 58) u178 178),Z3896⟩⟩,⟨⟨(R u65 Z129 65),Z1216,(R u101 Z1995 101),(R u57 Z2923 57)⟩,⟨(R u90 Z505 90),(R u21 Z1452 21),(R (R (R Z2195 u44 44) u59 59) u171 171),(R (R Z3262 u123 123) u128 128)⟩,⟨(R u79 Z807 79),(R u79 Z1598 79),Z2390,Z3611⟩,⟨Z1036,(R Z1813 u97 97),Z2610,(R (R Z3937 u12 12) u76 76)⟩⟩,⟨⟨Z186,(R (R Z1256 u17 17) u26 26),Z2046,(R (R (R (R Z3100 u116 116) u122 122) u123 123) u128 128)⟩,⟨(R u79 Z647 79),Z1510,Z2261,Z3384⟩,⟨(R u90 Z923 90),(R Z1655 u128 128),(R u79 Z2421 79),Z3665⟩,⟨(R u21 Z1078 21),Z1849,Z2655,Z4033⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4105,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 Z1130 21),(R u37 Z1908 37),Z2797⟩,⟨(R Z377 u136 136),Z1353,(R u121 Z2096 121),(R (R (R (R Z3179 u46 46) u58 58) u64 64) u190 190)⟩,⟨Z722,(R u90 Z1544 90),(R u101 Z2320 101),Z3495⟩,⟨Z968,Z1755,(R Z2486 u128 128),Z3817⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4132,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1187,(R u37 Z1961 37),Z2851⟩,⟨(R u65 Z450 65),(R u90 Z1422 90),Z2161,Z3226⟩,⟨(R u79 Z774 79),Z1583,Z2374,Z3560⟩,⟨Z996,(R Z1787 u33 33),Z2574,Z3916⟩⟩,⟨⟨Z147,Z1220,Z2009,(R u57 Z2927 57)⟩,⟨Z532,(R u21 Z1467 21),(R Z2217 u123 123),Z3319⟩,⟨Z818,Z1608,(R Z2406 u15 15),Z3633⟩,⟨(R Z1040 u116 116),Z1819,(R (R Z2618 u59 59) u179 179),Z3945⟩⟩,⟨⟨Z285,(R u121 Z1274 121),Z2050,Z3105⟩,⟨(R u79 Z657 79),Z1520,(R Z2272 u76 76),Z3417⟩,⟨(R u90 Z927 90),Z1712,(R u79 Z2427 79),Z3694⟩,⟨(R u21 Z1082 21),(R Z1865 u116 116),Z2662,Z4055⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4113,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1142 21),(R u101 Z1933 101),Z2823⟩,⟨Z402,(R (R (R Z1364 u28 28) u59 59) u155 155),(R u121 Z2109 121),(R (R (R (R Z3184 u46 46) u58 58) u64 64) u190 190)⟩,⟨(R u79 Z756 79),Z1553,Z2359,Z3505⟩,⟨Z972,(R Z1760 u97 97),(R (R (R Z2511 u17 17) u33 33) u53 53),Z3825⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4145,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1194,(R u37 Z1972 37),(R u120 Z2889 120)⟩,⟨Z477,Z1429,(R Z2168 u122 122),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z791,(R u79 Z1587 79),Z2378,Z3601⟩,⟨(R (R Z1011 u28 28) u148 148),Z1797,(R (R Z2591 u116 116) u122 122),(R (R Z3924 u12 12) u76 76)⟩⟩,⟨⟨(R Z162 u12 12),(R u120 Z1224 120),Z2022,(R u121 Z2940 121)⟩,⟨(R u79 Z551 79),(R u85 Z1487 85),(R Z2222 u123 123),Z3323⟩,⟨Z896,(R (R (R Z1628 u28 28) u64 64) u160 160),(R u79 Z2412 79),Z3642⟩,⟨(R u21 Z1050 21),Z1830,(R (R Z2641 u116 116) u123 123),Z3960⟩⟩,⟨⟨Z293,(R u90 Z1319 90),(R u120 Z2054 120),(R u57 Z3117 57)⟩,⟨Z672,Z1529,Z2276,Z3424⟩,⟨Z941,Z1726,(R (R (R Z2457 u44 44) u46 46) u176 176),Z3754⟩,⟨(R u85 Z1103 85),(R Z1869 u116 116),Z2770,Z4063⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z4070,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,(R u85 Z1108 85),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u120 Z2790 120)⟩,⟨(R u79 Z335 79),(R u90 Z1331 90),Z2064,(R u121 Z3137 121)⟩,⟨(R (R Z695 u46 46) u142 142),(R u90 Z1537 90),(R (R Z2299 u46 46) u173 173),Z3470⟩,⟨Z946,(R Z1734 u33 33),Z2468,Z3767⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4122,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1159 85),(R u101 Z1939 101),(R u120 Z2838 120)⟩,⟨(R u1 Z408 1),Z1375,(R (R (R Z2141 u44 44) u58 58) u170 170),(R (R Z3205 u122 122) u128 128)⟩,⟨(R u79 Z763 79),Z1562,Z2367,Z3522⟩,⟨(R Z985 u81 81),Z1770,Z2551,Z3871⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4166,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1213,(R u101 Z1986 101),(R (R u120 Z2909 120) u128 128)⟩,⟨(R u90 Z502 90),(R Z1445 u76 76),(R (R (R Z2191 u44 44) u59 59) u171 171),(R (R Z3258 u123 123) u128 128)⟩,⟨(R (R Z802 u12 12) u15 15),(R u79 Z1595 79),Z2385,Z3608⟩,⟨Z1018,Z1808,Z2604,(R (R Z3931 u12 12) u76 76)⟩⟩,⟨⟨Z179,Z1235,(R u120 Z2043 120),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨Z558,Z1500,Z2255,Z3352⟩,⟨(R u90 Z920 90),Z1638,(R u79 Z2417 79),Z3651⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R (R Z1844 u44 44) u164 164),Z2649,Z4026⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z4077,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,(R u85 Z1112 85),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u120 Z2794 120)⟩,⟨Z370,(R (R u90 Z1339 90) u122 122),(R u57 Z2076 57),(R u121 Z3150 121)⟩,⟨Z719,Z1541,(R u101 Z2311 101),Z3489⟩,⟨(R Z959 u17 17),Z1752,Z2483,Z3810⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4126,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1170 85),Z1958,(R u120 Z2842 120)⟩,⟨(R u65 Z434 65),(R Z1392 u123 123),Z2154,(R (R Z3210 u122 122) u128 128)⟩,⟨(R u79 Z771 79),(R Z1579 u15 15),Z2371,Z3546⟩,⟨Z990,Z1775,(R (R Z2563 u58 58) u178 178),Z3902⟩⟩,⟨⟨(R u65 Z130 65),(R u120 Z1217 120),(R u101 Z1996 101),(R u57 Z2924 57)⟩,⟨(R Z507 u76 76),(R u21 Z1456 21),Z2198,(R Z3263 u123 123)⟩,⟨(R u79 Z811 79),(R u79 Z1599 79),Z2394,Z3612⟩,⟨(R Z1037 u116 116),(R Z1814 u97 97),Z2613,(R (R Z3938 u12 12) u76 76)⟩⟩,⟨⟨(R Z191 u76 76),(R u121 (R u90 Z1265 90) 121),(R u120 Z2047 120),(R (R (R Z3101 u122 122) u123 123) u128 128)⟩,⟨(R u79 Z648 79),Z1514,Z2263,Z3385⟩,⟨(R u90 Z924 90),(R Z1656 u128 128),(R u79 Z2424 79),Z3668⟩,⟨(R u21 Z1079 21),Z1855,Z2656,Z4050⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4106,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1131 21),(R u37 Z1911 37),Z2799⟩,⟨Z385,Z1355,(R u121 Z2100 121),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨Z723,(R u90 Z1545 90),Z2325,Z3496⟩,⟨Z969,Z1756,(R Z2487 u128 128),Z3820⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4133,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1188,(R u37 Z1969 37),Z2852⟩,⟨Z455,(R u90 Z1424 90),(R Z2164 u122 122),Z3227⟩,⟨(R u79 Z775 79),Z1584,Z2375,Z3561⟩,⟨Z1001,(R Z1788 u33 33),Z2586,Z3917⟩⟩,⟨⟨Z151,(R u120 Z1221 120),Z2011,(R u57 Z2928 57)⟩,⟨(R (R Z533 u12 12) u15 15),(R Z1470 u157 157),(R Z2219 u123 123),Z3320⟩,⟨Z819,Z1609,(R Z2408 u15 15),Z3635⟩,⟨(R Z1041 u116 116),Z1821,(R (R Z2619 u59 59) u179 179),Z3951⟩⟩,⟨⟨Z287,(R u121 Z1277 121),(R u120 Z2051 120),(R u57 Z3106 57)⟩,⟨(R u79 Z660 79),(R Z1521 u26 26),(R Z2273 u76 76),Z3418⟩,⟨(R u90 Z929 90),Z1723,(R u79 Z2428 79),Z3696⟩,⟨(R u21 Z1083 21),Z1866,Z2663,Z4056⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4115,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u21 Z1143 21),(R u101 Z1934 101),Z2824⟩,⟨Z403,(R (R (R Z1365 u28 28) u59 59) u155 155),(R Z2112 u97 97),Z3192⟩,⟨(R u79 Z757 79),Z1554,Z2361,Z3506⟩,⟨Z979,(R Z1761 u97 97),(R u121 Z2516 121),Z3854⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4146,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1196,(R u37 Z1973 37),(R u120 Z2901 120)⟩,⟨(R (R Z480 u12 12) u26 26),(R u90 Z1431 90),(R Z2169 u122 122),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z792,Z1588,Z2379,Z3602⟩,⟨(R (R Z1013 u28 28) u148 148),Z1798,(R Z2592 u122 122),(R (R Z3925 u12 12) u76 76)⟩⟩,⟨⟨(R Z163 u12 12),Z1225,Z2026,(R u121 Z2941 121)⟩,⟨Z554,(R u85 Z1488 85),Z2250,Z3325⟩,⟨Z899,(R (R (R Z1629 u28 28) u64 64) u160 160),Z2413,Z3644⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z1831,(R (R Z2642 u116 116) u123 123),Z4018⟩⟩,⟨⟨(R Z298 u69 69),(R u90 Z1320 90),Z2055,(R u57 Z3118 57)⟩,⟨Z674,Z1530,(R u37 Z2287 37),Z3425⟩,⟨Z942,Z1727,(R (R (R (R Z2458 u44 44) u46 46) u64 64) u176 176),Z3755⟩,⟨(R u85 Z1104 85),(R Z1870 u116 116),Z2771,Z4064⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4071,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1109 85),(R u101 Z1889 101),(R u120 Z2791 120)⟩,⟨Z336,(R (R u90 Z1336 90) u122 122),(R u57 Z2067 57),(R u121 Z3138 121)⟩,⟨Z704,(R u90 Z1538 90),(R u101 Z2304 101),Z3471⟩,⟨Z954,(R Z1735 u33 33),Z2472,Z3769⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4123,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1166 85),(R u101 Z1940 101),(R u120 Z2839 120)⟩,⟨(R u1 Z414 1),(R Z1389 u123 123),(R (R (R (R Z2143 u44 44) u46 46) u58 58) u170 170),(R (R Z3206 u122 122) u128 128)⟩,⟨(R u79 Z766 79),Z1566,Z2368,Z3524⟩,⟨(R Z986 u81 81),Z1771,Z2553,Z3872⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4167,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1214,(R u101 Z1987 101),(R (R u120 (R Z2910 u116 116) 120) u128 128)⟩,⟨Z503,Z1447,(R (R (R Z2193 u44 44) u59 59) u171 171),(R (R Z3259 u123 123) u128 128)⟩,⟨(R u79 Z805 79),(R u79 Z1596 79),Z2387,Z3609⟩,⟨Z1020,Z1809,Z2606,(R (R Z3932 u12 12) u76 76)⟩⟩,⟨⟨Z180,(R u57 Z1248 57),Z2044,Z3052⟩,⟨(R (R Z644 u5 5) u15 15),Z1503,Z2257,Z3353⟩,⟨Z921,Z1653,(R u79 Z2418 79),Z3661⟩,⟨Z1076,Z1845,Z2650,Z4027⟩⟩⟩,⟨⟨⟨⟨Z35,Z4078,Z35,Z35⟩,Z1128,Z1905,(R u120 Z2795 120)⟩,⟨(R Z374 u136 136),(R (R u90 Z1340 90) u122 122),(R u57 Z2080 57),Z3158⟩,⟨Z720,Z1542,(R u101 Z2313 101),Z3491⟩,⟨(R Z962 u17 17),Z1753,(R Z2484 u128 128),Z3813⟩⟩,⟨⟨⟨Z87,Z4130,Z87,Z87⟩,Z1180,(R u37 Z1959 37),Z2849⟩,⟨(R u65 Z441 65),(R Z1393 u123 123),Z2156,Z3211⟩,⟨(R u79 Z772 79),Z1580,Z2372,Z3557⟩,⟨Z992,Z1782,(R (R Z2565 u58 58) u178 178),Z3903⟩⟩,⟨⟨Z139,(R u120 Z1218 120),(R u101 Z1997 101),(R u57 Z2925 57)⟩,⟨Z512,(R u21 Z1461 21),Z2201,Z3317⟩,⟨(R u79 Z812 79),Z1601,Z2399,Z3613⟩,⟨(R Z1038 u116 116),(R Z1817 u97 97),(R (R Z2615 u59 59) u179 179),(R (R Z3939 u12 12) u76 76)⟩⟩,⟨⟨Z261,(R u121 (R u90 Z1268 90) 121),Z2048,(R (R (R Z3102 u116 116) u122 122) u123 123)⟩,⟨Z651,Z1515,Z2266,Z3412⟩,⟨Z925,(R Z1657 u128 128),Z2425,Z3670⟩,⟨(R u21 Z1080 21),Z1859,Z2657,Z4053⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4107,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 Z1133 21),(R u37 Z1912 37),(R Z2804 u117 117)⟩,⟨Z400,Z1358,(R u121 Z2102 121),(R (R (R (R Z3181 u46 46) u58 58) u64 64) u190 190)⟩,⟨(R u79 Z751 79),Z1546,Z2356,Z3500⟩,⟨Z970,Z1757,Z2488,Z3821⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4134,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1190,(R u37 Z1970 37),(R Z2858 u117 117)⟩,⟨Z459,Z1425,(R Z2166 u122 122),Z3231⟩,⟨(R u79 Z776 79),(R u79 Z1585 79),Z2376,Z3598⟩,⟨Z1005,(R Z1791 u33 33),(R (R Z2588 u116 116) u122 122),(R (R Z3918 u12 12) u76 76)⟩⟩,⟨⟨Z157,Z1222,Z2016,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨(R (R Z534 u12 12) u15 15),(R u85 Z1475 85),(R Z2220 u123 123),Z3321⟩,⟨(R Z829 u76 76),Z1614,Z2409,Z3639⟩,⟨(R u21 Z1044 21),Z1822,Z2636,Z3953⟩⟩,⟨⟨Z288,(R u121 Z1280 121),Z2052,(R u57 Z3111 57)⟩,⟨(R Z669 u69 69),(R Z1525 u26 26),(R Z2274 u76 76),Z3420⟩,⟨(R Z932 u81 81),Z1724,Z2435,Z3752⟩,⟨(R u21 Z1085 21),(R Z1867 u116 116),Z2667,Z4057⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z4116,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 Z1144 21),(R u101 Z1936 101),(R (R Z2829 u53 53) u56 56)⟩,⟨Z404,(R (R (R Z1366 u28 28) u59 59) u155 155),Z2117,Z3193⟩,⟨(R u79 Z760 79),Z1557,Z2362,Z3517⟩,⟨Z980,(R Z1762 u97 97),(R (R (R Z2537 u81 81) u97 97) u117 117),Z3866⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4147,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1199,(R u37 Z1974 37),(R (R u120 (R Z2906 u116 116) 120) u128 128)⟩,⟨(R u90 Z491 90),(R u90 Z1433 90),Z2170,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z793,(R u79 Z1589 79),Z2381,Z3603⟩,⟨(R (R Z1014 u28 28) u148 148),Z1799,(R (R Z2593 u116 116) u122 122),(R (R Z3928 u12 12) u76 76)⟩⟩,⟨⟨Z173,(R u120 Z1226 120),Z2029,(R u121 Z2942 121)⟩,⟨(R u79 Z555 79),(R u85 Z1490 85),Z2251,Z3327⟩,⟨(R (R Z904 u17 17) u26 26),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2414,Z3645⟩,⟨(R u85 Z1060 85),(R (R Z1839 u44 44) u164 164),(R (R Z2644 u116 116) u123 123),Z4022⟩⟩,⟨⟨(R (R Z326 u5 5) u15 15),(R u90 Z1325 90),(R u120 Z2056 120),(R u57 Z3124 57)⟩,⟨Z677,(R u90 Z1532 90),(R u37 Z2290 37),Z3430⟩,⟨Z943,Z1728,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3756⟩,⟨(R u85 Z1105 85),(R u37 Z1873 37),Z2773,Z4067⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
