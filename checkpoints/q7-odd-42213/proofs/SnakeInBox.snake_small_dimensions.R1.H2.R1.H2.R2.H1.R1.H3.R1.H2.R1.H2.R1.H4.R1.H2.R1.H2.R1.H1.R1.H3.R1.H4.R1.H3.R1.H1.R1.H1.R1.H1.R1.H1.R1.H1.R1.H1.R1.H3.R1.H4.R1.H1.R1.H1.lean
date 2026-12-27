import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1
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
private def s2753257 : Store4 := (node (node (node (node (node (lf 141838207991812) (lf 3288719401) (lf 139103322218709) (lf 3506535)) (node (lf 7674638256168252850312) (lf 4228341787) (lf 128108608643239) (lf 138549740404776)) (node (lf 14429642887) (lf 180325276221448) (lf 141303956054201) (lf 14429642887)) (node (lf 1026919682631049348) (lf 1531270608053633044) (lf 3506473) (lf 1026919682631049348))) (node (node (lf 11074183301) (lf 3959857203) (lf 6376054863) (lf 3449251)) (node (lf 29138736029715) (lf 851282596235411612) (lf 8389501029) (lf 136353804124246)) (node (lf 6789122479188201341064) (lf 15906611405) (lf 1711436586065690716) (lf 6789122479188201341064)) (node (lf 1333091880732508196) (lf 119311441748119) (lf 3506497) (lf 1333091880732508196))) (node (node (lf 13355901063) (lf 103916265447589) (lf 141302345474209) (lf 92368640737296)) (node (lf 99516071190675) (lf 6778691653) (lf 1648378493358686254) (lf 2031736)) (node (lf 121508719730829) (lf 16040845519) (lf 3187075) (lf 121508719730829)) (node (lf 1433773) (lf 136904298930329) (lf 3342667) (lf 1433773))) (node (node (lf 92919001325701) (lf 104465954128038) (lf 1603340847750348836) (lf 138548666662936)) (node (lf 7822122132367603810436) (lf 5839052807) (lf 679987) (lf 7822122132367603810436)) (node (lf 29140078370853) (lf 1728595) (lf 3375385) (lf 29140078370853)) (node (lf 3288719399) (lf 53332555767837) (lf 3408225) (lf 3288719399)))) (node (node (node (lf 9798992004) (lf 3288703017) (lf 139103322218653) (lf 3375473)) (node (lf 1812127763) (lf 12819325083) (lf 1071984270166999238) (lf 136351522422836)) (node (lf 1261021641035644936) (lf 1794255) (lf 136904768684216) (lf 1261021641035644936)) (node (lf 1324083581899038726) (lf 119311307415701) (lf 3326251) (lf 1324083581899038726))) (node (node (lf 1105927) (lf 12148170899) (lf 122610177982670) (lf 3187075)) (node (lf 15944596496389) (lf 516155) (lf 8389500973) (lf 126458870415456)) (node (lf 7969822190145161576584) (lf 7449747535) (lf 139105067180221) (lf 7969822190145161576584)) (node (lf 92919941079177) (lf 972895731106496662) (lf 3227973) (lf 92919941079177))) (node (node (lf 1677795335) (lf 846777897163571364) (lf 9445746397716005191840) (lf 126453501706256)) (node (lf 117110136283283) (lf 11953940565911115702276) (lf 7449976881) (lf 117110136283283)) (node (lf 8117414157133615890572) (lf 663631) (lf 3293443) (lf 8117414157133615890572)) (node (lf 1417261) (lf 14967070931) (lf 3473749) (lf 1417261))) (node (node (lf 95118293049477) (lf 104465551376534) (lf 1062977070778040516) (lf 116558702215196)) (node (lf 47830433718291) (lf 118211393151111) (lf 2056371) (lf 47830433718291)) (node (lf 55528894341157) (lf 6107619411) (lf 3490073) (lf 55528894341157)) (node (lf 4228243495) (lf 68725718556749) (lf 3514795) (lf 4228243495)))) (node (node (node (lf 4630585349) (lf 401449) (lf 8265136760400524181660) (lf 3482023)) (node (lf 14161191059) (lf 9224227824150620029082) (lf 1071983720075411622) (lf 125358553464916)) (node (lf 153933305790472) (lf 6241755205) (lf 16980599003) (lf 153933305790472)) (node (lf 11342766215) (lf 990909030104334484) (lf 3473717) (lf 11342766215))) (node (node (lf 2617368583) (lf 1482805) (lf 1585320401457348688) (lf 3416479)) (node (lf 46730922074117) (lf 21475344432) (lf 139104127590605) (lf 126459138850916)) (node (lf 119859250946194) (lf 7449862223) (lf 1153060609606779068) (lf 119859250946194)) (node (lf 101716168319113) (lf 136903762043093) (lf 3457353) (lf 101716168319113))) (node (node (lf 22541666230281) (lf 846777897163456660) (lf 6913040483) (lf 92369177608216)) (node (lf 99516071190661) (lf 125908377182341) (lf 1657385143260282928) (lf 99516071190661)) (node (lf 88521223381137) (lf 6510223437) (lf 3449251) (lf 88521223381137)) (node (lf 12685025453) (lf 53332555817045) (lf 3408215) (lf 12685025453))) (node (node (lf 9961593105863934074886) (lf 12416524441) (lf 1062977070777794724) (lf 136349911810076)) (node (lf 5838659603) (lf 126457663250566) (lf 137454121795762) (lf 5838659603)) (node (lf 125906229469349) (lf 14295916691) (lf 3522847) (lf 125906229469349)) (node (lf 16040468655) (lf 105181121531399715726917660) (lf 3391845) (lf 16040468655)))) (node (node (node (lf 13221568645) (lf 97318390276241) (lf 53332690001999) (lf 3252619)) (node (lf 14161240211) (lf 103915996946589) (lf 136904835899561) (lf 1736788)) (node (lf 119307280507017) (lf 15906513101) (lf 68727732019293) (lf 119307280507017)) (node (lf 15503515783) (lf 1540282755446358086) (lf 3375425) (lf 15503515783))) (node (node (lf 10134560903) (lf 1387137825643986964) (lf 193520556802128) (lf 3539325)) (node (lf 46732801122309) (lf 2621488) (lf 1957999) (lf 136354877866086)) (node (lf 103914654638235) (lf 16040730831) (lf 17249042680) (lf 103914654638235)) (node (lf 8560118009301034123428) (lf 136903762043033) (lf 3195211) (lf 8560118009301034123428))) (node (node (lf 84122371432583) (lf 12819308695) (lf 59930162274341) (lf 123155503644696)) (node (lf 117108525670533) (lf 1630279) (lf 1007699) (lf 117108525670533)) (node (lf 88521156264080) (lf 6510223377) (lf 3383707) (lf 88521156264080)) (node (lf 15906218149) (lf 51133398294557) (lf 3244381) (lf 15906218149))) (node (node (lf 6493974569610265067656) (lf 136901614280873) (lf 1612349146651181094) (lf 117659019165736)) (node (lf 10268893319) (lf 180325276237892) (lf 3080313) (lf 10268893319)) (node (lf 810742502202318980) (lf 1744981) (lf 3326247) (lf 810742502202318980)) (node (lf 16040583343) (lf 123709890977949) (lf 3539301) (lf 16040583343))))) (node (node (node (node (lf 1106053) (lf 3288719377) (lf 123709890928797) (lf 3309933)) (node (lf 1543675923) (lf 12819341499) (lf 128108608413863) (lf 1376296)) (node (lf 963853893275631750) (lf 181425459019852) (lf 140754200363224) (lf 963853893275631750)) (node (lf 1368103) (lf 12544200348022960848916) (lf 3522857) (lf 1368103))) (node (node (lf 13221666949) (lf 3557187603) (lf 123710025195735) (lf 3473785)) (node (lf 46730922074131) (lf 1135011022429913260) (lf 7315693645) (lf 138552827412566)) (node (lf 7969714099905612644488) (lf 15906480269) (lf 208915598770268) (lf 7969714099905612644488)) (node (lf 1333088032240467976) (lf 119311441649815) (lf 3522881) (lf 1333088032240467976))) (node (node (lf 13356032135) (lf 103916265447573) (lf 141302345441441) (lf 116557896908816)) (node (lf 117108257235091) (lf 5704818693) (lf 131407143362735) (lf 2064508)) (node (lf 6936696433977169445004) (lf 16040714383) (lf 3195139) (lf 6936696433977169445004)) (node (lf 1532077) (lf 1008925627905638552) (lf 3375445) (lf 1532077))) (node (node (lf 92919001391241) (lf 104465954128022) (lf 130307766132933) (lf 1245208)) (node (lf 7822230220957683957892) (lf 6912794631) (lf 1666398938913718322) (lf 7822230220957683957892)) (node (lf 55528357437477) (lf 5839167571) (lf 3408153) (lf 55528357437477)) (node (lf 4228259887) (lf 68725987057741) (lf 3440993) (lf 4228259887)))) (node (node (node (lf 1089541) (lf 3288702993) (lf 139103053717709) (lf 3408241)) (node (lf 10134659219) (lf 16845889723) (lf 1071984270166999206) (lf 1474612)) (node (lf 1261021641035644936) (lf 14631420108) (lf 2056315) (lf 1261021641035644936)) (node (lf 1324114368627269638) (lf 990910679573217476) (lf 3375413) (lf 1324114368627269638))) (node (node (lf 1543577607) (lf 1532083) (lf 1843297) (lf 3219847)) (node (lf 29139004497941) (lf 516143) (lf 68726792429645) (lf 136354475212896)) (node (lf 7969822190145161560200) (lf 5436465167) (lf 141304224653533) (lf 7969822190145161560200)) (node (lf 128104447402149) (lf 999917878962077846) (lf 3375433) (lf 128104447402149))) (node (node (lf 2751537159) (lf 846777897163571348) (lf 9445746397715736690848) (lf 138548129792016)) (node (lf 86321931657349) (lf 125908377247941) (lf 7315529777) (lf 86321931657349)) (node (lf 6375858199) (lf 6510223439) (lf 3326211) (lf 6375858199)) (node (lf 3288703013) (lf 14698569883) (lf 3490133) (lf 3288703013))) (node (node (lf 112710479093893) (lf 12416622761) (lf 1062977070778040484) (lf 117658213859356)) (node (lf 1677910023) (lf 127007486173319) (lf 1859795) (lf 1677910023)) (node (lf 55528894275589) (lf 5839151123) (lf 3522841) (lf 55528894275589)) (node (lf 7449468967) (lf 51132995575837) (lf 3539297) (lf 7449468967)))) (node (node (node (lf 9463472261) (lf 3288670225) (lf 1826911) (lf 3506545)) (node (lf 10403111059) (lf 103916399665309) (lf 136904835916005) (lf 126458065109076)) (node (lf 153933305774088) (lf 7315628109) (lf 16980598971) (lf 153933305774088)) (node (lf 15503532199) (lf 990910679573102740) (lf 3506485) (lf 15503532199))) (node (node (lf 2617434119) (lf 29140480991253) (lf 193520556818524) (lf 3441021)) (node (lf 46732801155093) (lf 2621502) (lf 139104127590573) (lf 136354743648356)) (node (lf 1286173) (lf 7449731087) (lf 1139548160517701820) (lf 1286173)) (node (lf 128105521160357) (lf 119311441764505) (lf 3490121) (lf 128105521160357))) (node (node (lf 1677860873) (lf 12416606375) (lf 194620404039779) (lf 98966247473176)) (node (lf 117108257235077) (lf 125358554316997) (lf 202317522141232) (lf 117108257235077)) (node (lf 123705863938201) (lf 794705) (lf 3482023) (lf 123705863938201)) (node (lf 15906250925) (lf 68725987057755) (lf 3473751) (lf 15906250925))) (node (node (lf 113261375774854) (lf 16711622825) (lf 1892455) (lf 1277980)) (node (lf 5838659591) (lf 5436399685) (lf 2039929) (lf 5838659591)) (node (lf 125905424130181) (lf 14698602707) (lf 3211559) (lf 125905424130181)) (node (lf 12819226791) (lf 105181121517887267174711324) (lf 3424613) (lf 12819226791)))) (node (node (node (lf 10000375941) (lf 97318457409704) (lf 6510338135) (lf 3375481)) (node (lf 7748434236364146507923) (lf 139100905971885) (lf 128108541542568) (lf 123159664394326)) (node (lf 101715631349909) (lf 14832738501) (lf 1711436586065690716) (lf 101715631349909)) (node (lf 1035923583082487942) (lf 1540282755446358038) (lf 3408193) (lf 1035923583082487942))) (node (node (lf 11208302727) (lf 169328347742228) (lf 141302345490653) (lf 3383707)) (node (lf 83417800140907063963435012) (lf 1613893) (lf 7449927759) (lf 138553901154406)) (node (lf 103914654638229) (lf 14966972615) (lf 17249042656) (lf 103914654638229)) (node (lf 8560118005452542083208) (lf 136904298930389) (lf 3244363) (lf 8560118005452542083208))) (node (node (lf 92918464454791) (lf 12416508055) (lf 1603340847750594628) (lf 125354526933016)) (node (lf 117110136348821) (lf 5839118407) (lf 1007667) (lf 117110136348821)) (node (lf 123156108116120) (lf 123709085573265) (lf 3293455) (lf 123156108116120)) (node (lf 15906349229) (lf 68725718605853) (lf 3277149) (lf 15906349229))) (node (node (lf 7674566190327676371080) (lf 136901614280857) (lf 1612345298024710182) (lf 123156577386536)) (node (lf 118207768879239) (lf 1477224662940811272) (lf 3080313) (lf 118207768879239)) (node (lf 1026919682631073957) (lf 51132995510293) (lf 3408169) (lf 1026919682631073957)) (node (lf 16040452239) (lf 139103053766869) (lf 3359079) (lf 16040452239))))) (node (node (node (node (lf 1204357) (lf 401455) (lf 139103322218701) (lf 3211631)) (node (lf 1812111379) (lf 12685107355) (lf 127008828350631) (lf 117659824472116)) (node (lf 1253401) (lf 1695949) (lf 140754200363192) (lf 1253401)) (node (lf 56628003282983) (lf 1531274456545656852) (lf 3244331) (lf 56628003282983))) (node (node (lf 13221798021) (lf 1482931) (lf 123710025162959) (lf 3506553)) (node (lf 46731190509587) (lf 1135011022429847708) (lf 7315693613) (lf 1753174)) (node (lf 7969822190145161576596) (lf 1695823) (lf 141304224768237) (lf 7969822190145161576596)) (node (lf 1333091880732508168) (lf 999917878962176198) (lf 3547567) (lf 1333091880732508168))) (node (node (lf 1122313) (lf 101716973625493) (lf 9445746397716005191888) (lf 123154966773776)) (node (lf 99516339626131) (lf 6778560517) (lf 16040706222) (lf 99516339626131)) (node (lf 8117288054694580748428) (lf 1712209) (lf 3227907) (lf 8117288054694580748428)) (node (lf 1532079) (lf 6376104027) (lf 3391829) (lf 1532079))) (node (node (lf 684626317392527492) (lf 101167016493206) (lf 128108474179749) (lf 92369446043676)) (node (lf 1237015) (lf 56630687948871) (lf 2056419) (lf 1237015)) (node (lf 29139809902597) (lf 6107603027) (lf 3424537) (lf 29139809902597)) (node (lf 3288719375) (lf 53332555702301) (lf 3473761) (lf 3288719375)))) (node (node (node (lf 1409359877) (lf 401453) (lf 139103053717661) (lf 3441009)) (node (lf 10403094675) (lf 12550824091) (lf 1044962122311188646) (lf 117661971955796)) (node (lf 153933305790484) (lf 5436448837) (lf 8389615707) (lf 153933305790484)) (node (lf 11745435815) (lf 990910679573217428) (lf 3391797) (lf 11745435815))) (node (node (lf 2617319431) (lf 1466515) (lf 53332690051153) (lf 3375485)) (node (lf 46731190542357) (lf 12819316910) (lf 68726792429613) (lf 138553498501216)) (node (lf 102814874558611) (lf 6375989319) (lf 141304224522429) (lf 102814874558611)) (node (lf 101716168335497) (lf 999917328870719638) (lf 3408201) (lf 101716168335497))) (node (node (lf 22541666164741) (lf 828761849185206420) (lf 9445746396616225063072) (lf 1179664)) (node (lf 99516339658901) (lf 117111747289221) (lf 202317522370640) (lf 99516339658901)) (node (lf 1288081174635429910) (lf 6510223437) (lf 3350935) (lf 1288081174635429910)) (node (lf 7315267629) (lf 9224371956933029675162) (lf 3539285) (lf 7315267629))) (node (node (lf 918828891648401540) (lf 12416622745) (lf 1044961022799544484) (lf 125354795368476)) (node (lf 5838675991) (lf 127008023044231) (lf 1859763) (lf 5838675991)) (node (lf 99517413531813) (lf 14430150867) (lf 3522845) (lf 99517413531813)) (node (lf 7449600047) (lf 68725718556701) (lf 3342691) (lf 7449600047)))) (node (node (node (lf 10000343173) (lf 401425) (lf 53332690034775) (lf 3539313)) (node (lf 12013723795) (lf 139100906021045) (lf 128108608659625) (lf 136353669906516)) (node (lf 101715631349911) (lf 14027432133) (lf 138555311210682) (lf 101715631349911)) (node (lf 11745419399) (lf 1761367) (lf 3522869) (lf 11745419399))) (node (node (lf 4764917767) (lf 169328347856932) (lf 1585320401457348688) (lf 3473789)) (node (lf 46731190509573) (lf 21475344432) (lf 130307430383788) (lf 138553766936676)) (node (lf 1279072873654468628) (lf 14027448519) (lf 1153060608667254972) (lf 1279072873654468628)) (node (lf 128104447385737) (lf 136904298930391) (lf 3539273) (lf 128104447385737))) (node (node (lf 2751602697) (lf 12416606359) (lf 15504023779) (lf 116558433779736)) (node (lf 117110136316053) (lf 116561924366468) (lf 202317387923504) (lf 117110136316053)) (node (lf 123705863938193) (lf 6510223377) (lf 3514795) (lf 123705863938193)) (node (lf 12684992677) (lf 53332555816989) (lf 3539287) (lf 12684992677))) (node (node (lf 97316510998665) (lf 16711622809) (lf 61029808136231) (lf 98967321215016)) (node (lf 10268893331) (lf 4765294601) (lf 3080313) (lf 10268893331)) (node (lf 125906229502117) (lf 14430134419) (lf 3227943) (lf 125906229502117)) (node (lf 16040452263) (lf 123709890978005) (lf 3457381) (lf 16040452263)))) (node (node (node (lf 11074117765) (lf 97318457409680) (lf 6510338127) (lf 3408249)) (node (lf 1220629) (lf 139100905971869) (lf 136355080077480) (lf 125358687682646)) (node (lf 119307817394325) (lf 15906480325) (lf 208915598884972) (lf 119307817394325)) (node (lf 1384489) (lf 1540278906820018198) (lf 3440961) (lf 1384489))) (node (node (lf 13355786375) (lf 103915996995749) (lf 141302345490593) (lf 83572547584016)) (node (lf 83418980732527781374738436) (lf 5704884293) (lf 7449927727) (lf 1884262)) (node (lf 103914654638221) (lf 16040714439) (lf 17249009888) (lf 103914654638221)) (node (lf 8560118009301034123400) (lf 123709622493337) (lf 3260747) (lf 8560118009301034123400))) (node (node (lf 92919001325703) (lf 12013854871) (lf 1603340847750594596) (lf 126454038577176)) (node (lf 117110136283269) (lf 6912860231) (lf 811091) (lf 117110136283269)) (node (lf 123156108116112) (lf 123709085556881) (lf 3178773) (lf 123156108116112)) (node (lf 15906218125) (lf 53332555767885) (lf 3318163) (lf 15906218125))) (node (node (lf 7674638247921714299016) (lf 136901614182553) (lf 1612349146650951718) (lf 125355600674856)) (node (lf 14429659287) (lf 180324605132808) (lf 3080313) (lf 14429659287)) (node (lf 1026915284316102788) (lf 1531274456545771588) (lf 3424553) (lf 1026915284316102788)) (node (lf 1450033) (lf 121510733455517) (lf 3408231) (lf 1450033))))) (node (node (node (node (lf 1204359) (lf 3288703017) (lf 123709890863261) (lf 3285391)) (node (lf 3422724115) (lf 16845873339) (lf 131407143297191) (lf 125356405981236)) (node (lf 13745439023113) (lf 1794253) (lf 140754200232120) (lf 13745439023113)) (node (lf 56627600613383) (lf 121510599237781) (lf 3309867) (lf 56627600613383))) (node (node (lf 7231862348606289805445) (lf 12550840499) (lf 123160269373646) (lf 3539321)) (node (lf 46732801122323) (lf 1564735) (lf 8389501005) (lf 125359358771296)) (node (lf 7969822186296669536392) (lf 5436465223) (lf 141304224768221) (lf 7969822186296669536392)) (node (lf 1333091880732491784) (lf 999917878962176150) (lf 3178821) (lf 1333091880732491784))) (node (node (lf 22541666164743) (lf 103915996881045) (lf 8302034753247350751392) (lf 125353990062096)) (node (lf 117108525670547) (lf 55531042086981) (lf 7449976913) (lf 117108525670547)) (node (lf 8117414155484147122316) (lf 6510223439) (lf 3252619) (lf 8117414155484147122316)) (node (lf 12483674284) (lf 14967087323) (lf 3424597) (lf 12483674284))) (node (node (lf 756688309476966532) (lf 104465954029718) (lf 130307497435301) (lf 98966515908636)) (node (lf 1677910035) (lf 127008023109831) (lf 2056403) (lf 1677910035)) (node (lf 55528894308389) (lf 5704933395) (lf 3473689) (lf 55528894308389)) (node (lf 7449485359) (lf 68725987057693) (lf 3490145) (lf 7449485359)))) (node (node (node (lf 2483101701) (lf 3288670225) (lf 139103053652125) (lf 3457393)) (node (lf 12013707411) (lf 16845856923) (lf 1071984270166769830) (lf 123159530176596)) (node (lf 1261021641035644936) (lf 6241787981) (lf 8389615675) (lf 1261021641035644936)) (node (lf 127005338443943) (lf 972894631594852500) (lf 3424565) (lf 127005338443943))) (node (node (lf 4764803079) (lf 12550824083) (lf 1585320401457348688) (lf 3391869)) (node (lf 29138736029701) (lf 21475344432) (lf 13429788191944442740780) (lf 1835104)) (node (lf 102265051635858) (lf 7449731143) (lf 1153060609606910172) (lf 102265051635858)) (node (lf 128104447402121) (lf 123709622509781) (lf 3424585) (lf 128104447402121))) (node (node (lf 1677795333) (lf 846776247694688404) (lf 1859683) (lf 85772107743256)) (node (lf 117108525703317) (lf 125907840311429) (lf 202317522370608) (lf 117108525703317)) (node (lf 1288081174635397134) (lf 663629) (lf 3416479) (lf 1288081174635397134)) (node (lf 11879686309) (lf 1810525) (lf 3359063) (lf 11879686309))) (node (node (lf 918828892453707908) (lf 16711622837) (lf 1062975421309026468) (lf 126454307012636)) (node (lf 47830433718279) (lf 117661570228358) (lf 1728691) (lf 47830433718279)) (node (lf 99517145063557) (lf 14698586323) (lf 3359007) (lf 99517145063557)) (node (lf 12819243183) (lf 105180088500219139439820828) (lf 3375461) (lf 12819243183)))) (node (node (node (lf 11074084997) (lf 97318524493969) (lf 6510338139) (lf 3391859)) (node (lf 14161207443) (lf 139100906021021) (lf 136904835915945) (lf 138552693194836)) (node (lf 119307817394327) (lf 14832771277) (lf 2072701) (lf 119307817394327)) (node (lf 15503581351) (lf 52232641372183) (lf 3350935) (lf 15503581351))) (node (node (lf 4765048839) (lf 169328347856916) (lf 193520556818512) (lf 3506557)) (node (lf 46732801187861) (lf 21475344432) (lf 138554371571884) (lf 1867876)) (node (lf 88521223397525) (lf 14966989007) (lf 141304224751841) (lf 88521223397525)) (node (lf 6789194545579406164104) (lf 123709622509721) (lf 3162443) (lf 6789194545579406164104))) (node (node (lf 2751668233) (lf 12819308711) (lf 15436906723) (lf 117657945423896)) (node (lf 99516339626117) (lf 125358017388676) (lf 1007715) (lf 99516339626117)) (node (lf 123705863905425) (lf 663569) (lf 3547567) (lf 123705863905425)) (node (lf 11611185293) (lf 68725718605909) (lf 3178845) (lf 11611185293))) (node (node (lf 97317584773257) (lf 101716973658265) (lf 1612349146651181126) (lf 116559507521576)) (node (lf 118207768879251) (lf 5436383241) (lf 3080313) (lf 118207768879251)) (node (lf 125906229436549) (lf 981902380739747986) (lf 3309863) (lf 125906229436549)) (node (lf 12819226767) (lf 139103322218715) (lf 3506533) (lf 12819226767)))) (node (node (node (lf 13221601413) (lf 1466419) (lf 6376087639) (lf 3424633)) (node (lf 15944596496403) (lf 139100905906333) (lf 1941613) (lf 126458199326806)) (node (lf 119307817394313) (lf 13758931085) (lf 208915598884956) (lf 119307817394313)) (node (lf 22542605918217) (lf 1540282755446259734) (lf 3473729) (lf 22542605918217))) (node (node (lf 11208417415) (lf 99517816152213) (lf 141302345474265) (lf 85771570872336)) (node (lf 86321931657363) (lf 6778626117) (lf 7449731119) (lf 138555109113976)) (node (lf 121506840682637) (lf 13893165199) (lf 3162371) (lf 121506840682637)) (node (lf 163831125229612) (lf 136903762026649) (lf 3293515) (lf 163831125229612))) (node (node (lf 84122371432581) (lf 12819161239) (lf 1603336999258325028) (lf 136349643374616)) (node (lf 6641530511650192507012) (lf 6912925767) (lf 811059) (lf 6641530511650192507012)) (node (lf 1351717) (lf 123159329751244) (lf 3227925) (lf 1351717)) (node (lf 1433647) (lf 68725987057749) (lf 3375457) (lf 1433647))) (node (node (lf 7674638256168252850316) (lf 4228341811) (lf 128108608643271) (lf 136350717116456)) (node (lf 14429642899) (lf 180325276237832) (lf 141303956185273) (lf 14429642899)) (node (lf 1026919682362613892) (lf 1531274456545771540) (lf 3457321) (lf 1026919682362613892)) (node (lf 3288719401) (lf 123709890928845) (lf 3457383) (lf 3288719401))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xe62362c2df0731 0x178a363c2e50832 0x98a364c5650c42 0x5bc12846cb844a) (w 0x13641be46cd81ae 0x154c31985c90a36 0x11842f985f50aa2 0x17c22a9c4a10582)) (q (w 0x1b4630586cf8c62 0x15842ac85cf073d 0x106c36ac1110da7 0x1b6620d839e8daf) (w 0x173a36dc0b3046d 0x1b7e2d586dd8c76 0x1784370c6310c5d 0x1b96276848a8dc7))) (q (q (w 0x23609b808d025d 0x5140a482850261 0x1b9e36e8560826f 0x22374c4e10735) (w 0x139c1c646eb818e 0xd8c1bf46ed8a5e 0x1bc606880088ddf 0x2ac11b46f38182)) (q (w 0x1b6237bc4e10deb 0x114423b46d981da 0x1bee06a838c8df3 0x1bf62e7863b0b85) (w 0x177a37fc6310b35 0x1bf41c047018c76 0x1c16310858e8e07 0x1c1e2ff86110ba5)))) (q (q (q (w 0x1712384c4dd08bd 0x1c362f0870b8c62 0x10c4380c7010b9d 0x1c3e2f485e68863) (w 0x1bfc2c647118b42 0x1c562f084348e27 0x71a38bc6210b8d 0x127c299471982da)) (q (w 0x35434c471b879e 0x1b4426a471d8d16 0x13e42aa86248da3 0x17742df471f8bce) (w 0x1c860df83030b0e 0x22391c19104c9 0x15342c447258192 0xdb41c64589837e))) (q (q (w 0x1ca60c882668e4f 0x117a395c22d04c5 0xa9c15b472d89be 0x1cc6206838c8e5f) (w 0x1cce13682710ce9 0x163239ac1cf038d 0x17a42c947378c62 0xe0411c85cb0e73)) (q (w 0x17d430885c88e77 0x1cfe22f83810e7b 0x123a3a0c70d0871 0xa7412547438326) (w 0x1d1e38982b88e8b 0x172a3a0c7410709 0x188430f47498bd2 0x1d3627b874b8b3a))))) (q (q (q (q (w 0x17ea3a7c70b0c39 0x13bc13245fb8c76 0x1d4e28883cc8ea3 0x6fa3aac4e10701) (w 0xc6c18545878b0e 0x112c226833b078e 0x1d663a784f48eaf 0x223a2c2250e89)) (q (w 0x1d7607c875b81ea 0x18ca382c7050c65 0x374392475f8c42 0x8443a3823a8e4b) (w 0x148a3b0c1670e8f 0x84415c47638942 0x9d413786528ecb 0x1da6215853a8ecf))) (q (q (w 0x223b5c5990565 0x1dbe065876d817e 0x15ea3b8c6ff0c5d 0xae23b9c58d0c62) (w 0x32c0954775842a 0x15f4310859c8eef 0x6843bdc2b90ef3 0x1dfe13785088efb)) (q (w 0x1d923c0c4e1046d 0x1e0e2e785590b32 0x16ba3c2c08b0011 0x1e262f187878c42) (w 0x18f23c5c43705fe 0x18642a2478d80aa 0x1e4600085850f1f 0x11a423681d9096d)))) (q (q (q (w 0x1e5614d81c68f27 0x1e522bec6210af9 0x1e5e1258795852a 0xc0c000878f0b75) (w 0x1e6614585148f1f 0x1e6e2a7862f0a3d 0x10e43cec6e30a3d 0x1e8638c824c8f3f)) (q (w 0x11723d1c2d10f25 0x89412647a589ae 0x171431885ac8f4f 0xa7c0e347a985f2) (w 0x59c22f4297852e 0x152e2a6854a8f57 0x116a2a6c2290135 0x17c41be87ad89ba))) (q (q (w 0x222f8c54f0b8a 0x8ac27847af818a 0x1ece2ef84328f63 0x6823dac0c50e89) (w 0x8ac0e347b782ce 0x1eee06b87448f73 0xe642e785590f65 0x1ece28884f08ab3)) (q (w 0x10e23dec353086d 0x1c4c15947bf8dc6 0xd4c21c4713846e 0x1e763ce84328f83) (w 0xada3e1c3b10a05 0x1dc428e47c58422 0x6923e4c2b90f8f 0x1dee02b82110ef6)))))) (q (q (q (q (q (w 0x16043e5c2110349 0xd4c17f85b30aaa 0x1b5a3e7c0570f9b 0x17a42d946d781da) (w 0x15aa3e9c5810fa3 0x12843e4456b8aae 0x39408847d58422 0xd661ac84368faf)) (q (w 0x199a3ecc2c106f9 0x1c5c3194667815a 0x147c26c837e8fb7 0x155431985cb0fbb) (w 0x15562c785930aa2 0x151c2a2c5450001 0x15442e3837e8a8f 0x147c11b863309c2))) (q (q (w 0x15c08945518aaa 0x171e250845a8b1f 0x15422e5c05705f9 0x7f415b45518166) (w 0x65c3dc82628fbf 0x1f8611282488f73 0x1ee4115828b09e1 0x160a3f1c197038e)) (q (w 0x63c0e345838aae 0x1da628b8768831f 0x15c3f2c35305fd 0x1fa62ab85948fcf) (w 0x1e9a3c8c791037d 0x1e2421c47eb84de 0x1fbe2f087c08fdb 0x11b23f8c62f0a9e)))) (q (q (q (w 0x155411b47f38576 0x154405984db0aab 0xe123fac3df0aa3 0x1adc1a982c10f52) (w 0x1fde1a982f88f53 0x6fa3fcc3530e81 0x1f6c1bf41bf8b0a 0x135c22d45858a36)) (q (w 0x1ff62dd83028ff7 0xa6614c8293038d 0x1e8627482870f41 0x18bc1be84d90a3d) (w 0x183a3ffc54f0b8a 0x20062f2860f8c22 0x1f92401c43909aa 0x1e2417c47ed8fda))) (q (q (w 0xd4c16087898872 0x201e16082f8900b 0x1a0a404c8050d6d 0xb643e7880b8326) (w 0xf843a047cf8306 0xf843fc480d8ce6 0x163431885628ff3 0x204636785ac901f)) (q (w 0x1852409c2110f6d 0x155e2d184d50aae 0x92a40ac0210495 0x2cc11c481783aa) (w 0x16c630885b09033 0x2cc333481b8ace 0x207640d81128ccf 0x198a40fc26f0fc1))))) (q (q (q (q (w 0x20743f247cf8f9e 0x9bc365481d80ae 0x208e259846a9043 0x14fe2a0853f0001) (w 0x15fa2a0c59b0571 0x209e2b388258c22 0xaca40cc7e91031 0x18842b24829854e)) (q (w 0x434415c59d0acb 0x1712417c2b7105b 0xd4c3c546ff8dfe 0x2741e7838c9063) (w 0x20d61b683a69067 0x20de0e385250f61 0x11b23cbc2250f2d 0x20ac088483985a2))) (q (q (w 0x2bc089483b8572 0x8dc26d851e907b 0x153e2a7858d0c5e 0x16362b48739046d) (w 0x18be1cf8701086d 0x98a39cc81b0221 0xb441c9481b843e 0x21061a9862e907f)) (q (w 0x13c2421c09d0721 0x1d92422c371045a 0x211e2f385e90b42 0x120c1df87670a11) (w 0x10e2424c7cf020a 0x9d43e7484b8e22 0x13c407a8376909b 0x71c14182870d96)))) (q (q (q (w 0x65c3f5824b03aa 0xc2434586f3044a 0x213428483b905de 0x1f3c24284830086) (w 0x144c36146f39092 0x120c1dc85089093 0x1fda426c7cf04ea 0x1604409484f8b5a)) (q (w 0xb0417c85b30bd2 0x186402585448b67 0x2e418185bb0f9a 0xe041e883dd014e) (w 0x213c31885c506fa 0xaec3c9454586c6 0x60c2d986b50a8a 0x120c379848505b2))) (q (q (w 0x15160c986810d46 0x15122ddc05f00f5 0xbbc192830506a6 0x20da2a2c84d0086) (w 0x14235882306ee 0xb4e16982d5004a 0x8ac002837709e1 0x149425981c702f2)) (q (w 0x16ca2e2c46908da 0x1ea22d9c66506a6 0x16ce2d980b707c2 0x20123d4c0550f99) (w 0x16cc0988147079e 0x1ea43234837823a 0x7540e7807d106e 0x47408f8005004e))))))) (q (q (q (q (q (q (w 0x16cc35b411d8386 0x474034c0690b67 0xcd408b86830fc6 0xb4c2e28509067e) (w 0xb6413a8545060a 0xddc11881970306 0x21341778309000a 0x12143e786f30326)) (q (w 0x71a08ec0430906 0x974278884900d2 0x60c009801b0242 0x8ac098401b84ea) (w 0x50c0a4852709e2 0x16cc02182970ede 0x141bb811d0036 0x151418282d30b8a))) (q (q (w 0xbbc184818305b2 0x65c3e7884d0086 0x121437982310326 0x4b4156401b8906) (w 0x51c1e7880880d3 0x16cc14b876f00d2 0x47602182d90306 0x11440287cd0cf9)) (q (w 0x14cc0a883cf0242 0x139c0e184b500da 0x1dbc034809b055a 0x98c2d9811d052e) (w 0x6c3ae8009045a 0x8c42a282d30b8a 0xbbc1848305032e 0x64c242884d0086)))) (q (q (q (w 0x120c0c182d90de6 0x141434c87cf04ea 0x6e3e782750906 0x6c034c3bf0a11) (w 0x6e3e7848304ea 0x13c2036c0b70aa9 0x6a08ec28f051a 0x114090401b8ed2)) (q (w 0x51e14282a28263 0x179c2f485a10571 0xae2147c439051b 0x179c3de42d3841e) (w 0x106c15c85a10bd2 0x9d403444858422 0x149e13a850880d3 0x9ec28445458772))) (q (q (w 0x16ce0ea82a48aab 0x1f3c24182750a09 0x9bc282401b8036 0x18442b381128b8b) (w 0xae22f3c1a50afe 0x1dec34146f38b3a 0x149a3b4c1930306 0x120c3b486630782)) (q (w 0xbf23b4c01b0d5e 0x1f6c1be477b8fa6 0x4423d4c2c10a46 0x15fe2bf86110ace) (w 0x20b415c47cf834a 0x1f8e1b6838e8fa7 0x17ba036c3ed00d9 0x137c22e48098c76))))) (q (q (q (q (w 0x16542f98239105b 0x18e431985a50c42 0x1bbc3ed851e8b2b 0x142241bc0b707da) (w 0x15c2f348498762 0x213617383c28bcf 0x11da427c0570349 0x1bba428c39d09ba)) (q (w 0x22c07046ef87da 0x21561da850690a7 0x141a42bc3ed06fd 0x70c15648598776) (w 0x1154246485b8382 0x40a42fc49310bb 0x17ca430c0050006 0x118428e88638ebe))) (q (q (w 0x219e14182a490cb 0x20561128815103d 0x21a61b984230749 0x21ae07f83750751) (w 0x42a436c0ff0011 0x1c1c1ce486f8ad6 0x5f4124487188fa 0x992439c1c3044e)) (q (w 0x131243ac0410086 0x204417e4877867a 0x21ee0eb814890f3 0x122a43ec4dd08f5) (w 0x1884306487f88aa 0x98c0f9819a9103 0x4a2441c4ef0ea2 0x5c12648858076)))) (q (q (q (w 0x1482443c0d10256 0x12ac444c3830fb6 0x18842f9488b858e 0x188639e845a8be7) (w 0x11222ffc6110bfd 0x14721fcc42307f2 0xb64248473d8942 0x223e0c184b9111b)) (q (w 0x219616084a110c9 0x120e1d4848304c9 0x22460c180e504c9 0x4922fac6110be9) (w 0x1422308c129002a 0xa0c2d948938926 0x16ba2d9c24d0496 0x220626a85af9102))) (q (q (w 0x225602a83570602 0x98244bc2d90919 0x1d7c30f4899832e 0x186a30fc4f50a3e) (w 0x13d41cf875f8dba 0x1d7c1cd489b85be 0x20d244ec36309ea 0x1d3c1bf489f875e)) (q (w 0x20242e7474f89ea 0xb7c160839d08be 0x7bc39a45cf88a2 0x202601e848c8e6b) (w 0xc02450c0d5071d 0xdb445048a386ae 0x229e18c844c914b 0xc022a5c54b0001)))))) (q (q (q (q (q (w 0x66413248a980aa 0x22b61f686729157 0x147a457c2830559 0x5dc12648b187da) (w 0x22d60fa82609167 0x89436581f304c9 0x22e628981c7116f 0x22ba45dc45108f1)) (q (w 0x22fe36588bd916e 0x932460c75910ad 0x1bfc15a4817902e 0x230e220812a8dff) (w 0xad42d1c5a50b45 0x23161538260856b 0x11ea463c35709a9 0x86a464c2df08a2))) (q (q (w 0x22fc12548cb839e 0x84c31e48cd844a 0x233e04884f08c7b 0xe32468c03f04c1) (w 0x2dc42b48d38802 0x15c62d2857091ab 0x11ba46bc4630a5d 0xb0435a48d989ca)) (q (w 0x740eb817c91b7 0x22961d988a491bb 0x222a40ac26f1029 0x84c44a488b87d2) (w 0x15262a480008427 0xc0a000c5430001 0x16e418145438b6e 0x16e62de83028b6f)))) (q (q (q (w 0xc0a2dec5bf0605 0x17b422943038b82 0x138e30b84e288a7 0x138a2b7c63b0add) (w 0x17a42b444e38c62 0x15b62d2856c8ad3 0x22a1c6290a85 0x18ac2db40018c56)) (q (w 0x157e30c855e8b4b 0x16a22bac6190ae9 0x181c2dc45a98c32 0x156e2ee855a8b6f) (w 0x16f22a4c5dd0a91 0x165c2bc45b98bba 0x165e3dc82668af3 0x13ac291849f08dd))) (q (q (w 0x11be1c9838f079e 0x8d22dec74d0571 0x1e422dfc1670e5a 0x5942e0c2230442) (w 0x5f22eec23b046e 0x17a61268817002e 0x16fe39b86cf0b7d 0x135c2cd86cf08b9)) (q (w 0x59c25087d50572 0x153e2a7859a8bdb 0x982303c1930919 0x76c29846178b66) (w 0xc742738619896a 0x1004376838d0726 0x8760f7821c8c53 0x18ae0b882290499))))) (q (q (q (q (w 0x18c627c874b0565 0x18ee10a84a1118d 0x16e2396c2e10a8d 0x1ada3a5c421083e) (w 0x5bc126474d8582 0x186429747b9844a 0x1f561b880088c33 0xea22f6c2110bd9)) (q (w 0x7dc03c489581ca 0x84124407983de 0x21ce439822703ef 0x1b8422e84d70a35) (w 0xd943c748c78d9e 0x2b41c2436786ce 0x23861a9830091bf 0x1bca3f8c7f10a45))) (q (q (w 0x238e08986f38aca 0x1cdc3858755046d 0x23961d885068eab 0x1e460c281870f21) (w 0x92c01081d902f9 0x14d429884e90492 0x89c439824a91cf 0xd2c1a8830291d3)) (q (w 0x23b6274853291d7 0x128c26648ef896a 0x23ce27383a891e3 0x1c6e21c871b09a9) (w 0x1d9247ac4170865 0x13f447bc6270b46 0x16e430184ae91f3 0x13f44128622895f)))) (q (q (q (w 0x23ee1e888f48c07 0x23f605180e70219 0xae247fc1f11195 0xa3421b49018b46) (w 0x240e4808626851b 0x1352482c02505ad 0xc04483c1a708b2 0x183c359805706a6)) (q (w 0x16742cf857d0f0e 0xc02484c5bd0572 0x10e2485c0570582 0x3ac088490d86a2) (w 0x844484490f808e 0x1d8e37087629213 0x404436491187be 0x1af40cb87949227))) (q (q (w 0xc343fd851a922b 0xd423d430d8956 0x79c0f088ba922f 0x134058811283cf) (w 0x24662fa86229177 0x246e22884fb08ba 0x2476196833108ed 0x189a48bc033122d)) (q (w 0x13ec088891f8ad6 0x248e228845a9243 0x2496188831308c1 0x176c051809f07e5) (w 0x27e3fe85b70a8e 0x7960f181e5029d 0x13f2493c31308b5 0x114448b4929923e)))))))) (q (q (q (q (q (q (q (w 0x24b61b683909257 0x1472497c49f0a5d 0xd1c17f47fb8ff6 0x24ce01280089263) (w 0x69a49ac2a90565 0x1892413c113104e 0x24de27e83010fa2 0x69a49cc19904d1)) (q (w 0x104c1d546038c06 0x1b24088493b85b2 0x7fc1038586927b 0xadc3bc81a483ff) (w 0xd961b2837c927f 0x25062b2859d0565 0xbf2415c82b0225 0x218c22d4943858a))) (q (q (w 0x251e2fe847a928b 0xe341c7831b05ad 0x252e00280c91293 0x233445f88730559) (w 0x5f2439c821116e 0x22fe13787e1102a 0x243c47e88bb0a8d 0x243e15d82fc9177)) (q (w 0xe023e3c7c70565 0xec41c6494d8e16 0xb6444a494f86da 0x60c07287ce912b) (w 0x254611282610d96 0x60c2b287d704c9 0x1f5e15b893f0b3a 0x8941378951054e)))) (q (q (q (w 0x242648480570422 0x24fe07282d90759 0x254608986c9086d 0x1c36219870d06fd) (w 0x220fbc1f70495 0xa64125495386ea 0xce4262495581b6 0x256638f843892af)) (q (w 0x116a0f3c1e7056d 0xe92255c2bf0956 0xc7416b495b85b2 0x247648e843692bb) (w 0x2474194832708ed 0x257e20e8436923b 0x187a4b0c61d09f1 0x1da4245496389b2))) (q (q (w 0x25961dc85068ed3 0x1ba4b3c70f0c49 0x4e03f80810026 0x92a037c0e504cd) (w 0x14dc2834081819a 0x1d3e1b1874e92d3 0xe4a4b5c3c112d1 0x12843fd496d8802)) (q (w 0x135c26e888892df 0x17dc3a483829113 0x2224290845b09b2 0x11c624f84708707) (w 0x1e2a290c03b1011 0xec093480985be 0x2514291488984ca 0x1c041cd49458942))))) (q (q (q (q (w 0x259c21b47018866 0x121c0cd496789ea 0x259a243c04303ea 0x1d441d4496786a6) (w 0x106c380497181fa 0x25ce19d82f08e03 0xdd41d48975874e 0x12ec16e847692ef)) (q (w 0x134c400843892f3 0x25f607d812892f7 0x25fe012846502f9 0x260609280390255) (w 0x5f23dfc7bf0a45 0x26161268983902e 0x4c243ec87d0d89 0x4c61c08301013a))) (q (q (w 0x122a4c3c0cb0011 0x10da4c4c4890036 0x1154234498b8836 0x7e445a498d8926) (w 0x263e1b683a8916b 0x20824c8c19910bd 0x237a468c22511a2 0x11544c448df8582)) (q (w 0x124c28249938926 0x3a4077854a932b 0xe7c3838476932f 0x171e22885c69333) (w 0x1cfa4cdc2bb0715 0x1c9a4cec4510582 0x17ec428499f875e 0x100429a48518dba)))) (q (q (q (w 0x268e31083809343 0x263a4d2c0d71165 0x1eb41c049a78202 0x26a6228845c8f5b) (w 0x1fc23d7c0d70f5d 0x13e24d5c3e3094e 0x115427849ad8ebe 0xe2c011838c935f)) (q (w 0x26ce03087769363 0x24ca4dac56b0219 0x26de128824b0452 0xe624dcc0ab0219) (w 0x1ac09b49bb935a 0x26f605b823680d7 0x246627d891908bd 0x17e2225c35b0895))) (q (q (w 0x1b9c08649bf8fd2 0xe9c19d83a88dcf 0x270e1d883a69383 0xe3a4e2c27b0495) (w 0x117a4e3c38d0636 0x17822c8c5910bea 0x1fba3b1c7c10ec6 0x1f442e547ef8e16)) (q (w 0x124c28145cb8c02 0xe9402083a69393 0x273618e84b49397 0x272a174c2e90755) (w 0x140a4e7c36d0762 0x1bb6376896d08c6 0xe4c277852d0495 0x33c39849d19142)))))) (q (q (q (q (q (w 0x27561b683b313a7 0x26a453c8a70a69 0x3dc060822906ea 0x27661b8838c93af) (w 0x1d4a4edc1dd096d 0x139c29747538846 0xc5418c838b13bb 0x278624b850893bf)) (q (w 0x134a4f1c7870b39 0x18dc29149e58422 0x27a6067894e93cf 0x1c9a4f5c41b0865) (w 0xe9a393c0d50766 0x8b413249ed86e6 0x52e0a5863093df 0x22224f8c1930375))) (q (q (w 0x54c092488981f2 0x27d6397826893e7 0x24ba4fbc3bf0a0d 0x138a497c45b079e) (w 0xecc3f149f98466 0x10e02182f093f7 0x98a4fec20f034d 0x10041c549ff89de)) (q (w 0x280e0c982649403 0x49a502c0d50499 0x25c2503c0190046 0x109a504c03b007a) (w 0x8544814a0b860e 0x87c11b490389fa 0x283e2ba818a941b 0x92a0ebc1d702f1)))) (q (q (q (w 0x5c43d34a1184d6 0xbb44a94a1384d6 0xbf24a9c3ab074e 0x67e46482df033e) (w 0x285618983c50605 0x5e250bc3bb0a05 0x7ac0c44a19804a 0x181a50dc47708f6)) (q (w 0x2e42a54a1d88aa 0xf7c3ff4a1f814e 0xdc4064854c8fff 0xfdc1b987529443) (w 0x17062e082368ea7 0x288e07e83b70755 0x117250ec4951439 0x17ac3de4a258942))) (q (q (w 0x289e2cf82b88f7b 0x432514c41b12cd 0xd8c2e749299252 0x2324383839e8b9f) (w 0x64c130470785be 0x233e14588ce9457 0x432516c2c10701 0xb7c36b49419282)) (q (w 0xefc45046d780ae 0x1c8e0808722945f 0x28c613280e51251 0x1ee2519c2c108bd) (w 0x44a3dcc26b01a2 0x6ea48fc4f9123e 0x187251ac16f002a 0xa9c31848c7918e))))) (q (q (q (q (w 0x21fe0cb887e946f 0x93251cc09d1251 0xc7416a4a3b89de 0x28fe13d89f6947b) (w 0x231e25088c709ed 0x2906245833d05dd 0x290e07c805d0241 0x8d2522c2730a11)) (q (w 0x291e27c86270fd2 0x8d2486c3dd1219 0x25aa524c57b0e6e 0x14dc50b496b84ea) (w 0xcde19b844c9497 0x229a526c2730a09 0xebc4694405880a 0x9c409048a786da))) (q (q (w 0x276e19189da949f 0x270a468c26f11a1 0xc5c4ef49c386da 0x277e1388a42862f) (w 0x21ca4bbc00712ed 0xdc44a5487384de 0xc36187830c9297 0x290e1e883dd0605)) (q (w 0x1e323d5c4510f55 0x27e41c0478d80ae 0x294e0b5823894a3 0x117a52ac45709e1) (w 0x17ec2d885f5033e 0xd8c3ec85c30b92 0xc7429a4a5788a2 0x296e137850694b3)))) (q (q (q (w 0xe0452eca1f1485 0x3a41ce4a5f8fb2 0x8e2530c2df06d6 0x1f6c42b42398b22) (w 0x164626d84e10a3e 0x298e012846505ad 0x114423bc2df08ed 0x299e016818894cb)) (q (w 0x6ea040c2770101 0x22534c05d0322 0x38a535c0fb01ee 0xe72071c0070006) (w 0x7ac2604a6d85be 0x14fc2ae80ba94df 0x3544c18a048177 0x29c620d86a49307))) (q (q (w 0x12843d2c7a50e79 0xcde19b844894e7 0x29d60f081eb09a5 0x284253bc3af1401) (w 0x14ec4fb4a11844a 0x324315894a94f3 0x3b420f839a8c57 0x1b6e11086da94f7)) (q (w 0xd6e1ae835b0615 0x10ca53ec0ed0221 0x1c8253fc437061e 0x12645224a81868e) (w 0x197c1d986a09507 0xec41df86568d43 0x216c0c046a18d42 0x1a341dc8654950b))))))) (q (q (q (q (q (q (w 0x2a262db85da950f 0x622545c3c7084d 0x20c48b85490aee 0x20c042814c951b) (w 0x536171847a810b 0x2a1a547c0f30735 0x992543c4f30d42 0x59c33c4a918dca)) (q (w 0x287c1814a938d3a 0x2a5e1da8968952b 0xbe254cc35309a5 0xe9a54dc34705b6) (w 0x296254ec37501fe 0x5c0dc431b8636 0x13a42974a59837a 0x2a860558668953f))) (q (q (w 0x2a8e41b84db00d9 0x7760ee81db0291 0x116a552c18f091d 0x9b445b487990f2) (w 0x20d607e8834954f 0x175e2a185d707dd 0x2aa60e081c50541 0x2ea555c26b0fc1)) (q (w 0x10543fe40bb8106 0x9b44594aad8832 0xaf43c74aaf81a2 0x2ace0c184909563) (w 0x228255ac167034d 0x260412589b709de 0x22c09549b781aa 0x12a43904ab78252)))) (q (q (q (w 0x295e1608a569573 0xb5255dc2df05f1 0x28642344abd8046 0x3e41774a1988d6) (w 0xfe01f8884957f 0x2216112826d1305 0x26c24c1c36d14ed 0xe9a53bc40106da)) (q (w 0x8941304ac18ea2 0xa9c07282689587 0x21f616f887c958b 0x146a15ac2b50c29) (w 0x69a563c50d07ae 0xa9c0374ac980ae 0x1b742fd887c80df 0x2b2e25e872090fb))) (q (q (w 0x1ea2566c0d50495 0x15242bb4acf8942 0x8ea569ca1b15a3 0x2cc3aa4ad582be) (w 0x116c40882f895af 0x16be2d78a989023 0x129625284a30e41 0x69a56cc1670469)) (q (w 0x2b6e15c87798ef2 0xd9616083d706c9 0x114449583971435 0xafc493843895bb) (w 0x15c1804927869a 0x2b862c488ea95bf 0x146a571c21109a9 0x23aa572c50d078a))))) (q (q (q (q (w 0x2b9e219843707a6 0xac2574c50f0a39 0x8143904aeb841a 0x2bbe00c812a95db) (w 0x1772578c2ad04d1 0x20fa579c23b02c2 0x135c23c4af581b2 0x6fc2af80bc95ef)) (q (w 0x7a40f684788abf 0x2bee069812695f3 0x43a384c2c10e11 0x24a2023c04701de) (w 0x176c1f84afd81da 0xd8c51643f18b6e 0xabe0f482ae8b6f 0x10cc19383d10ff9))) (q (q (w 0xd8c21b839914fe 0x152c1b283028bb7 0x2bfe47c868286cb 0x68c0d381e10315) (w 0x24a44cb8a4283c3 0x1c2c1b1837f0832 0x68a580c4fb0c3a 0x8440d34b03806e)) (q (w 0x2c1e02b8a7c960b 0x2c261ce82f5021d 0x15ac58080110225 0x1c2c1b183810c4e) (w 0xe02580c4fb0c3a 0x1352584c3631612 0x7fc2de4b0b842a 0x189c2b5858e83ff)))) (q (q (q (w 0x5a411d4b0d89f6 0x3341368744961f 0xb0c16d878e9623 0x2c5658886729627) (w 0x12322edc5470bb5 0xfac3c74b178332 0x198a1ecc0b507b2 0xcbc2664b19962a)) (q (w 0x58411d4327864e 0x152c1b28452865f 0x82410081be88a7 0xfa41eb87fc8403) (w 0xaa415581be9637 0x20c05c85da963b 0xd61b18399006a 0x2c4a2edc5831609))) (q (q (w 0x287a582c2bd05c2 0x2c14181839d01e6 0x107c0538363057a 0xbc5814b138842) (w 0xcc01581a29607 0x75a019cb03073a 0x1e4423c41a3803a 0x75e26f82230442)) (q (w 0xc0a581c2230a95 0xbf250fca1f0842 0x2258fc2e10096 0x2941ec4b2181f2) (w 0xf662598178814b 0x118205dc0f30175 0x1b8429144618942 0x1bf637e8a6c9647)))))) (q (q (q (q (q (w 0x286a592c35312b1 0xbc1ce4b27922e 0x28c4cb81110a96 0x136c11a4b2986c6) (w 0x2cb61358afe9657 0x1d3a597cb2b0a3d 0x77c3ca474f813a 0x2b43a286729663)) (q (w 0xb841ce4b33813a 0x2cde228845e966b 0x1ada59cc39514e1 0xd8c50987590fb2) (w 0x194a3a7caff0e9e 0x1d66333864f016e 0x1a1e34380b30cb5 0x1b741bf8b1306f9))) (q (q (w 0x13ec30e861b0e16 0x1d3e1b1874f0d16 0x2c04589c0b11651 0xc0c5898afc9603) (w 0x432589c74f078a 0x3e43944b2981da 0x2cee07689b88e53 0x8840e582ab0e41)) (q (w 0x26f411d85bd0c62 0x2dc27a86270fd2 0x3cc59a4b3d87d6 0x8dc1618b02966b) (w 0xd8c59a8a1f0702 0x283250fc4210606 0x5c45554a0d813a 0x6dc0f782989557)))) (q (q (q (w 0x1d74030816f0d9a 0x8940c98a0304c2 0xb7c2288a1a8d9b 0x1adc59a86cd0d7a) (w 0x15d433180cd1426 0x17ec2108b1b1626 0x189c30d856b0dba 0xd8c3458b2d09ea)) (q (w 0x19cc1f488f90d06 0x1af2366c74f07da 0x29b416c8b03943a 0x1d342a380f1073a) (w 0x2cfe1b18b350586 0x1fa438586dd143d 0x13d4313861d0c36 0x1d3c1f483c50d9a))) (q (q (w 0x10645808a428d9b 0x186c36e86270ad6 0xc441c04a1f89f6 0x1d14210809d07e2) (w 0x1d3c1e283630266 0x2c0659686cd0d86 0x1adc0c48b311555 0x1af42b98add08fa)) (q (w 0x3a40088a030002 0xcb419880e501de 0x2c4c1c089290226 0x2c0433983eb015a) (w 0x1a0c1b18225165a 0x15ac36686c311f2 0x1b7430e870b0c4e 0x287c27d861b0bf6))))) (q (q (q (q (w 0x2bf250fc74f0cc6 0x198c50f868b0166 0xd8c59a80a4943f 0x1c2c59f8380814b) (w 0x23e434183630c3a 0x10843fe80a509ea 0x1b0c58a83eb078a 0x26b43a78a1f0d9a)) (q (w 0x19cc2108b3c814b 0x2ce435783c502a6 0x1d3c50f80a50d16 0x2c743ef81b687d7) (w 0x1adc492816902be 0x29c0c98a1d0a8e 0x29b459a83810d7a 0x9c41e283f10622))) (q (q (w 0x1c2c31385a31672 0x184005861d0d9e 0x3941ce82d90eba 0x1a2c27d861b0dba) (w 0x1a0c3668a1f014a 0x2cf41b1874f11f2 0x1d3c052868b078a 0xc3c18881308fbf)) (q (w 0x1f7c59e827107e2 0x1c2c59c83c506c6 0x13ec31287d10c3a 0x1b3450f80a50d16) (w 0xfac3a788f90d06 0xe40db40a58842 0xfae1168a028263 0x19ca1f8c1cb0571)))) (q (q (q (w 0x2c0c3a646cd87c2 0x22723a7c2d905be 0x1f7e052866301da 0x2272492c2251405) (w 0xb7c4dd49ad81ca 0x9dc4d689250d7a 0x23e434180a506c6 0xfac00449ad8fbe)) (q (w 0x48416f80610d7a 0x9c4357815313be 0x27405b8673006a 0x3943ef88f90d06) (w 0xe64312870f113a 0x1a2c27d861b0dba 0xd60528363135a 0xe6401a874f0701))) (q (q (w 0x187430d870b0dba 0xd8c052868309f6 0xb0c558403591f2 0x28c058854a814b) (w 0x2e42a38b1a8147 0xb0e1c0837d014e 0xbe23efc5750ff9 0x89430b489d861e)) (q (w 0x125c520848c8c2f 0x26ee43b848a935b 0x128443c49df891a 0x6f422782d9008a) (w 0x1af424b848b154a 0x7bc3a686b70b9e 0x22dc45a826101ca 0x57c14c8293031a))))))))) (q (q (q (q (q (q (q (q (w 0x1b043f5824b102e 0xa4e01a82251426 0x21e60a983c10249 0x1b02400c80109a5) (w 0x2b43314a1f806a 0x274466875d0ce6 0x2a963f5816f1483 0x21da558c3531315)) (q (w 0xa4c3614add83f2 0x25c00442938e8a 0x1b023a2c45709e2 0x27401a8293154a) (w 0x1d7445b4aa58d16 0x2043f5829902de 0x40a040c225019a 0x63413081ef0262))) (q (q (w 0x31412382250532 0x113c3a6873e8263 0x267435e8497091a 0x40c0c888750d6e) (w 0x4c440f8aab02be 0x3141128363072a 0x9940c880088263 0xa4c06280d70262)) (q (w 0x287c1128aa50102 0x14dc42682ee8103 0x1d1206bc509091e 0x4c60c681930f42) (w 0x1adc123c99d0d79 0x125c06b8a4c8527 0x185c3ca88b50526 0x284c1b1839506f2)))) (q (q (q (w 0x1d740af82250496 0x284c09887eb02de 0x1fac0b782250496 0x6f424b824681af) (w 0xe414187350d6e 0x57c06b88d10322 0xd8c50987eb0496 0x22c37840d7844a)) (q (w 0x2a9406b808b0206 0x4c61ca8a1f0102 0x22c00180f901c1 0x2a941bc80d70262) (w 0x16ca06bc081143e 0x2082098c24b0f2a 0x233c0044247917a 0x2aac0b68457038e))) (q (q (w 0x4c41238815103e 0x208445b82650322 0x287c04080d7124a 0x2b743034081844a) (w 0x13b413384970dca 0x20434540d784ca 0x91e24b85048103 0x204139826b0d11)) (q (w 0x1fbc3ec4081806a 0xd8c37e87d88527 0x185e1f0829288af 0x11b4235831d096d) (w 0xb7c20d85588de3 0xc6421484448dfb 0x18642978305060e 0x1d1626382f88853))))) (q (q (q (q (w 0xa4a3d0c5a30c29 0x1752149c6a907be 0x8c51e47d990de 0x1c623f7c46d08d6) (w 0x89e1258251044e 0xdf238cc4a71571 0x24bc1be46218c42 0x21be16a8792909b)) (q (w 0x188245ec5b105fd 0x1c2c52846218582 0xd8c53685cf0ba2 0x117a2e7c4510582) (w 0x1b3c27183810466 0x29c22942338e16 0xe0422d832705c2 0x1c5c2f9860f073a))) (q (q (w 0x18b431986350dba 0x219439e85cf02d6 0x12843d483e90582 0xb841b2445386c6) (w 0x1d24305839d064e 0x17bc2fb86cf0dba 0x268c22d80a70172 0x1ea41f4845309ae)) (q (w 0xd9625083630582 0x23541f6874913cd 0x164c2b48b2888a7 0x26d431c445b846e) (w 0x147426d845a89c7 0x116e04080b309c6 0x81418184bf099d 0x5ac0b485c1132e)))) (q (q (q (w 0x18d42ca87e90c1e 0xd9225fc0ef0c72 0x114c339887901ca 0xd9604083630942) (w 0x1c5c1b2809d1459 0xd961b1873d0c66 0xb04092809d1345 0x19cc0a989b30eba)) (q (w 0xd9426b84a108a6 0xd9604083630782 0x114e0778049021d 0x165604080b30cc5) (w 0xf5c33184bf09c5 0x1cf42ca85851116 0x12fe04084a106c6 0x198c059874d1345))) (q (q (w 0xd9425084bf09ae 0x1b0c139808106c6 0x12e424744bf8a72 0x16160c980d689c7) (w 0x26cc43c89810eb5 0x1a1c33683c102a6 0x1656118809d016e 0x11c225fc4bf0d6d)) (q (w 0x1b8456b851d0576 0x17542e887e915aa 0xb443844718166 0xbf41a484c70586) (w 0x147428f837b05f2 0x1744370870b05be 0xd8c53685d30b62 0x18b637482368587)))))) (q (q (q (q (q (w 0x2c2238bc2e10f1d 0x164c36e85690e92 0x64c4d6475b8b16 0x11ac22a86bc8f1f) (w 0x8ec238815f14da 0x116c3ad849f0a32 0x1544059849906c6 0x20a4131445b8102)) (q (w 0x198c076845a88e3 0x12fc24c8a450782 0x116e29d86c30a72 0x201a25fc6fd0d61) (w 0x21d400445398b5a 0x16c42f2898a8dfb 0xd4c16f88070eb7 0xb423d47a98d76))) (q (q (w 0x16c42ff84d705fa 0x2cd407985d30586 0xbe2079c2df06c6 0xd241cc82c38dbe) (w 0x3cc2a583030842 0xd8c1f483d706f6 0x3ce05c80a705be 0x106c4c5887d0bbd)) (q (w 0xfa41eb87208dbf 0x219624c85089053 0x10c61a984310d89 0x238a438c5471639) (w 0x1ba243cc053042a 0x1b7439082370842 0xaa4155820d0e6e 0x25043e985630ac2)))) (q (q (q (w 0xaca3e9c0ed021a 0x1b9c536482b9056 0x21f624c8a4c8dcf 0x9cc35b83650cc5) (w 0xd9622d8a1f10fa 0x3ce1b180f3159d 0x198413e83c10a0d 0xd9650f845b06ca)) (q (w 0x15441f483d70fa5 0x2041b287d38166 0x233e13982469117 0xb7c53287451345) (w 0x16c446786bb08a2 0xe042e185c90bf6 0xd8c43e86b511b6 0x2041b280b31116))) (q (q (w 0x268a1b2ca1f08b6 0xb041b184a101e6 0xd8c149808108a2 0x3ce50f845b119e) (w 0x1a9c1ef88cf097d 0x287c43e836301e6 0x1ad2079c36508b6 0x1ab443e88cf0f52)) (q (w 0x3cc22d8a1f06ca 0xa4e16c84e281e7 0x71a1b2c4b10615 0x185222dc219042e) (w 0x14dc35744bf9202 0x1ab650f80f309c7 0x9cc2c247459672 0x1c2c52e837c8b0b))))) (q (q (q (q (w 0x17843a782e105b6 0x1d141b1898b0c5e 0x1ea604086ad06a6 0x18bc2f0874f1299) (w 0x1d143d483631316 0x262a3a7c6ad06a6 0x1ea636286dd0bbe 0x1d3c07285850d7a)) (q (w 0x1ab450f836306a6 0x25ac35446ad8e8a 0x1972123c27d048e 0x1b9a123c247119e) (w 0x9cc28346e786c6 0x1c2c367884c8e8b 0x29b42e785d10a16 0x173e22882c106c6))) (q (q (w 0x1b3c119850b1099 0x12f454642338e16 0x8cc2fe88c90df2 0xd8c16084510b9e) (w 0x1a9a285c0b905be 0x142c139887d0b2a 0x1be2285c247033a 0x16b42fe8807098e)) (q (w 0xb0422889a30466 0x8cc43e86b68467 0xd8c12382df0a16 0x91e46786bc8467) (w 0x91c05980ed0dcd 0x3cc50f86ad0466 0x106c3d440f38102 0x3cc123836306a6)))) (q (q (q (w 0x19ca079c6ad143e 0xb0439d4233816e 0x154451424782ce 0x142e1aa88a8898f) (w 0x1cfa2cac60f1531 0x91e12385cf89be 0x1a9e16c818310bd 0x91e0b382c1048d)) (q (w 0x8ea373c7d914d9 0xf64236474f8fd2 0x7c443f43d988d2 0x1ea625a853283e3) (w 0x8ea3ecc74f0c4d 0x2c7c52f4807901e 0xd8c3e887491536 0x9d4283480f8582))) (q (q (w 0x15062df8540909b 0x209a43ec96b0cc5 0x103c297405180a2 0x1c3c4c5440f8962) (w 0x1fa4197488b8c26 0xf741e885d5095e 0x145c21886c50976 0x62a451c363048e)) (q (w 0x69c53a804b15a2 0x203c2c086131026 0x29c05c86b702ce 0xb0a05cc21106a6) (w 0x10c416f86c506f6 0x1a0a0c5c35306c6 0xc6430c42c3890a 0x57c3f98ad68b03))))))) (q (q (q (q (q (q (w 0x84408988270ac6 0x11541e0866300ae 0x91c35b89c90926 0x131c32647f386c6) (w 0xc2c2df835d0b5a 0x113435b874d0a22 0x54c19b89c90852 0x198c33983c10812)) (q (w 0x1abc3f980b3016e 0x1132263c2c3072a 0x2bca3f9c3c102a6 0x3bc0c285630e6e) (w 0x15c37385e70226 0x1abc1b1887d0422 0x131e26386bd0586 0x1abc26380b310f9))) (q (q (w 0xa0c15042c38586 0xb0e1618682898f 0xf622c0c5810a5d 0x15c47143d985aa) (w 0x12e444589e4901f 0x22a629b86af1326 0x183c54c88a309a9 0x8441b186c50ba6)) (q (w 0x22a435e8a7106a6 0xd8c1ca82470d6e 0x91e29b86af06a6 0xf4458f8a9b1529) (w 0x1f92451c37b07ba 0x10540528b050096 0x228c1be842f0832 0x184c38587870e1e)))) (q (q (q (w 0xd4c1b1860b0c1a 0x264c05c404b814e 0x29c40c540b988e6 0x2a6425c80b90d7a) (w 0x1abc10882470096 0x209a025c537072a 0x12c16140b982be 0x2c72025c68b0d06)) (q (w 0x2b2a0c5c2ab141e 0xf2c1bb42478976 0x8ac3d882910132 0xa461d988348133) (w 0x29da161c225155d 0x9c439443cb875e 0x1ca613589248c27 0x29ea41ac27114d1))) (q (q (w 0x3b405d48a386d2 0x16461f685908177 0xe4423381d91399 0x92c274853309de) (w 0xa7406d8251081a 0x22a629b885888cf 0x240e082ad11a1 0x1ed43dd88e9117e)) (q (w 0x264246ac26f053a 0x1ed446a800910ea 0x1eee112826f0f76 0x1aba46ac057104d) (w 0x2354331896b0c2e 0x57c35b86730422 0x1bfa46ac26f0fc2 0x1d341308381054e))))) (q (q (q (q (w 0x8441128473122a 0x23563dd826f11aa 0xf841a984b912f5 0x19cc35782111326) (w 0x235424985c50a6e 0x12c1b186830f76 0x1cbe2d0872e8f77 0x198c02b80ed0dcd)) (q (w 0xf8453884308dcf 0x1b9c4b58b150d5e 0xd8c1ca86bd0d06 0x239a373c7bb0096) (w 0x1b9a3ddc29d0812 0x14c08946e781e6 0x163e2c7867e91ab 0x1b0246dc18313e9))) (q (q (w 0x2ccc33146e78dce 0x238e373804b04de 0x290430b82c30d6d 0xd8c58881051632) (w 0x1b9c02586af04ea 0x238a025c6c111c6 0x3cc360804b12d6 0x3ce10285888097)) (q (w 0x1e541134589841a 0x238e07287288dcf 0x432025c0350095 0x1ee43ae48e78166) (w 0xacc562810c8f73 0x19d602b867491d3 0x24560b387370475 0x1702369c6d30219)))) (q (q (q (w 0x2496587823b02d6 0x84402b8167104d 0x203e108880e925f 0x1d8432d494d8d06) (w 0x194e4a686530ca2 0x11b4487c2d9121d 0x60c0af85b110be 0x44c2f388270ace)) (q (w 0x84402b849308aa 0x1bcc2c748278ca6 0x163e34188270422 0xd4c25c888b09a5) (w 0x292c32c89930422 0x197c32886550926 0x134e02586530b1e 0x1cc22c7c801086d))) (q (q (w 0x432329c0c706e2 0x156c2bb46c98d92 0x1bce01083928ab7 0x206a398c2d11072) (w 0x2bf42694801854e 0x206c47c86509037 0x5940f044d389a6 0x1e3c020860683c3)) (q (w 0x17ac558478f892e 0x206e076810d0ad6 0x102e1fd840b0615 0x25020f7c1ef038d) (w 0x3942768261054e 0x1aac13980d70f1e 0x134c0c983951036 0x1b0429b88ce81af)))))) (q (q (q (q (q (w 0x209e45e85669037 0x222e46a805306ae 0x35e269881b01ad 0x134e11b821f11d1) (w 0x35a40dc04105dd 0x8da06bc66315fa 0xfc411d48bd8442 0x23a6165830a87e3)) (q (w 0xc0417f82bf0e2d 0x12417086d48e2f 0x169e2d382c885c3 0x18a2170c0ef05c1) (w 0x267629b83bb1392 0x20ea44bc8970739 0x83458e483b8422 0x151c2de86311347))) (q (q (w 0x189c2b581110092 0x28405786c109ea 0x20ea4d6c0ed01ae 0xe5c21b49b380ae) (w 0x24042da85eb0fce 0xe5e1a982111366 0x27c410c88610301 0x16140c98a1d037a)) (q (w 0x1a0c326849704e6 0x444022805700a6 0x18bc2f582d90ad6 0x3b41ca8a71086e) (w 0x26b44ce86af06a6 0x1a6206bc0d7013a 0x1a2c06bc0d70096 0x1c7e38f89ea8433)))) (q (q (q (w 0x2f629f855d0179 0xa3210cc2190cc5 0x24e2146c3530422 0xacc15380090eba) (w 0x168c3f48237043e 0x30c04e84f90c4e 0x14fe10c86c101a6 0xd144748341088d)) (q (w 0xf4180849d0922 0x66409180450a42 0xef41c982bb01f2 0xa9c31886c0807b) (w 0x12460c9827104c2 0x48c072825b112d 0x85432045218256 0x55c2de855d8422))) (q (q (w 0x6424e85208fcf 0x1f9c01e800905a2 0x186c31286dd0fa2 0xdbc1b0839309f2) (w 0x13bc27583710922 0xef41c686c1077a 0x3d41f5403d8802 0xf435743eb84e2)) (q (w 0xf6345853f0432 0x280210ec85b0439 0xc5c273849185ae 0x46c249844d0852) (w 0x292c200853701a6 0x46e1df899d1152 0x10a60d387730475 0x4a40928045013a))))) (q (q (q (q (w 0xf408d86ae893b 0x1a6401ec219072a 0xdbc1c545218096 0x18b23b9c3fb0a7f) (w 0x158c2b087370dba 0x394383462d821a 0x1f9e13082630306 0x44a413c8270225)) (q (w 0xbfa403c0ab100e 0x139c1c547398e72 0x24e64df823a912f 0x22144b680251409) (w 0x3541de822504da 0xe7c44888c8910b 0x232616f86dd0bf6 0x124620089b10921))) (q (q (w 0x21324b6c08b01bd 0x59c40349ad877e 0x26d627384909367 0x25744dfc4e71401) (w 0x3744e6c9a10a62 0x1e340d349e78486 0x10044f349f58422 0x160418b89b493cf)) (q (w 0x100437643178802 0x235c3b945818776 0x118c4df46ed8a22 0x118e20089a10a62) (w 0x23a41b289dd1401 0x118c52543658802 0x1544fe44638776 0x225e44b85308ee7)))) (q (q (q (w 0x2b621f9ca8907e5 0x13441e48d78442 0x12ec17286f89343 0x29d446b84a4937f) (w 0x10da252cae31026 0x9b4466434b8696 0x27e1f2809e9027 0x10dc21983d511d5)) (q (w 0x27763ae812691af 0xbfc17c80110591 0x2bc050854a8593 0xc6418a846893fb) (w 0x2ac269431986be 0x134e3ec84f888d3 0x24a2500c71d0cc5 0x28a43574a0f8156))) (q (q (w 0x28043dc88cc9427 0x250a3dcc2710d16 0x29845694943809e 0x34c3ae4a1f85be) (w 0x55c51ec12b0252 0x290613883bd00c6 0x198c52087750c99 0x2bfc27b86270b46)) (q (w 0x137450f4a139426 0x29f45368049009e 0x189c2b5819d01da 0x13f430d85fb0dba) (w 0x284e35e8a1315fe 0x29061c8836f026d 0x14865098a290a41 0x8c402587b90cc5)))))))) (q (q (q (q (q (q (q (w 0x2b0a3dccaff0a42 0xa540c78a2984d6 0x284c5088a370536 0x4320c7caff0a42) (w 0x13f4313856b11c6 0x28a60c98a2891c7 0x1ee40c7809d11c5 0x63e57f85211426)) (q (w 0x1cdc2be860f0949 0x10542cd859d0b3e 0xd4c14682b90832 0x1acc33f84a58422) (w 0x63c355818f0d12 0x287a290c49b00d2 0x198a344c6dd0bf6 0x14843578683072e))) (q (q (w 0x1ee629b86c08a43 0x1ee450b818f0d81 0x14840c787b98936 0x2324153876a8a43) (w 0x63c359826d0fce 0x1b5c32f46b3844a 0x1dac20d86b28ed7 0x63c29086ab0cfe)) (q (w 0x1dae1df85548d67 0x2a43f68187013d 0x19cc1a9881d0f9a 0x15c28b8419082a) (w 0x9bc233883105be 0x198c35782df00ae 0x126c35986830ed6 0x63c3dc86bd0a42)))) (q (q (q (w 0x19fc24286aa813f 0x241c4704467831e 0x1adc290c3530422 0x1ace30785b1104a) (w 0x183c2d888250a41 0x8443598a268a43 0x1a0c33186b380ae 0x1ee623389ad0d5e)) (q (w 0x22843e6c9c71209 0xefc12889c509de 0x25fc50247ed81aa 0x14b437d839309de) (w 0xefc06a87ed0536 0x65c39287969063 0x9bc11288d104c2 0x1e5e04f82a70432))) (q (q (w 0x198c02b82110fad 0x1e5c112826f0d06 0x2a623cbc09f0432 0x182c3db82f9111e) (w 0x1ede1a9857b0b5a 0x1f5e13d88310ed5 0x1a0c35b84a50d15 0x1ee435787970fae)) (q (w 0x46c10c446788ce 0xeec454899d13ce 0x119c04f83950a6e 0x16742b28b068237) (w 0x197c252c2110572 0x46e08d818f0cfe 0x20942d088db109d 0x19fe10885670ad2))))) (q (q (q (q (w 0xf423388850235 0xf604f84670856 0x1cfa04fc211099d 0x59c160823909c2) (w 0x8e602182668237 0xdfa233c0dd1165 0xf9c3b147818f02 0xa1409c812e8f2f)) (q (w 0x1342097c5310126 0xc1c30c41398f42 0x155c15c46198a22 0x1e8612d848a8aaf) (w 0x27b2418c04b0d49 0x14444188753025e 0x232097c3f70892 0xdbc46983cd050a))) (q (q (w 0x14c434c83f70a22 0x4bc1fb84490a22 0x44449f82fe811b 0x189c312856b0fa2) (w 0xf2c06f88d2825f 0x248a1e6c36d075e 0x1940de43f78d9e 0xb04491406594b2)) (q (w 0xd761ae830a8893 0x232225c4250895 0x15c49e408d8846 0xea41e484268ea7) (w 0xce41af43c98756 0x22161038ada86bf 0x223e22a84930911 0xa92450c3ff0715)))) (q (q (q (w 0x441b342a5850a 0x44c1c2837f0056 0xbc23d4385821a 0x24ac088802d1193) (w 0x236e06d899e805b 0x1a5a1a8c35111e1 0x124c23648e38bda 0x165c0fc8a9091e3)) (q (w 0x1c62482c1c1032e 0x2102483c50f0a1a 0x22c081484185be 0x9cc24b89f09257) (w 0x18043e88942927b 0xb7c2288997164e 0x18400446018af2 0x9c40c981bb106a))) (q (q (w 0x1bdc536483587d6 0x158c2b087370dba 0x14ea37bc0ab021a 0xe7c342824b0a5a) (w 0x29c421985df0dba 0x2112280c501079e 0x964282847f0f32 0x29c433a86d484b3)) (q (w 0x964130826f0ece 0xc2407282d90f72 0xcf44c9801b012a 0x966467804105de) (w 0x195c34289090cf1 0xb6428088cf04b2 0xe4404a83bb01ca 0x1419e899305ae)))))) (q (q (q (q (q (w 0x22c02082ef060a 0x28b212cc3bf012e 0x91a23fc11b09ba 0x106c42045018a1a) (w 0x124c4dd885e8a0b 0xda41e283988ceb 0x1e66188889c8dab 0x132e25084cb0591)) (q (w 0x1ee61c983cf0a45 0x12da44ec26d1409 0x25cc1d442cb8596 0xecc1b680fd0522) (w 0xaec22c87b8919f 0x1ee6209895a88b3 0x289a15ac2b51531 0x24fe02b82110a42))) (q (q (w 0xd4c1ef89110e29 0x256e059847e8e2b 0x1cdc367882d14a5 0x100c1c9416b82d6) (w 0x25ce43b848c905b 0x17ce31985f30891 0x37c226813b1399 0x26762008629062e)) (q (w 0x5840c287370bb9 0x258c46045dd8ac6 0xdec29148c187da 0x236e20188da933f) (w 0x147a4cec3af1339 0x104c4b3451f87ae 0x2716253851a9377 0x13124e6c3b91099)))) (q (q (q (w 0x7d6246848903ea 0x21ea4f3c3b1071d 0x244429c487b83aa 0x1b843fd453986a6) (w 0x1e0c53647fb8d9e 0x24462b58a7c8f07 0x27c61b48ae50731 0x272a416c3bd1059)) (q (w 0x13641ce49cb8846 0x136426b86209427 0x2be40f3451b8a36 0x1dc43b241e788a2) (w 0x298c1c746218a46 0x1b845974771938e 0x160431449c78e6e 0x1c241be46298776))) (q (q (w 0x1adc4b0870b0d9e 0x6d4093437d8e9a 0x155613b83b90aaa 0x49c21e81a91581) (w 0xf8435783b7024a 0x29ac2aa86c106fa 0x19cc13b804b0d4a 0x5c40b7815f053a)) (q (w 0xa7653888408353 0x6d435e812701ca 0xefc3b586af13c2 0x1a940c786c11152) (w 0x14b40d486990e4e 0x5c43f68a3f04ee 0x11943eb41a984f6 0x6a451f876b13a2))))) (q (q (q (q (w 0x14ea0d4c3bf04f6 0x13bc37d82778882 0xefc13d89b7159a 0x221a1beca3f0352) (w 0xefc13d898504ee 0xdf411e8a3f0352 0x2413b8980847b 0x1a213bc3bf06e2)) (q (w 0x5dc13b8a2f12fe 0x28fc0d4827b047a 0x142211ec37d03aa 0x75411e839312fe) (w 0x8f61df827b06fa 0x18ec13bc1570c99 0x1b3c30585070a76 0x6d409584a108ba))) (q (q (w 0x1adc35e84510ed6 0x1b0c11e817113c2 0x1c7413d83bf0352 0x6a6345869902be) (w 0x1f4411ec943143d 0x17bc2fb86dd0bf6 0x285213dc2df08a2 0x1b1436387c10c02)) (q (w 0x16c436e85e5073a 0xd4c15d8abb0b56 0x22a429686af0726 0x9ec22e84a10d86) (w 0xdb412586a505be 0x141c22884ef06c2 0x18ac00480291292 0x278435e86b7033a)))) (q (q (q (w 0xa74352427b84f2 0x99439180e5053b 0xdf636188a90d5e 0x1c8c35282df0479) (w 0x1f440148451033a 0x17bc2fb86dd0bf6 0x6ac1be84a108ba 0x1af4228815f0a12)) (q (w 0x32411f800913c2 0x5bc13c815f04f6 0x1a2211ec1710d6e 0x1c211fc04f0092) (w 0x12402981890ab6 0x6240428ad080e3 0x16c4018810b1286 0x53c19980710ad6))) (q (q (w 0x174c15381eb0ae2 0x1f9c38389990baa 0x89453880ed0db2 0x674331845105be) (w 0x1abc35b868b04f2 0x1a641d886a50776 0x2744aa81308063 0x15ac247810b116a)) (q (w 0xd6431785eb05b2 0x22038c22506aa 0x6f4247803904b2 0x9e40e3845b116a) (w 0x161424b83bb0d5e 0x1a2c0c982250762 0x42c2b587bc810b 0x7141418227013a))))))) (q (q (q (q (q (q (w 0x1a94038864d010a 0x3940c98279092e 0x29c43458a290b0a 0x1c61dd86af0762) (w 0xd4c31782930b1d 0x1c402281bd03fa 0x16140c980e514e2 0xec435283bb0d5e)) (q (w 0x1af43458279092e 0x5bc0b6823d0062 0x198c345869902e2 0x1de2018c6c10352) (w 0x15c0af87650422 0x69a038c6830cc6 0xf8c21c40858afe 0x1c20c4c34d0263))) (q (q (w 0xc636081a90062 0x21610880570109 0x6a6012846502fd 0x19cc20689c70d85) (w 0x1bca11ec3cf100e 0x1c3c4f54259804a 0x1a941e787650b42 0x9412c838f06da)) (q (w 0x220a13dc3bf01a6 0x1a43b884ef1112 0x9ec0bf88930eba 0x9ee1df82310d06) (w 0x9ec341809d0e8d 0x212c169427b82be 0x17b4361429386aa 0x9ee13a827a8667)))) (q (q (q (w 0x34c00b88c304b1 0xe2c42d89fe869b 0x5e43ae849d0882 0x9d40d48211069a) (w 0x8c40af89ad00d2 0x9ec35783bf0d06 0x1d12038c6c100e2 0x6a613e83bf069a)) (q (w 0x216c06186130011 0x12640da818113ba 0xefc11881a900d2 0x3f414e41a984fa) (w 0x34c542427b81ca 0x6ac13d812704ce 0x1af411880690932 0x1abc13e83bf13c2))) (q (q (w 0x6a603886c10352 0x1c40d481b500d1 0xd1c31741a98d82 0x136c39e41ab8832) (w 0x1fa431a8235036b 0x12844d485f90bea 0x8d454186b6846b 0x1abc1dd89e10d7a)) (q (w 0xa761b689e684f7 0xdb4012802113cd 0x86428286bc86fb 0x1abc331823101da) (w 0x225417c445b8a6e 0x178c2b58787021a 0x2741a984370bd6 0xdb41c582bb129e))))) (q (q (q (q (w 0x244e784130762 0x1a941d8837d0ca6 0x103429b86af08b6 0x6cc3e1445b8cc6) (w 0x1414357448f91ca 0x1af452681b31152 0x123c35280ed0432 0x1b04331823108b6)) (q (w 0x28920d9c1a900e2 0x287430386b7089e 0x125c2f082d90d9e 0x141435e84370c5e) (w 0xd4c33180ed0836 0x57c29d848f0d4a 0x9ea22dc6c30856 0x1b0c22d827b84e6))) (q (q (w 0x1c4360815f0366 0x14dc3a241b38352 0x1abc1dd827b0d86 0x104c46b427b82be) (w 0x13c35289c30a96 0x2cec07280e701d6 0x15a438789b9100e 0x2ac0af823b0b26)) (q (w 0x198c0d9867304f6 0x1b0401880710352 0x29cc35b40318d32 0x271c4b040718d86) (w 0x57c12c81a9879e 0x20cc11d41b3877a 0x189c3f4861d138e 0x23a4450830a84f7)))) (q (q (q (w 0x116e1b684250846 0xc2247c4f90061 0x2740b88683161a 0x1a2c3ec848e893b) (w 0x2740af8663093a 0x1274269871c893b 0x1276018815f013a 0x1a641d9845b0521)) (q (w 0x10cc209829089a7 0xf3c24786250e1e 0x12741b683b3071a 0x134e26986af0d32) (w 0x155624483410749 0xdb41c780251225 0xeaa2adc699093a 0x10ba2b8c33d0682))) (q (q (w 0x1c3c1a982f91276 0xaec24786250fa2 0xe3c1c6855b079e 0x15fe34c849d06da) (w 0x15fc357845b113d 0x1fda22dc6990ab6 0xaec1d686af05b2 0x1a641b6845b075e)) (q (w 0x15fe312848e8ab7 0xc42ad89bb0d5d 0x1f4422d8699075e 0x2c92247c48f0c4a) (w 0x1274247892d079e 0x116c1d786af0062 0x15a42bf445b8d32 0x116c07280570222)))))) (q (q (q (q (q (w 0x244a247c4d30cc6 0x116c247868302e6 0x13f411e861c88b7 0x15c490448f80ae) (w 0x134e010838e893b 0xdb41d78913004a 0xecc50786628ab7 0x1b0c206838f0ce6)) (q (w 0xdb40af868b0352 0x6a6010802501ca 0x22942bfc9090cc5 0xecc24e86628b1f) (w 0x942c781a904b2 0x156c357868301ca 0x29ac2bf817e8353 0x1a0c2ad86af0352))) (q (q (w 0x1af422889188353 0x198c1d98948893b 0x5fc11889091402 0x1a6422d868306da) (w 0x8401289fa8ab7 0x198c247892c8aff 0x842c7868b0afe 0x1a0c0af855b004a)) (q (w 0x123e34c803108b6 0x134e1d7836d09a5 0xc2c004842505d1 0xe3c1ff83f50192) (w 0xdb4269817f0716 0x2c3450042e9875e 0x5fc1188683013a 0x123c35782e9004a)))) (q (q (q (w 0x1a6422d80310352 0xebc17480251292 0xc40d4848f0d5e 0x5fe22d869906da) (w 0x2bc20d4c36d0f99 0x70c1768009045a 0x109c0c083ad0382 0x244c24e81930e52)) (q (w 0xebc16b8305060e 0x1adc1b6815f0352 0x2bc20d4c0250576 0x6040e081c30326) (w 0xbb40048725011e 0xe24012836d0752 0x1adc0af849d0352 0xc422d817f0576))) (q (q (w 0x127435b42e98d32 0x198c51c81a88713 0x9417480e514d6 0x5fc22d80310d32) (w 0xba646386c28353 0xf3c4c18b250d5d 0x57c1c583cf05d2 0x1adc34c81a906da)) (q (w 0x2852174c03108b6 0x10dc247ca1b0af2 0x247417b82f512b2 0xbcc20b843685eb) (w 0x2a342a3847b0ffa 0xbd448f89210106 0x247401682bf058a 0xe2422881e71236))))) (q (q (q (q (w 0x189c2b585a30d7a 0x1894387861b0bf6 0xe42041c6b709f6 0x394394868b047a) (w 0x187448f8921013a 0x8ec345423d89f6 0x1fa407281070e52 0x57c0ce80830c4e)) (q (w 0x5fc27d83b30cc6 0xebc357803108b6 0x24a2179c69905d2 0x25641e782f31086) (w 0x674041823d05ee 0x198c1d786af02be 0x5fc0d482e90766 0x1a641b6803108b6))) (q (q (w 0x5bc48987288353 0x137c0d4845e847b 0x20c11e868b148e 0xecc331819d02be) (w 0x187436783af0d5e 0x5fc35b82e909f6 0x20e34c803108b6 0x50a0bfc1cd0b79)) (q (w 0x10da049c08b0126 0x1284361414394e2 0x20c3528699031e 0x21c59441a98062) (w 0x9fc0f485870a92 0x69c0d0804d056e 0x844270815f0066 0x189c2c1856b0b46)))) (q (q (q (w 0x1a9427c861b0dba 0xc40bf80310106 0x3bc3a586e88067 0xacc0f185870a92) (w 0x2bc189817f0572 0x88c110823b138e 0xcc34181710d16 0x18740af81a90d6e)) (q (w 0x1b7431387e90b46 0x63c36184f90c36 0xc404186a50d32 0x187437084db0a3a) (w 0x1a640c786c309f2 0xce01880830d4a 0x21e10885bd0061 0x21c341817100e1))) (q (q (w 0x13e430e86e10d9e 0x57c0198a470d16 0x20c3528699031e 0xa9451040338062) (w 0x1d2c172839880e3 0xc4c1ed85870e42 0x147430f86bd039a 0x87c26d84e11456)) (q (w 0x186c36e861d0dc2 0x1c4004408789f2 0x5b40b78acd0eba 0x21c523868b044a) (w 0x57c1388613126a 0xa9c09980330cc6 0x189c2d182b303c6 0x63c36185bd09f2)))))))))) (q (q (q (w 0xc404186a50d32 0x189a038c03115fe 0x18c34184f90bb6 0x180a043c04502be) (w 0x69e0228683041e 0xdc4315827b0d15 0xd540a141a989f2 0x6a41de86af0287)) (q (w 0x2427c86250e1e 0x19340d381b100ba 0x1b0c0af8017010e 0x48a043c6a5031e) (w 0xef40a981238eba 0x189438781430d5e 0x50e04380cf09f2 0x82c101855f0475))) (q (w 0x16f43f482210446 0x1a2c27c8627148e 0x57c0a1800b02de 0x1a6404180330cc6) (w 0x50e03886730062 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,216055242866692),(9,515044718053547161499015979150),(13,1121523314164293729),(22,108209191496116882018344967),(24,11073945684),(25,11073650713),(26,8120885333),(30,1139536064345866327),(31,7969822193993922060423),(33,126457663250599),(35,10330568516986596392967),(37,16979255381),(40,1771072098453726330897),(50,574459795310133834047684739206),(52,136904768659609),(53,544759511306622050728527675525),(54,562996686222671901),(55,101166210342935),(56,11073650717),(60,7047444454062500708488),(64,92914571714612),(65,14429757524),(66,22542404493334),(67,7896165820988296077433),(70,9445872500154771898583),(73,6936696433976968110220),(76,75566202618122521378521275),(79,202317522370601),(81,1842018978516606982),(82,3320796782121629925382),(92,6087641739647932071944),(93,3209967671400791711748),(94,25388475337673277540712452),(107,76473081297118850762317849),(113,954862087519248519),(121,224854020595756),(141,3726683702385613021204),(142,124258908332187),(145,7969714099905478328452),(151,113949449821436900731461640),(152,1585335794821365837),(155,66498963579883003948712076),(156,1445715960773869616),(161,92919806197777),(163,1135011022027194523),(165,8120950807),(166,1612345298024448007),(181,15385071001762416197637),(191,8121065517),(196,193522435891277),(197,459401799561175046),(199,139102516093015),(207,886464203846024866999950450725),(209,98967322140813),(213,436896997912920086),(217,557137399066430270901211570229),(218,208915598712883),(223,217707194990636),(235,886398317388639677134995267588),(238,8744747577974843482260),(240,732949363068061302342146899973),(242,1288081173763186710),(243,1612464595372122159),(247,105015844151468),(248,1044962122512343215),(250,1044962122311254214),(251,846777897163571333),(255,222109469458473),(256,217707195015209),(265,59378191638545),(268,1139537711398584407),(270,12819243152),(275,6936804533563708219540),(281,85767611654165),(282,563006585048571940),(284,8486430124843791220886),(287,124825391345890241378721801),(291,4095641104608263618604),(300,990910679572848773),(315,123705863905296),(326,6510329897),(327,53332488618032),(328,122060220833945),(329,53332488298513),(331,139100905914525),(332,103915996954781),(334,1121514519011033236),(343,175925082054695),(346,60479649595440),(353,125906229338245),(356,99143871148965503710101574),(357,9298226492169678004396),(361,21475172369),(368,51682885181447),(385,224306412503116),(390,14021128846212858519629),(395,77380587534781988810170577),(396,8560320698775747829966),(397,1153060606586691772),(403,202317387915335),(407,1387137825308483604),(409,138545243529257),(411,9445746396616225054880),(421,193520556818511),(422,636369190239991591918527258757),(424,1657385142790660173),(428,193520556818449),(429,123709689569425),(430,1013429776953229457),(431,131406673617100),(434,633901773121827541580049457358),(435,3136320334185749331972),(446,1121514519010779269),(449,940872212773703600151911235604),(450,841883854916015369390571855892),(459,53332152754201),(484,8265114240752717185174),(485,1139534415213011077),(486,626465669888815059372287918226),(492,5132024103121443089840328007811204),(501,127004935659667),(504,1441321209106374676),(505,37480131907821365579317276),(507,1878060425154437188),(508,77379554476576516559077533),(514,77380587521266241387331744),(517,139103053717710),(519,9445872513899338244253),(532,1955571067137730707464),(536,3800466180031243804754),(548,1603340847884836949),(549,77379554463065167384281233),(553,1261055726097432583),(555,3800484193329906098198),(556,940899719710127775770143662117),(560,1603350193599184932),(561,77380587629359780612186300),(563,8449568153646822473861),(564,96725430024618897746141209),(567,940903648830014760769889140861),(568,175934209933462),(571,1612349146651181143),(575,12544240880417660805140),(577,576949881743031782161312530582),(578,6510272553),(579,131404995559591),(583,59485163849067053625190722897747181574),(584,76472970819351584565772492),(594,5838807065),(597,1603350193599430733),(599,37480722248671019093557292),(607,3022896),(611,860291444757594268),(613,812186593374775202268337193009),(625,141304224751712),(640,37783470261955482846969900),(642,56631359102998),(645,1477234008655208465),(653,14020088505353087189077),(655,1711436586065551445),(656,1914085373479559176),(659,136904768684185),(668,563005485268770886),(671,990912329042010308),(672,454900949316927529),(673,213861052039244),(674,136904768675993),(675,218254266122244),(676,222652312633348),(677,224851335888900),(678,7748447747163028619411),(679,1445724206037114900),(680,563000536660877337),(681,563005484933226532),(682,574474002033400409435856822470),(683,7248412720),(684,3579091739247999860806),(686,11275468849),(690,3449113),(692,3514649),(693,3547417),(694,3547421),(695,3383583),(696,1076479072627450006),(698,3252519),(702,3449129),(704,77380587629359780612186260),(705,3547433),(706,136904701190294),(707,222105241501740),(708,27448000561),(710,154484940881940),(712,562996686088282132),(714,233653603672112),(715,1040435979876663446),(721,3547457),(722,216060075294796),(723,14315123807345938309124),(724,3252549),(727,180877045538864),(728,3481929),(729,76169374120719644240347284),(731,1531279404482338836),(732,222657145061452),(733,62870046267194771252543621),(734,991280),(735,1878056574514536489),(736,93089243672388033121927172),(738,140754200363189),(739,1603350193733673028),(741,1616830753696718873),(743,30528513261094473547677716),(747,29017651170518961356374044),(750,695753433873778332035451092998),(755,216195324652494868),(756,68915560935102388437680265),(758,68726255165481),(760,15385071001765033975876),(761,1715930838569099349),(762,3481957),(765,3383655),(767,3481959),(771,1044962122311188649),(775,3481969),(776,7969822190145161576581),(779,454916894383292445),(780,1153060608130384091),(784,68726725247017),(788,9445872513349314060436),(790,3468379728163712974868),(792,991294),(797,202318528946193),(798,684626311486185496),(809,1139529467276009619),(819,810733700538114069),(826,9187519006130528698534),(831,1265609361892646937),(835,8412526029114077519893),(848,977398225181523992),(851,1121523316176773159),(854,141298586280021),(857,125350835462169),(866,1540287703718486098),(868,194065480204308),(869,104465954152598),(870,85768417288277),(871,3416421),(872,196270073970736),(873,3468379737509561810964),(874,1540282205959020614),(875,463924093771915289),(877,1387155418434150425),(878,3383639),(879,463924093772234790),(880,3416445),(881,3121505),(882,1071984270166614182),(883,9334881263145949929620),(885,959353042293014660),(886,633901773269419509667948331221),(887,12544348967910376710164),(888,9298203974172413362340),(890,1387137825643929625),(891,3800421121490753363990),(892,1612349146651205702),(893,8117540287063797440665),(894,896317492863058052),(895,22884630576),(896,436899747228958742),(897,1544781406935744532),(898,3121461),(901,3416405),(902,3579091739247865643028),(903,3514721),(904,2892097),(905,34088417640468),(906,563005485268844629),(907,6652880441089724580999062288924676),(908,4612176960270029504558),(909,911230263721344474257608540208),(911,66526963794007),(912,3320765255823988736044),(914,117110136283270),(917,104465953898643),(918,1787976885586771972),(919,28724158512),(920,70126147164368727669645445),(921,101715093651496),(922,105015844151461),(923,3416373),(924,360326454774513672),(925,25692699239112873404039188),(926,208915598884965),(927,30528992889958886600376340),(928,3579082728199984545812),(929,1071984270166769833),(932,3514709),(934,15301517381),(935,238047824478228),(936,116010826121366),(937,194066553970710),(938,1878047778421514260),(939,77379554463061318557016224),(940,810733705034899477),(941,180876173041744),(942,10268893316),(943,3088727),(944,55528894308372),(945,68726255525980),(946,2621481),(947,136901613223960),(948,9187550532977523704007),(950,707149264137011332),(951,86321931657350),(952,8597155632980245651604),(953,162730472669201),(954,2621457),(955,65288783381671362859958405),(957,163282174902280),(958,26391030841380),(959,136904768684213),(960,12545173129390964776980),(961,463918595878232086),(962,83023128215684),(963,3449161),(964,436899746759098436),(965,436900846270726152),(966,83572547723273),(967,9187519004480455909527),(968,31131979875570177766735876),(969,9298203974172413624516),(970,139100905971886),(971,68726255525917),(972,180326148710470),(973,229256563998812),(974,563017030140936284),(975,563017030140919888),(976,8781695141208057651351),(977,76170886956420413016080517),(978,14021128846213328445476),(979,101167217803412),(980,76473782489603825087250604),(981,13134545706772720951337),(982,107606942218116409841975316),(983,99516339626118),(984,137454121795771),(985,1139534965237235890),(986,1139511872942481555),(987,8438054391725280229465048438145065),(988,972895731105652807),(989,633901773084934034738583503005),(991,563009333559525456),(992,23623114844),(993,1153058409375523029),(994,21475344425),(995,68727664902206),(996,68727664902192),(997,162730472685576),(999,1771072099553237975048),(1000,3514697),(1001,562997787881807897),(1002,117112149426308),(1005,3121493),(1006,14021056788618216644628),(1007,162184005533772),(1008,103366442524836),(1009,972895731307806868),(1010,180326417088520),(1012,3547445),(1013,136901345706132),(1015,8560320698774942154901),(1016,68726725288028),(1017,77380439947315850935247001),(1018,563003285439946777),(1019,180326417088580),(1020,436895897662758932),(1021,1878069771338817604),(1022,217709342736460),(1023,1878069770600489028),(1024,101165136601139),(1025,486442092244631600),(1026,454916894853079110),(1027,238710573406298120),(1028,3800466180030908203016),(1029,15503515688),(1030,5755821046895848488980),(1031,2751668244),(1032,3984951637365066612804),(1033,99516071198868),(1034,136901815607429),(1035,828761849185280148),(1036,15975263202941212065817),(1037,117661570228375),(1038,436887649513578516),(1039,136901815607460),(1040,136901949825174),(1041,9335097462319832473764),(1042,3481897),(1043,360326454774497288),(1044,37782363340203724858834988),(1045,34086538346504),(1046,8301994207652605010068),(1047,279249566853939220),(1048,16980295765),(1050,1044962118485704857),(1051,4612235505416387600413),(1052,8560320698775009263749),(1053,22541666271240),(1054,1261037034399662085),(1055,8449599696438547349637),(1056,463924094242054166),(1058,137454121820307),(1059,2891817),(1060,1121523864994226360),(1062,140754200232089),(1063,1333091880732508185),(1064,15237506057473788264470),(1065,7822122132367738052740),(1066,1153058408905760952),(1067,12544348966810663755796),(1068,1153058408905744568),(1069,1564845),(1070,1044962122512515238),(1071,1121523316177813670),(1072,117657945956485),(1073,3121509),(1074,1121522215793655977),(1075,1135012122142802076),(1076,1013430327178879174),(1077,118761685827731),(1078,118207634522244),(1079,76170886956420412948971652),(1080,283750966988161028),(1081,1121521663688900758),(1082,109413756452999),(1083,16040648878),(1084,1677885457),(1085,8117346605888185802900),(1086,139104932864024),(1087,1071984270167023791),(1088,180876911181872),(1090,24741763383304),(1091,65288783476258500376731781),(1092,7969822200040766210183),(1093,38484584857617),(1094,1071983720075149383),(1095,1121527164602982598),(1096,101167015452695),(1097,1121523316177961144),(1098,972895731105456151),(1099,77380587498748243787415740),(1100,1040435979876712623),(1101,544992186069606422),(1102,959366238378950809),(1105,188022595969049),(1107,1139534415213011092),(1108,1139547610023633080),(1109,1040432680938946695),(1110,85770296336469),(1111,12819341486),(1112,1711436586065502237),(1113,8449437547608159715461),(1115,101167217893526),(1116,9335183005970720981142),(1117,1788082989398564889),(1118,169328750534676),(1119,9187505472788638302376),(1120,563016479579283476),(1122,101167016493119),(1124,13208332681416278089735),(1125,97318457376933),(1126,101167217688724),(1127,1035946126090641542),(1128,136901949825159),(1129,9335065929974743187604),(1130,153933305774097),(1131,1837662168523980829),(1132,1130533264211607716),(1133,1013428127954018461),(1134,125355601207437),(1135,12544240884268098887705),(1136,180326417072136),(1137,9298113831801591341097),(1138,1153058408234655928),(1139,1261054628464893974),(1140,1031444175731146949),(1141,224306882363473),(1142,1139540462862303411),(1143,76472970796826987681177772),(1144,9187519006130528878756),(1145,1130522268155822230),(1146,193520556802139),(1147,3088425),(1148,991273),(1149,193520556793941),(1150,153937332346899),(1151,131403519164581),(1152,3547184),(1153,991249),(1154,1044962119492427926),(1155,563017580701925422),(1156,1026920227352682521),(1157,12101519022650443505689),(1158,193520556744781),(1159,180333263233032),(1160,238050106089480),(1161,14429642884),(1162,1878056573507805204),(1163,1612345298024325127),(1167,66522131365896),(1168,66522131382280),(1169,1603340847884836932),(1170,11363649242107593523206),(1171,13135667103081949831245),(1172,66522131382292),(1173,963853893275656326),(1174,990910129817288852),(1175,454892702174224404),(1176,1477234009393643528),(1177,108312969494662),(1178,2621499),(1179,66525822746632),(1180,196266382622740),(1182,1121523312151003272),(1183,55531847098393),(1184,34086538362900),(1186,563005485335937092),(1187,1873554076412198950),(1188,8412688192243149996164),(1189,1026939476591943827),(1190,11274493972),(1191,1121517267924459668),(1192,3579091732646768836616),(1193,8523395679932774531204),(1195,16040730798),(1196,66526963794000),(1197,12544240880417660805145),(1198,130307430326404),(1199,193520556703823),(1201,68727597662291),(1202,1153058408234418329),(1203,8120967262),(1204,1139547610023657656),(1205,139104932864153),(1206,6641530511650326749316),(1207,1711563579859968068),(1208,7969961822626411495577),(1209,8818588629355476664486),(1210,69521204589670402033369222),(1211,1035946675980648595),(1212,196819494387791),(1213,495449291499372592),(1214,65289927187891973176492167),(1215,1049447026616762533),(1216,7969822190145161560199),(1217,1139534415213011140),(1218,68915560935102388437680260),(1219,707149264137109638),(1220,9187550532977523703905),(1221,193520556761168),(1222,1121526065091354820),(1223,972895731307823254),(1224,1121523316177813639),(1225,1121527164602982497),(1226,1153058409308528824),(1227,1842020078028251140),(1229,990910679573217349),(1230,42540427879315699730085130210609610884),(1231,14020088505352013258773),(1232,1261037035473543173),(1233,26575626289),(1234,8449437547608159789189),(1235,972895731307823239),(1237,8389402701),(1238,140754200207513),(1239,1126026915805282482),(1240,990910679573217413),(1241,3726481016211514793992),(1242,76473819383094722090934476),(1246,1387155418031472669),(1247,1612345298226176079),(1248,972895731106570390),(1249,1121518367436087446),(1250,1711436586065559629),(1252,1153058409308528856),(1253,8302021240249378291847),(1254,140754200223897),(1255,1121518367436087431),(1257,9335025395928627650713),(1258,1139528917520195737),(1259,968373436022988947),(1260,990910679572709523),(1261,16913375373),(1262,7969822186296535220356),(1263,1044962122310992038),(1265,2695489),(1266,202317522141225),(1268,9187469458837173674137),(1269,193520556802135),(1270,999919528296767638),(1271,101166211055763),(1272,114860570999345522087223366),(1273,68010047175511386971357332),(1274,1333149062249390116),(1275,1153058408100200601),(1276,126035018141776923609833493),(1278,1842001386330562566),(1281,1040432680939102358),(1282,7859141737249454194841),(1283,7969880750134456926341),(1284,7969961814927749488775),(1285,123160269275341),(1286,169336804384821),(1288,103366241099924),(1289,1540298698364862486),(1292,71335183677961894102401192),(1294,127008962560169),(1297,1013431976379072665),(1302,1531279404348096532),(1304,6789203551126372425748),(1305,1603336999258464292),(1306,70124486754712069675851909),(1307,1564793),(1309,950360688592978068),(1310,7969952807728964640904),(1312,544757999817306139115287363724),(1313,1837521980522930254),(1314,136904768684201),(1315,66524010659876),(1316,163281033904164),(1317,1139547610493493461),(1318,140754200363177),(1319,6235720156976914792584),(1322,1126026365982359730),(1323,3800484193329906098217),(1324,8560118009301034123397),(1325,140754200232117),(1331,1324083581899038729),(1334,1540287703248683030),(1335,1648378493358686247),(1336,14362091615),(1338,202315508604967),(1340,9298280532616427274393),(1343,193520556818509),(1344,29319771904421380357472300),(1345,136904567357609),(1347,1121515609998917656),(1349,123160269398222),(1351,1540282755446358023),(1352,8781695141205238923414),(1353,8412679160296561352741),(1355,1139547610023649464),(1356,202317522280496),(1358,122060287959187),(1359,1153060608667254963),(1360,7822122094977765023765),(1361,562997787881807901),(1363,99517547618454),(1364,103915929854108),(1365,125906699329705),(1366,1783478785128718412),(1369,1071983720075411495),(1370,10920927384338698674184),(1371,7969822190145161552008),(1373,1477237308465479748),(1374,116561924366485),(1375,963883583310864535),(1376,8191327264456402321558),(1379,1711436585126027349),(1380,1333091880732491801),(1382,7859159753297432559769),(1383,563005484933226578),(1387,1878047778421514265),(1391,1477224662806372377),(1392,3579073718800229974060),(1395,1837662170403053662),(1396,208915598770235),(1397,21475344429),(1398,3320765255823988760620),(1399,65289263105105319632732293),(1402,8449599696438547423365),(1403,1612356293946564646),(1405,65289853400911829846261893),(1411,153937466695705),(1413,202317387923473),(1414,66523205148692),(1415,1387164214124453908),(1416,139100368904345),(1419,1044962122311188615),(1420,139100367847448),(1421,1783494178157273166),(1422,26575626284),(1424,84122774159492),(1425,229256563884124),(1426,8120967260),(1427,108209708004949294739423255),(1429,169333045501988),(1434,188022327492615),(1435,1603338098971279396)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2753257,get4 s2753257 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2753257 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8ec05e8a71151d 0x1fa436e84e10446 0x13e4313861b148e 0x5bc34581b30d5e) (w 0x63c361815f0016 0x1a6401880830d4a 0x2f603880330cc6 0x54405e875d149d)) (q (w 0x21c06781430c9a 0xcc33180710ce6 0x2f634c80310106 0x48e06783bd0245) (w 0x1d74090826d0345 0x9041514143819e 0x5140a4828503aa 0x33c3ae81210286))) (q (q (w 0x4841e789ea8243 0x48635281230d5e 0x48e0a882d30c99 0x1c3c4f583cf1481) (w 0x9400284f90c4a 0x100c12c4143803a 0x4840a186af077a 0x18942d1870f0246)) (q (w 0x2f434184f90c4e 0x1c433980cf010e 0x1a940c780330cc6 0xc601886990106) (w 0xce0a281470291 0x1f413481ad00cd 0x74442d800700e6 0xa841e68aa902b2)))) (q (q (q (w 0x2a7c3ab85130276 0x234c200852f0a6a 0xc5418283cb12ba 0xea44c18491063e) (w 0x108c4f6406786da 0x20e22a88f080e3 0xe32043c0cf0ce5 0x33c41640bd87fa)) (q (w 0x9d41df81248243 0xdc4064838c8247 0x11543b4888e8287 0x840478008828b) (w 0xe3c2208aee8043 0xaec2a0408f9362 0xe3400c87d4828f 0x100c09089810256))) (q (q (w 0x1dc4502414982a6 0x4944c08009012a 0xe4a04ac38d0882 0x28144c0897f0882) (w 0x13bc1b88009102e 0x28ec0474095812a 0xea2047c095069a 0x1d4c21b409581ee)) (q (w 0x45419a83aa82b3 0x4562128337088a 0x1ae183840700d5 0x2102039c1fb00e5) (w 0x21dc54841a781da 0x1ce20d4c3a3120a 0x270c1d280e505b2 0x1e2a0d6c36d0762))))) (q (q (q (q (w 0x6b42098159112a 0xec41b6805706a6 0x37e00180de835b 0x6c622885cb08f5) (w 0x18a44ce80c712d9 0xed429b83cb00ce 0x82426a4067952e 0x26e117809a8367)) (q (w 0x1ca0eac6c90871 0x1242a340738686 0x16a41644203809e 0x13bc12e83ac8413) (w 0x8be1828a0a8417 0x99211ec2ed0751 0x1e2a12ec22d01fe 0xea41d382d90826))) (q (q (w 0x12841fb860a84f7 0x105c390427f8c76 0xa8611782d6850b 0xa8e4e787851385) (w 0x24b206fc00701bd 0xcac39042a585a2 0x26c4151894e8593 0x111a172c36d0762)) (q (w 0xd1c4af42e982aa 0xbd6350838c85e7 0x1aa17bc1f90989 0x1ae0a980050196) (w 0xc1e00f831f05a9 0x1c2c16084a10f59 0x7440f7432b8d9e 0x28d43f541d18506)))) (q (q (q (w 0x5bc0c9826b092e 0x69425c8ab283df 0x19aa1a6c21113ca 0xe2634286570156) (w 0xe7c1cc84dd164d 0x21c21d3c5fb0dba 0x81c1e6c0e701d6 0x168c2b582b90222)) (q (w 0x81e27d86310c4e 0xf6e07380eb0a8d 0x92c12b82f70915 0x15321fbc2250132) (w 0xff6112824b04b6 0x65c43f81f904d1 0xcf414183f6880f 0x89422a848d04d2))) (q (q (w 0x2441ba837109ce 0x95c12543f7812e 0x1bc212bc2250506 0x26436582950482) (w 0xdc427381c308aa 0x122a04bc09706ea 0x24404b825707ee 0x11544ef409188aa)) (q (w 0x9143784097838a 0x25c1fe808b0d96 0x47428982870516 0x11540e1809109e2) (w 0x3243f74091844a 0x5d423581db049e 0x89422a8197038e 0xbdc13440978122)))))) (q (q (q (q (q (w 0x123419e82250116 0x26622a80970916 0x5d423581db049d 0x101c07f82ee823b) (w 0xcf404c811d038e 0x24404b848d0916 0x2461128455000e 0x25e0bb87ef1165)) (q (w 0x1bf424681990011 0x2441128455012e 0xbac20384c4812f 0x123424580998082) (w 0x2422a82250332 0x1e5412741c58122 0x5dc43087ef080e 0x9b41128455038a))) (q (q (w 0xa540e34097812e 0xb3c08e824f096e 0x5dc236846b0fde 0x122c43f81990012) (w 0x716048822508aa 0x11540ba87ef0239 0x6644b9411d844a 0x24400481c508aa)) (q (w 0x11ac16784b682eb 0x11540ba817708da 0x123204bc11d012e 0x65c26184071036) (w 0x7141128455012e 0x5dc41c8008812f 0x122c0cc81758012 0x71604b809108aa)))) (q (q (q (w 0x12320edc1770011 0x11540ba81990132 0x71404b8091044a 0x11540488174812f) (w 0x5d61768b168133 0x93c2358295096d 0x240118933059e 0x76c236402388aa)) (q (w 0x65c08e81c70046 0x2640488225091a 0x8e22a809702ea 0xdcc2788529096d) (w 0x1fbc167824f0616 0x240bb846d08d6 0x2640488225023a 0x8c173845502ea))) (q (q (w 0xdcc3d94023812e 0x25e12e80088123 0x44a04cc2110d05 0xc24262411d8cfe) (w 0x124c36041778a2a 0x1f2c33c41c58046 0x27e04f865083b7 0x24120c0f91155)) (q (w 0x93e24a8682848b 0x268c15940238046 0x71447c802284af 0x47602b811c8047) (w 0x71632a804b0cad 0x9a633b804b0cf1 0xa1e03680b70b21 0x19dc340806d0cc9))))) (q (q (q (q (w 0xc8c18f898c80db 0x18f42d787e48517 0x23fc03e42958f1a 0xa5625c8651052a) (w 0xbae06180d30011 0x51218fc22b0e69 0xf4c54041458926 0xc8e53f8433086e)) (q (w 0x160219ec44f1119 0x14dc23143f78a6e 0x10ce1b989ca87fb 0x252222c5370c51) (w 0xfec376409586ea 0x116e1738554888f 0x19d208ac3b70229 0xb6c0d5445f88aa))) (q (q (w 0x14610780508357 0x81a11fc057047d 0x774019420780ae 0x72c22e403393b6) (w 0x118e06389d883bb 0xd76225835d0899 0x63c34943f987f2 0x10241fc444b8096)) (q (w 0x80c0df446d82aa 0x125618889c48923 0x7a60f481ed08f9 0x7b61b1870314d9) (w 0x23321a6c60f0699 0x137c40c447d8206 0x59c4ad811b0b9a 0x60c2f3449d8166)))) (q (q (q (w 0x138617781f489a7 0x1cba294c5cf0e75 0x113c519452f8ad2 0x172438585f50f6e) (w 0x1bf229ac2c102ce 0x153611280d10182 0x10e22aac22504c9 0x4c22adc353108e)) (q (w 0x106420a830311d6 0x3b441d413195ce 0x12f40c284788abf 0xd3c36884aa830b) (w 0xc3449b44798942 0xb6c498430d857e 0x217c48780828af3 0x694564818302be))) (q (q (w 0x69602b87870afa 0x16d22bfc5f30a35 0xf9c14745819202 0x178426c879a851f) (w 0x27940d2860c8b1f 0x8441a989930972 0xd1c16e87888b23 0x10541b485588b27)) (q (w 0x12f625e897a882b 0x156636786e10f49 0x28a2d5ca3704cd 0x80c089811101d6) (w 0xbcc47e83030ffa 0x29b2051c8fb121a 0xe7a075c4f50ebe 0x12a40d9439f81da))))))) (q (q (q (q (q (q (w 0xba620182e88367 0x222d7c2d70721 0x3ec11e45c9847a 0x173e112889c8b97) (w 0x2a822eac0d90dd5 0x1a622edc68b0cce 0x17ce35285ef806a 0xee01d803904cd)) (q (w 0x17d634f80350d25 0x50e0a182590011 0x1a7a12cc37108f9 0xb2c235444b8896) (w 0x5e424984550106 0x4e609c82b88597 0x19e2300c3bf0cc5 0xc844c646038b22))) (q (q (w 0x115439887a305a2 0x115442280090926 0x18362c886808643 0x184e215853b1391) (w 0x14ec4ca46018c02 0x10ac30083c304ea 0x1e3c2c246018c26 0x11540bb88448b0b)) (q (w 0x8c16581c30382 0x2443b89908c3f 0xf0c16581c10c3e 0x8c2c28601020a) (w 0x124c22a89890856 0x12dc50c42cb8c26 0x21bc18284c48c03 0x244c004822d080e)))) (q (q (q (w 0x262416583b102ea 0xb2e309849308aa 0xa5430687f50d31 0x13140fa81fb05b2) (w 0x184c4c483b90762 0x10ac18283190516 0x5cc00b84550926 0x1a2c16582cf0106)) (q (w 0xc1427041738046 0x1154249828b8006 0x26220b9c2cb02e6 0xc249845500e6) (w 0x11544c4835f00fa 0x2a62039c42b0926 0x1a643ff860b0aba 0x12dc0e980730d86))) (q (q (w 0x6400f846b127a 0x1e4c3d182bb1266 0x11544c484b902e6 0xb2c00180050926) (w 0x28740d4858482e7 0x115413981931506 0x121c0d442958926 0x183c1a984d08353)) (q (w 0x165c15382b70b3e 0x26bc03983a10aba 0x127c292821b0597 0x6400f846b1046) (w 0x26544c484b91266 0x10ac44983c302ea 0xa5401183d9000a 0xd7e22a849302e6))))) (q (q (q (q (w 0x68c00b88cb0595 0x20c24f84b30a4a 0xf64105835f131a 0x7d40cb83050682) (w 0x26541e181a9091a 0x262425c842b1126 0xa540b9849308aa 0xd4c09c41a98046)) (q (w 0x232c039c0730aba 0x20c24f81a3002e 0xf644c484b9131a 0x124c0b982950046) (w 0x86c039420b88aa 0x7c2358823093e 0xdd410589330032 0xc141a083ad07b2))) (q (q (w 0x12340fa819704b6 0xa540b989890972 0x11540ba81a90046 0x26409c401f8926) (w 0x70450c849f06a6 0x262425c801f10ee 0x8c14a849308aa 0x9a42c881c4803f)) (q (w 0x7e0b98295003e 0x1a62039c25b0ae1 0x149c1dc80999062 0x7e0b98493003e) (w 0x2209cc2950c05 0x149429588450e62 0x116c26281c11432 0xec43e1817506da)))) (q (q (q (w 0x11542498023052a 0x86409c86568353 0x1a40d4802302e6 0x124c22a8989003e) (w 0xdd44d7401f82e6 0x11540ba8933045a 0x84c32141398926 0xa2c0bc41738cee)) (q (w 0x2634041879303b2 0x18ca0d4c49308aa 0x696108851d034a 0x69456484db1491) (w 0x198c361868b0422 0x263424f808302be 0x1a0c01184930a8a 0x14dc1da808c834b))) (q (q (w 0x1f44458644811b 0x196434783190166 0x7c443f81fb011a 0x14441b987b1038e) (w 0x151422a84b10616 0x5c1be81a30d16 0x8c4c681d902f2 0xb9c16c84930106)) (q (w 0x2cc02841a5834a 0x19ec32c868f0c8a 0x1cc44941f1876a 0x255c1a1807d03e2) (w 0x12240cb88cb03ea 0xdf400b81a5091a 0x57c0d181d902f2 0x1a2c22a898d0106)))))) (q (q (q (q (q (w 0x5e24985450046 0x24443b81c10c01 0x96c42f82e70616 0x124c22a889304aa) (w 0x2cc26940738046 0x1964347848d0422 0x68e1da83a30cf6 0x68c44980730f41)) (q (w 0x115448982d1059e 0x124c2a280230d16 0x1c429d4073802e 0xb3c18540718122) (w 0x145429b84268123 0xc742788a190386 0x2416a895306ea 0x94c03888e90122))) (q (q (w 0x8c0ba89c91126 0xb9c2458073002e 0x1c622a84930912 0x84402b877b109d) (w 0x1c41da867b0cb2 0x122c244818305b2 0xaec249854508aa 0x1d542d64071802e)) (q (w 0x134c24640918166 0x15c04882fd05b2 0x196434782110166 0x11541da83b10cf6) (w 0x21dc47940918926 0x11ac50c81390382 0x4e6011849308aa 0x18040fa81c110ed)))) (q (q (q (w 0x4e418e86af0a6e 0x1c404889c90ae2 0x151400b82bb00e6 0x8c345849308aa) (w 0x144374017803e 0x1c619084f106ee 0x5dc4c882530612 0x70c43b845f098a)) (q (w 0x115429b86010382 0x272401184931126 0x1a6c10c853a80e7 0x1ce18e80728123) (w 0x2644182832110dd 0x70c43b84c502ee 0x11ac50c80250382 0x1154048853700e6))) (q (q (w 0x8c24985271392 0x4e626d851c80e7 0x1a6a0d1c0230351 0x1c20d2c2190a6e) (w 0xc2430081c30a2a 0x66412982ef060a 0x68c039848b0912 0x149c4e48893034a)) (q (w 0x1c6011849308aa 0xa1c31f821300d9 0x110c21f8173026e 0x87c129807d132a) (w 0x11ac4d7849f03a6 0x9400c817706ee 0x21bc55e81c3000a 0xc2419c83430c02))))) (q (q (q (q (w 0x12340fa8197060a 0xaec345849308aa 0xeec01181a9060e 0x286418e86008033) (w 0x6a400c88770382 0x1abc011849308aa 0x5c3618071028a 0x1a9c17e4019803e)) (q (w 0x2b5c2bd85ad03b6 0x22012c67900ae 0x12c34d406d8e56 0x1ce1e080690d32) (w 0x9634682bb0049 0x15c01280b90105 0x8441dd868d0166 0x86433c86570d36))) (q (q (w 0x5c038801900e6 0x7c011868b0926 0xe8c2c24017852a 0x98413384ed0c0e) (w 0x125c522819304e6 0x394059882e8033 0x1a2c0fe86630d32 0xec448981ef14b2)) (q (w 0xa9c52281930a8a 0x21dc30384ed1406 0x9cc24b801903f2 0x9615a8090803f) (w 0x9241c381cf0f51 0xf0c29d80250dce 0x28cc35b402583fa 0x1cfa038c5630d9e)))) (q (q (q (w 0xb042a983e906ce 0x1c408586b7009e 0x1c4356865680e3 0x22c0af80090052) (w 0x1a641138249013a 0x394227832503de 0x14dc36183bb1406 0x13b400f81d1004a)) (q (w 0xc1443b860709ca 0xa9c25c81f905ee 0x29341398a450032 0x16da038c497002e) (w 0x2404987590dfe 0x60449e803900ea 0xa9c430821d10b6 0x110c00c81d103fa))) (q (q (w 0x280c24b8a4d148a 0xeec34c827309da 0x1adc3528497148a 0x744012807100e7) (w 0xa9c5228a4d04e6 0x139417b83050972 0x7e443b860709da 0x7c24b80170032)) (q (w 0x6041418226803f 0x24045885b038e 0x29640dc81bd0072 0x13b45018193003e) (w 0x640fc88770c0e 0x7e1398497002e 0x2410e801d0b75 0x45c08c80f9037a)))))))) (q (q (q (q (q (q (q (w 0x280c00f883507d6 0x255c1a1860709da 0x9cc0fc82f710ee 0x6424b8a450326) (w 0x7403d821c803f 0x45c08c86fd037a 0x760c9883507d6 0x86432b8389105d)) (q (w 0x6415380730a76 0x24c24b8a4d03fa 0x60449e807700ea 0x87442d808b1422) (w 0x74407288610206 0xcd419f801d0032 0x6402083a305de 0x9624b8273148a))) (q (q (w 0x16bc35286ad0d31 0x4e009807f0282 0x110c0ad87b50a75 0x216c0c0824b0026) (w 0x6e403280090116 0x9cc00e802514b2 0x13ac00c8a4d0326 0xbbc19f8335060a)) (q (w 0x10424b8a450746 0x1d0c2458a910dca 0x5c1398193003e 0x1f6c28d4013892e) (w 0x5ac2d688e08033 0x7602782c5015e 0xb6420983610749 0xf7c29c8715159e)))) (q (q (q (w 0x962298924803f 0x1a2a020c5810a15 0x3ec4c340658bda 0x22038c12b0252) (w 0x1ce1b689490186 0x1cc50380d30539 0xdb41df8017047a 0x198c06a808e80e7)) (q (w 0x4c1378a5b0a12 0x1de2f6868280eb 0x1d600980750d16 0x17b403dc0130d05) (w 0x154c0a988ac80fb 0x57c331868b110e 0x89434c87eb130a 0x304122407f8d16))) (q (q (w 0x1fc331822501a2 0x5c03e868b0ece 0x5c35b80750026 0x196c1f68ace80eb) (w 0xed432b8363002e 0x1d41dd86990782 0x57c14c881e80fb 0x29bc26081a103be)) (q (w 0x135419485a50c0a 0x8442bd860b013e 0x57c3f5407f8ca2 0x1b3c1958461013a) (w 0xfa41eb807f0582 0x1941b184a1159e 0x195c03e864f0ca2 0xf041da86990cb6))))) (q (q (q (q (w 0x5c23980750776 0x4e411b40658026 0x3b411e869c80eb 0x16742b2810901ca) (w 0xe34004809d0eca 0x100c1dd84631362 0x157c34e407d80ae 0x1f602b807d06da)) (q (w 0x1a4403fc0b3101d 0x1dc33e807d0107 0x1de0328013002e 0x15f44fa815500f1) (w 0x226415387c50b3a 0x17a40af88dd0532 0x9bc11287eb0496 0x274108882e80f3))) (q (q (w 0x3943d788d1054e 0x1a0c03c87af1156 0x1dc345826f044a 0x1940828013002e) (w 0xfb400c88de80ef 0x22fa03cc4a10033 0x1f6468885b10ce 0x1fac3b8837d04b1)) (q (w 0x9840c1877c811f 0x145c3f585b302be 0x246108822504de 0x1dc048809d101d) (w 0x6433b409180ca 0x1c9404780088033 0xeec4a5850900fa 0x19f433284a10032)))) (q (q (q (w 0x4c00b826f0122 0x1dc03281050a2e 0x9610280248033 0x203a047c5ed0cd9) (w 0x1a0c04780918156 0x1dc0328013002e 0x1dd200cc0190d16 0x11b441286430b3e)) (q (w 0x84402b83b5156a 0x24bc05985db0d1a 0x25ac10c868b0a6e 0xd72032c68b0106) (w 0x2354320807782aa 0x2341608ad70ac6 0x9a420480b3076a 0x19433e86650cee))) (q (q (w 0x15ea032c68b0a6e 0x102403b89f50b7e 0xed404681670582 0x194432d86990c9e) (w 0x5c3458065038a 0x1b0c29b896b0026 0x12c33540658032 0x9bc54b87bb0cd2)) (q (w 0x14dc009801700ca 0x21ca032c0190d86 0x205412580e10116 0x25ac13782250266) (w 0x2184429898480ef 0x2a5c03b8795116e 0x4cc4b5826f044a 0x4cc2ed894c80ef)))))) (q (q (q (q (q (w 0x1a643ac87608107 0x4cc04186510cb6 0x5c03280770d16 0x64361896b0026) (w 0x296c4b5806680cb 0x2b2203bc5370776 0x2a4c48a82110af6 0x1dc33c869d0cae)) (q (w 0xf452d809d0d16 0x14dc03283bb088a 0x5c00c86c312d6 0x244c2e440198026) (w 0x1ce07e807280cb 0x103432989b100c9 0x194116848280ef 0xe5c34e40839226))) (q (q (w 0xe5c351408b8bda 0x24fc34e408b8116 0x22e345808b0432 0x23e00b826f04ea) (w 0x195c2f682190cc1 0x9d400b808f0cb6 0x1c5a047c26f0d16 0x24442da40938af2)) (q (w 0x2842c68108813f 0x27c04980e90446 0xf4c250801d06a6 0x3cc09840938ec6) (w 0x183c2f58ae909aa 0x158c2b3856b0dc2 0x80c0d587fc813f 0xae205cc0a1020e)))) (q (q (q (w 0x17ac2d187e9004a 0x7408689970262 0x1cdc587401d8942 0x2e400e8563013e) (w 0x1d8c4d583d30126 0x35c340801d8942 0x19f4328867906a6 0x9d40098017011e)) (q (w 0x253a012c26f0d16 0x51c14e408f881a 0x1502049c09d0d32 0x24c04fc2110582) (w 0x1a2c01280938422 0x194400b865b04de 0x11fa05cc01304ea 0x2e43b040d78a6a))) (q (q (w 0x4c00b86510cb6 0x2e6137868b04ea 0x2e4137892f0d15 0x4c34180170d6e) (w 0x384059869881c3 0x38605c826f0d16 0x5c34587610d6d 0x2ac33940f384de)) (q (w 0x2e4137868b01e6 0xdb41d8807681e7 0x4c079868280ef 0x1de01280e100ee) (w 0x19406387970cc9 0xdb41d8894f1362 0x3841e787f081c3 0x1a043fa84a10cee))))) (q (q (q (q (w 0x1dc0d680e18cfa 0x9bc34580250172 0x1ce2079c0170026 0x9ec07281590f72) (w 0x238c34840f980ae 0x1fd424e86b481f7 0x38407980fb81f6 0x9bc3458013002e)) (q (w 0x9603b80b9004a 0x1de1b6835301f1 0x25604a801b04b9 0x19400481990ea1) (w 0x17942c1834c80cb 0xd4c02284350bd6 0x104409f80cb004e 0x5ec25a8533079e))) (q (q (w 0x21cc29d822f0506 0x259413182ad10b6 0x120427783730826 0x15141d488f30756) (w 0x184450381970036 0x1e2a00dc09500ca 0x4ec0138353008a 0x12d42998aa9027a)) (q (w 0x109c42d83c702f6 0x2594156853b045e 0x8ac16c82e70826 0x25c41338ac109d2) (w 0x281c00d855504ca 0x1cc04a80650c22 0x5c01280190026 0x2a2c4d8401b80f6)))) (q (q (q (w 0x21244e189c10106 0x6c331402786da 0x1a2c04980d68037 0xe54543801310e6) (w 0x1ec10880170cb6 0x198a00dc01b0772 0x1b0a00dc01b01fa 0xa5c38d401f803e)) (q (w 0x19a42f281970c2a 0x3ec27387510b06 0x3e455a89b30a42 0x8441a980570d16) (w 0x1a2a013c0271212 0x1dc34840659212 0x13bc08e4027804e 0x24241a9868701f2))) (q (q (w 0xd845164073820a 0x14243858483013a 0x1a2c2d68225119a 0x1cc1a9849d1216) (w 0x9400d8019004e 0x192013c07b002e 0x1ec00b801b093a 0xec434c80170d6e)) (q (w 0x59c0424027804e 0xdb407c407381ca 0xd4c03986910762 0x9c00d89090d16) (w 0x62a039c07b002e 0x20bc3e78161006e 0x15c1088085103a 0x11cc03980650166))))))) (q (q (q (q (q (q (w 0x5c01380e50036 0x414045401b80f6 0x9e00b82310036 0xde025803d0d31) (w 0x19634c803d0d49 0x19424285ed0d45 0x19600b80130036 0xe4c15d875b0601)) (q (w 0x17c0044073877e 0x17e095898101ea 0x33c1df81510246 0xa4c1e7807280ef) (w 0x33c03b864700aa 0xf435a828f0cda 0x19432d869d0422 0x6c01383530d32))) (q (q (w 0x9e00b8013004a 0x1a7202fc05f0249 0x6c013809f090a 0x13742944027802e) (w 0xf413440658236 0x12fc31d40738cf2 0x199403b86410aba 0xd4c00e407b8f2e)) (q (w 0x1a0433c807b0ca2 0x19f4012801b00e6 0x760098017004e 0xf7c29186e313d5) (w 0x1a04250801d0cee 0x9c33e867900e6 0x7600d8013002e 0x36c064807d0011)))) (q (q (q (w 0x11f2013c225130a 0x9c002800301ba 0x50a001c03d14f2 0x2b344d68a790a5a) (w 0x195c35082410b9e 0xc11284f31212 0x2b3c35b40038d06 0xdc1b186c307be)) (q (w 0x1a2c00186a50d32 0x5c012801b003a 0x1562001c0190026 0xf419940058942) (w 0xc00c86ae8027 0xb040b380648007 0x6643c864c802f 0x4e0ce80130d6d))) (q (q (w 0x6e1b683b10715 0x7620083170899 0x12012c36f0179 0x1b8425087fb08b2) (w 0x10dc1e283f2804f 0x30c2e58008806f 0x1960aa83f8807b 0x1ce08880a10405)) (q (w 0x1a2a03dc5430b4d 0x267c11b407d84f2 0x20e39b86e10ff6 0x20a412383270df1) (w 0x148c5748ac707d2 0xc3c12340858942 0x2512045c4cf09aa 0xfd429f409388a2))))) (q (q (q (q (w 0x1b840da8082812b 0x14dc28140838942 0x12c37786c2813f 0x2f6474838a8173) (w 0x6a06bc3fb0c31 0x1a2a06dc40b11d2 0x2cc1c240e183ee 0x3e616f83a681e7)) (q (w 0x105207dc8db0d15 0x80c41e410387a6 0x42e20c834a820f 0x1a2a066c0cd0d15) (w 0x89434541119042 0x466114868a822f 0x1e7208dc2751111 0xfc208ec50d07a6))) (q (q (w 0x72c59541238156 0x4c60bf82b90a3a 0x4de24a834f0601 0x4e62e686390fb9) (w 0x1a2a09ec16d0d15 0x934345413f8492 0x50e365868a8283 0x1a2a0a2c26f0d15)) (q (w 0x94434540d581aa 0x316062868a828f 0x1a2a060c0c10d15 0x34434540c98192) (w 0x5ae121868a81a3 0x1a2a06ec0dd0d15 0x9ac345416d82de 0x5ce136868a82df)))) (q (q (q (w 0x5e20b8c1710d15 0x8c40c041778462 0x5ee14d868a82f3 0x1a2a0bfc6fb0d15) (w 0x207c34541818fc2 0x64e3f5868a8317 0x1a2a0cbc5c50d15 0x233434541998f2a)) (q (w 0x68e45b868a8343 0x1a2a0d2c8870d15 0x234434541a99166 0x6d64eb868a835b) (w 0x1a2a0e0c9a50d15 0x8c407141c38f4e 0x716553868a81c7 0x1a2a0e5c2c30d15))) (q (q (w 0x22e434541cf9632 0x766588868a83a7 0x1a2a0edc2310eb1 0x8c426341df9556) (w 0x7c6118821883df 0x19a0fac23112d9 0x1c9434540678462 0x7e63d7868a83ef)) (q (w 0x1a2a06fc23101bd 0x8c34541fb88ce 0xce11880328047 0x1a2a105c5550d15) (w 0x153434542139476 0x86e2e7868a8433 0x1a2a112c77f0d15 0x38c4c042279026)))))) (q (q (q (q (q (w 0xfc0d7819a81c7 0x1d9201fc12904ca 0x1c1404242298a9e 0x8d40b484db046e) (w 0x216041860b0bfa 0x15d40848a671191 0x1b6c49281bf122e 0x21428e86390fd2)) (q (w 0x2cc25082b9040a 0x166c11a816908a2 0x20e04185fd0ac6 0x2161d7836d0179) (w 0xe0a05ec3bd0291 0x50a0a4c92310c6 0x34c41f414382e6 0x1cdc370807481a7))) (q (q (w 0x7760e681dc80eb 0x89a025c04b0d85 0x1c2c3c0422781fa 0x27411442318e6e) (w 0x8f60af846e846b 0x90625083df0afd 0x59426f81850b81 0x61611d823702c2)) (q (w 0x152a121c4af09a9 0x278c17f402f805e 0x92605988d4848b 0x98a125c3490999) (w 0x10cc178424d946e 0x2bda128c3b510d2 0x2a8c025425394ea 0xc184825084ab)))) (q (q (q (w 0x526250814884a3 0x225c298831b1369 0x77c34142598802 0x96e286851e83bf) (w 0x9a619182f30509 0x5940c287910299 0x8ec26f82210446 0x34017414d846e)) (q (w 0x1042006c30105f2 0x159a017c3050612 0x179c08984750b2a 0x6161088057103a) (w 0x88e0d6892b0221 0x1a0a135c3571615 0x4640a0417182e2 0x3f40e2426d8182))) (q (q (w 0x9be4328682838b 0x25da02ec05d0d05 0x3de1dc800301ee 0x2f213cc09d0299) (w 0x6ec34140bd819e 0x48c0f185c08377 0xac2d187e90566 0x247c49485bd0c4e)) (q (w 0x230213dc0ab09f2 0xf9c3cf40ad815a 0x1adc2e386bc8507 0x63c04c42858d86) (w 0x2c340548206850f 0x2561dd80948153 0x862103c8370095 0x9d403b421982e6))))) (q (q (q (q (w 0xa2e25384ca80ef 0xb20e6c1cd15d9 0x83c020402d88a2 0x83e13e86828083) (w 0x115c224851913f1 0x67c341808108a2 0x7b42e985ff0b62 0x29b42e886cf166e)) (q (w 0x206160804b06c6 0x1a0a09ec13d0d05 0x9cc341419f8932 0x85e10b868283db) (w 0x1a0a031c0630d05 0x16c341406180c2 0x5b60b6868280b7 0x1a0a138c2710d05))) (q (q (w 0x6bc341416f82de 0x6360c68682835f 0x1a0a0c8c1910d05 0x6e4341407d80fa) (w 0x6de0db86828373 0x66a0dec1bd0d05 0x6740be419b833a 0x5de0ce817682fb)) (q (w 0x23d20cec19d0935 0x39c101427387a6 0xee4107850884fb 0x6c644881b0851f) (w 0x25e1388061012d 0x247c313800f0e9d 0x3e05584f904f6 0x1740d789ef0011)))) (q (q (q (w 0x4220d7c27100c2 0x78c4928049122e 0x1f1c3e485630bfa 0x8dc26d845100ea) (w 0x10dc0f282c88213 0x53e0a788fb105e 0x10dc0a782ab15c1 0x17ac47d85610ade)) (q (w 0xe42086c10d0ad6 0x53e1b682cd01b2 0x4a20f2c4bb0495 0x22125cab71642) (w 0x99a13dc24b00ba 0x8e2149c1910202 0x8e61b6898f1382 0x1db214ac0630251))) (q (q (w 0x3f409481251412 0x4b404d42978c22 0x140c0ce820e8137 0xa3a096c0030a0e) (w 0x1284084428f833e 0x142214cc5f90fd2 0xaec11e429b83da 0x1e1c2be82fb0ee6)) (q (w 0x3f411c423d80aa 0xdc408d80088473 0x18457d411b89de 0xad64ba898e853b) (w 0x2ba428681630115 0x128439e80050c42 0x183c2cd86e10422 0x20a002c7650b3e))))))))) (q (q (q (q (q (q (q (q (w 0xb443f140838bda 0x10e19d80428117 0x58e068816d028d 0x35410d811b0ee1) (w 0x14b40bf42c3844a 0x1bf44d3800882ff 0x3741be8192858b 0xad61b682b48593)) (q (w 0x66a165c80b012d 0x3fc12e826303e6 0x72c161419b845a 0x99418f81bc8587) (w 0x6340e341bd84ce 0xc0ce8068859b 0xb3e0b881c280d3 0xb461ce832d0735))) (q (q (w 0x1b74075814b0d89 0x21720a5c4f90c36 0x70a16ac80b049e 0x6ea0e1c1710e66) (w 0x7440dc41bd837a 0x59421442e784c2 0x5a422e404d809a 0x10c54e4165895a)) (q (w 0x47c04b800910d6 0x18c2021c05d00c2 0x2204bc2371002 0x4a202ec05d00c2) (w 0x60208fc271035e 0x3040d04169827a 0x69413d40f581ea 0x6da0c0c1170e66)))) (q (q (q (w 0xaca02dc19100b6 0x40410541a5879a 0x5a2080c16f0322 0x9a20b4c16f02f6) (w 0xacc09889350556 0x1624181417b8312 0x32105c2b9035f 0x16f2006c0a706f6)) (q (w 0x13744bc40a783ba 0x83402783cc83bb 0x18c42de891f1252 0x6fc101892084f7) (w 0x4c405080af079a 0x168c13d82a90556 0x187437086270fd2 0x25e438c413189ee))) (q (q (w 0x136426e83690a3a 0x1874370814b0552 0x186c2fd82df03d2 0x132423b41e989ea) (w 0x136426e82b10a3a 0x189c2d1814b03d2 0x186c2fd861d0dc2 0xaa4105414b89ea)) (q (w 0x168c48682f30566 0x189438788fb0c4e 0x1ff4253852283d3 0x6da105cb1b04b6) (w 0x6f212dc25f03a2 0x202c07e82710596 0x5d6127845502ea 0x97e07e82710b55))))) (q (q (q (q (w 0x69649483f10349 0x9ee4058a3704c1 0xcf212fc80b04bd 0xd443cc89270972) (w 0x4c609886308563 0x23ec48682f30b71 0x50e07e81428597 0xb2e15482cb0b0d)) (q (w 0x8e2134c2a904d1 0x69211cc3b304e2 0x13f431387e90b46 0x15ac089804f034b) (w 0x6da177c4fd0c4e 0x31c496417982f2 0xbb43fb80090576 0xdb448983ad05b2))) (q (q (w 0x7f402281b6818f 0x1c3c01b895883fb 0xa9201bc4fd0c4a 0x16e40ff40d981b2) (w 0x168c139893505e6 0x189438781890c4e 0x244c036418989f6 0x13f40f4869880db)) (q (w 0x7fe366869883d3 0x64410e885b02f1 0x544065876f0526 0x151402e811f024e) (w 0xee414780f701fa 0x1c4a08fc6c10cc6 0x9f408641798442 0x6bc0df841d12a2)))) (q (q (q (w 0xd4c1ee83d1040a 0x159438780a2821b 0x432051c59d0b42 0x43605182b715d6) (w 0x2cc05183f10595 0x17ac2b187370556 0x432051c8e70ad6 0xb32086c0b302f2)) (q (w 0x98c13381c90456 0x2c05180e5079a 0x434153829300da 0x1a6436081ed023e) (w 0x28e215822e80db 0x4360cf81ed1091 0x26c400d80a305ae 0x1b41d8836d05ca))) (q (q (w 0x6ba036c3cf0d82 0xdb401e40a38552 0x5e603681fe807b 0x37e0fa80df0569) (w 0x26c406f828f0541 0xb9400d83b1129e 0x1b04001817906da 0x1b621583cf00da)) (q (w 0xf6a039c0731281 0x1ff403980e7020e 0x16842b2870f05e6 0xa2a039c2b30b3a) (w 0x2c7416e81e50b52 0x183c15c820d035e 0x178c2f285a30f0e 0x11aa073c2a90bd6)))))) (q (q (q (q (q (w 0x39c21b4107849e 0x155a073c35300e6 0xaac15481af0e32 0xd4c0738073083a) (w 0x5644d083cc81cf 0x17ac1a3841d0ad6 0xaa415582690e42 0x584442407380e6)) (q (w 0x59c49c87aa82b3 0x15c0ac807282cf 0x1ce03683e307a6 0x56633780cf0cb9) (w 0x253c043c0870cc5 0xf9c36080730d32 0x2b7a039c3cf07be 0xfcc18883131102))) (q (q (w 0x10b420b841d0422 0xde4039806d051a 0x1a52048c06d0122 0x1fe036809100fe) (w 0x13544f284bb095d 0x167c39b860f065e 0x8441a987650b36 0x1ae415d81670123)) (q (w 0x27401e83e507aa 0xbd44d886710716 0x1a541b689d50d42 0x1afc03683cf072a) (w 0xf603f865f00e6 0x3203fc28d00d9 0x1fc20e8a430b02 0xd4c036803d0422)))) (q (q (q (w 0x183c1978242801b 0x8442cd859f0e6e 0xf44146841d0eca 0x3400b835307ba) (w 0x3601e807300da 0x1af200bc29f02ed 0x9d414b403d8006 0xf4006407f8772)) (q (w 0x2744a7869882f3 0x21a0d7c00d079e 0x4cc34c894f030a 0x1d840484185879e) (w 0x61433983e507aa 0x34039806d035e 0x3f403f418582f2 0x1043268151035f))) (q (q (w 0x8cc1bd80b30cc6 0x2420a8c7610083 0x1040a883dd07a2 0x34039806d030a) (w 0x26c406f400d82f2 0xc1b683b1129e 0x36c19d89a68083 0xc3e1819d088e)) (q (w 0x253c2ea84e30762 0x1aba036c69905ca 0x2a5a033c10d00ce 0x19c347807383da) (w 0x27a454b868e80cf 0xf3c0368067041e 0x59c35b4067801a 0x21c14c828480db))))) (q (q (q (q (w 0x108c47486bd0d6e 0xaec04e86af084a 0xc172801b129e 0x19c34c86c30266) (w 0xa6a033c00d079e 0x343574091833e 0x1cdc2fd814c81b7 0x1442b1856102c2)) (q (w 0x198c059864d0492 0x14629b83b500ca 0xc54202801711b1 0x4b403584b1081e) (w 0x54c3f981150616 0x14dc0468a9700a2 0x36c54b81ed076a 0x19c00183cf0d7a))) (q (q (w 0xc003819a802f 0x8dc12381d6800f 0x17ec39b86db065e 0xae402685990b36) (w 0x1af433180b30422 0x1b0c1f483d70006 0x6ba026c067002e 0x13606d804d02a6)) (q (w 0x9bc35e80830d6d 0xed4001866303da 0x3dc02e807080cb 0x1340328153041e) (w 0x5c36180db076a 0x10434c401780ce 0x44c0c385dc8083 0x84402b85e7100e)))) (q (q (q (w 0x19cc33186bd009b 0x1b0a032c1db0006 0x194357806780e6 0x341e78041115a) (w 0x23a40364041802e 0x109421182bb013a 0x1af4172801b129e 0x6e35780030d32)) (q (w 0x2421e805d12f9 0x253c4d889f70186 0x83c1dc836d05ca 0x1abc00d869900cb) (w 0xfb44b586c28037 0x10400d86af0ce6 0x3600683cf002e 0xa5200bc85b03dd))) (q (q (w 0x34360401b82ae 0x108c2128084801b 0x91c12987208083 0x12a42fd860f12f2) (w 0x179426b850d0a1e 0x26ac3cf87bf0bbe 0x1242035c3530f82 0x44c0f182810112)) (q (w 0x48c09a82b903aa 0x172036c0ab0566 0x27401340718186 0x49c01081b680e7) (w 0x25c402e821d05da 0x6c12e826704ca 0x6e07e82711016 0x4a409280bf00b9))))))) (q (q (q (q (q (q (w 0x1fa42b6806c8043 0xdfc0ee80f280db 0x15ac38585fb057a 0x17ac2f085df0e82) (w 0x1a643e080b306a6 0x3433186bd0d5e 0x1b041da83b10006 0x1f0411885e08107)) (q (w 0x2261608148810b 0x1fda046c19f0a05 0x270416c840b1336 0x178c0728787131e) (w 0xdb41a987c103aa 0x19ca05fc00d0d32 0x2740558699011e 0x23e3608083017e))) (q (q (w 0x3404780b30109 0x1b0c3b186b6810b 0x34042853b011a 0x198c21580830d82) (w 0x244c11a808a810b 0x342ad80848117 0x7b44b486ae810b 0x23e3608083010a)) (q (w 0xe3c3f4809d0211 0x24c29182bb0c72 0x24435e86b70942 0x198c1b686c30006) (w 0x1b040068083011e 0x1adc0598088817f 0x154434c40898d32 0x24404486bc8187)))) (q (q (q (w 0x3433186c30006 0x2fc360808f0106 0x100402082a28113 0xdb435788d30796) (w 0x1041ff830a811f 0x22c4e14041884a 0x1b0c35782510082 0x214041800d011e)) (q (w 0x1ada045c0890d82 0x1abc04f86c30bda 0x214041808b033a 0x20e36080030112) (w 0x134339840900a1 0xc35e86990166 0x22404186af0d82 0x30c361404d810a))) (q (q (w 0x198c041800d009a 0x8bc00b88ee809b 0x270443a840b10b6 0x8e44678291131e) (w 0xc1b689d301fa 0x13410783b9051e 0x8cc40640178d82 0x1adc34c82c1023e)) (q (w 0x83c147810506a6 0x5e00b86c1009a 0xee435b801f0d31 0x5c29d88e5051e) (w 0x1abc360804d041e 0x273c175812a802f 0x2164032843b0882 0x3dc02e820f0772))))) (q (q (q (q (w 0x1a643a68092803f 0xa3c00186bd0d6e 0xee410789690d86 0x1b040068017003e) (w 0x156c3574017809a 0x1060208290803f 0x1460a982330451 0x1fc07186110011)) (q (w 0x1adc020869900a2 0x9d44b586c30bda 0x94407b83b901fa 0x1b040268017003e) (w 0xf9c035400d801a 0xc0c4fe862c802f 0x41a00fc2e10356 0x3e42ef404188aa))) (q (q (w 0x152455688d70aee 0x209c0278203132e 0x1bdc1f280ef01d2 0xb7c1cb83530156) (w 0x202c127848a809b 0x78c15c405188aa 0x15a439b85a1124a 0x2ac089882b0ac6)) (q (w 0x10bc2c7843080cb 0xd54404406b86a6 0x1c44169407f80aa 0x914169408386b2) (w 0x1b202ac05506ae 0x1b62f585a30ad6 0x19cc1f3806b0d79 0x1b04001800d0d4a)))) (q (q (q (w 0x49c506826480d7 0x17ac02281830fd2 0x10dc3c586df01ca 0xefc13a8a711082) (w 0x1af404c82df06a6 0x1a9436080030d5e 0x12f2042c00d02b6 0x143c48384a7039a)) (q (w 0x40c14187bf0832 0xb7c1a9806b07ce 0xc33986bd0d86 0x1abc042806b8d82) (w 0x69a042c00d0d4a 0x1b43e0408994e2 0x198c35e8353009a 0x3435280030ce6))) (q (q (w 0x1e2a026c6af0d82 0x9d451e804514e2 0x26416f8353077e 0x1a9436080030d7a) (w 0x1a94357806b001a 0x1160068085009a 0x1bd2026c00d0d49 0x16642c582b31002)) (q (w 0x114411f806480d7 0x3bc1dd80910d6e 0x39403586990dee 0x9540f6803d0dee) (w 0x13436080ab101e 0x6cc13c4065808a 0x17ec2ce8357047a 0x166c37087370b32)))))) (q (q (q (q (q (w 0x1ae169859f0c1e 0x1b6360887d0d85 0x28f2042c03d0d81 0x1be2031c15700c6) (w 0x59439e8ae90a02 0x182436786e10bf6 0x85413584790c16 0x114425080630c9a)) (q (w 0xeec04886630d6e 0x1c62045c2df03da 0x11ec4bc852303d6 0x143c2fd863708ee) (w 0x170c3a484d70a1a 0x2dc1f680b9040e 0x21416f808b0d32 0x23e00686a50d82))) (q (q (w 0x28f402f805905d5 0x1a4035864d02ae 0xf416f866304ea 0x1a9412a86990776) (w 0x1b404786c1001a 0x1163398065008a 0x3435280890079 0x2032c6af0d82)) (q (w 0x15cc55d836b0022 0x1b7407c87870d8a 0x10dc01585df0bc6 0x61a982df0f16) (w 0x1a9401e85050836 0x4600686af0d82 0xefc4e980d30235 0x1b0433180870026)))) (q (q (q (w 0x1a94022840d0266 0x4e00680650022 0x1dc325841b00fd 0x4c33080030d76) (w 0x11400880650d5e 0x4e00686c10d4a 0x1a9402580990d2d 0x4e009800d0057)) (q (w 0x23412c813b0039 0x7622283bb0a6e 0x111c09d833706c9 0xeec29b840907fa) (w 0x11140018a4b033a 0x11400986c3003a 0x4e006802b0d82 0x39a000c0011081))) (q (q (w 0xc34f8379082e 0x4c00689ab0d82 0x7408e80e6803b 0x1b04001869f1356) (w 0x76006801306f2 0x3b400f40658836 0x19408e89ab003a 0x1aba00ec6af0026)) (q (w 0x7e00686a50836 0x7c00180010cb9 0xefc00686af0d4a 0x1ac2032c01d0d82) (w 0x262c2f0826f004e 0xc32e8159041e 0x1b041a980010266 0x1abc00986a5008a))))) (q (q (q (q (w 0x19400f800d003a 0x2ab43c382088003 0xd4c3b289ab0b3a 0x192200fc5ed05be) (w 0x197420d808300ee 0x121435240658006 0x7c146406b801a 0x1b0400986a500ca)) (q (w 0x7400686af0002 0x1ada000c04506f2 0x27400c401d8122 0xaec04a839306b6) (w 0x661dd83451022 0xd5c02980ed0e71 0x174200fc2e90c9a 0x3b41cf86d300e6))) (q (q (w 0xb7c00c801f0826 0xf400e84a108a2 0xeec0228403009a 0x6600986c10002) (w 0x197200fc20f0179 0x64352801f0116 0x1143608003001a 0x129400cc0010026)) (q (w 0x21ec0bb401f809a 0x23a419b84ff08d6 0xe34275802515ea 0x1a401983bb0806) (w 0x33c0a98121017a 0x6400f86630806 0x436080130a2e 0x1ac0084001808a)))) (q (q (q (w 0x434c40118d5e 0x13400987d30003 0x660a986628027 0x8400e80e50101) (w 0x640f686630782 0x1340098001007a 0x636080450022 0x32c3b780590495)) (q (w 0xf040a9827500be 0xb7c02a86630c9a 0x3400986a5010a 0x400880450d82) (w 0xc2c19280368003 0x53c35b80d70562 0x7a41bc80c701b2 0xd4c36181f10d4a))) (q (q (w 0x1f4430e86cf1016 0x188c30786250e1e 0x104c33983cf09fa 0x11a4098800112ce) (w 0x15ac3f4853d164a 0x13f440586270b46 0x3600084f30d7a 0x46171804905fd)) (q (w 0x1352009c2870d49 0x284189854704ae 0x13c17981a5006e 0x7a41b6812f06f2) (w 0x189438786270b46 0x2c941a986230c1e 0x4c00089670826 0x3c09880010d86)))))))) (q (q (q (q (q (q (w 0x18943e883530022 0x1abc000800d09ea 0x3600088f90cc6 0xbba007c44b0d75) (w 0x1b0c00088a7013a 0x2cc1774011801a 0x1a9400886990002 0x4409880008023)) (q (w 0x4e04e88a68023 0x662ba81e10a8d 0xe542f9818f0d85 0x1ada00ec0010022) (w 0x12840af86bd0082 0x187403a823b093e 0x427a86270fd2 0x804157884e803f))) (q (q (w 0x43c0748019037e 0x7c02b832f008e 0x22f42c1856b0b46 0x427a86270fd2) (w 0x43c26e823e8033 0x15ac00080ed01d6 0x427a861b0c4e 0x66008801d0032)) (q (w 0x1ec3fe872d05f9 0x7e0008035026e 0x175c16d834905fd 0x1762012c035061a) (w 0x14341f780250406 0x128439e82bf0a46 0x187437086cf12de 0xd427a86250fa2)))) (q (q (q (w 0x1d9402040258002 0x55401980250d6e 0x19cc20187750c9a 0x10ac2f980310d7a) (w 0x13d431385a3001a 0x2ac04e8035072a 0x6400e85170142 0x7a012c0010022)) (q (w 0x284c21084dd047e 0x1b84076839f01d6 0x18943e886dd0c3a 0x427a861b05be) (w 0x13d430d86dd1146 0x27c42eb401f8002 0x12844df84ab1646 0xd437086cf08a2))) (q (q (w 0x9400f800105be 0x2bc05580a1003a 0x1874006842b0032 0x13d430d85fb0dba) (w 0x3633180010022 0x1284013809d00e9 0x1d7403087768023 0x6600682710042)) (q (w 0x1af400683b70035 0x97c006401b8d4a 0x6c35486a50002 0x130c55f89048037) (w 0x202c02882d513be 0x240c323401d84e2 0x427b861d0022 0x7e481864a8023))))) (q (q (q (q (w 0x63c13880630022 0x3401a8699077a 0x4600d86af0002 0x7622a824f0039) (w 0x3400d83950022 0x49403881288023 0x240c3244021801a 0x17d41de827100c6)) (q (w 0x6c1ca80110d5e 0x16f2008c00d0002 0x105c15882b30146 0x1adc17984370872) (w 0x189c2d183531016 0x1c3c3e8861d0d9e 0x13f4311860f0c4a 0x5d400e401b8002))) (q (q (w 0x11cc008801b001a 0x1b84387817a8037 0x187431285a30fd2 0x400884f90c4e) (w 0x440a580008023 0x1b5408587de8023 0x106c38f80f914fe 0x1c3c30d86dd05be)) (q (w 0x7600084fb0c4a 0x1abc1de8063003d 0x440078271003a 0x40c7801b001a) (w 0x1a9400085ef0d4a 0x85c232805a801f 0x33c15682d702ba 0x6f4115822f0716)))) (q (q (q (w 0x64443a8a8b13ba 0x263c14e89c10086 0x8446782390522 0x10ac0f483b306da) (w 0x3f413880010036 0xab2008c00f001a 0x97404d8263031a 0x25a00dc22d06ea)) (q (w 0x3f41388127013a 0x76000800f001a 0x1abc1db81530031 0x46007800d0022) (w 0x17434c83b30039 0x3410f822d137a 0x3c27b86270fd2 0x44339824d0002))) (q (q (w 0x3407e82710002 0x654156400d801e 0x14cc13282630a26 0x23e4006400f91da) (w 0x35411340018002 0x63c352400d8002 0x70a006c00d0d86 0xb0a008c00101aa)) (q (w 0x51a00cc001077e 0x2134018821302fe 0xde436083bf04ea 0x1b0c006800101aa) (w 0x4040fb82ce801b 0x3432b801d82de 0x7e00086c3031e 0x24a200ec0010039)))))) (q (q (q (q (q (w 0x2740c6863100de 0x5bc0ef82cf0332 0x23e400086c3003e 0x8600382c4803f) (w 0x9608b81450592 0x9200fc01f0d81 0x400e801f0762 0x9e0c881f6804b)) (q (w 0x45c0ef82cf05ce 0x40cf807d02e2 0x22a40b583fc8067 0x198a01bc00107ee) (w 0x7cc173403d801a 0x77c16782230332 0x67c03e8171022e 0xf400686d70002))) (q (q (w 0x7c01286a50d86 0x7c36180370d5e 0x3600f80030d7a 0x408c80c90281) (w 0x28dc0138266803f 0x96000816f059e 0x258c198848f0a39 0xa44288a1309ba)) (q (w 0x7dc44d82df01d6 0x5bc16780e50cba 0x17ec00880250046 0x187430d86e10dba) (w 0x400e86a5001a 0xea008c8f909f2 0x5bc0dc81bb03a2 0x28c200ec0010322)))) (q (q (q (w 0x5c400f80090322 0xb3c04e811703f6 0x247a012c00102de 0x168c0b782b903fa) (w 0x9e00084f90c4e 0x9400681890d5d 0x3ec352400d8022 0x19ca006c001001a)) (q (w 0x44012800d0152 0x189c2b58b06801b 0x44012800d09ee 0x46019800d8d82) (w 0x51408b83b10041 0x7ec00886a50002 0x40068145022e 0x8425286628043))) (q (q (w 0x36008800d0032 0x4fa008c04b0d49 0x40a040198002 0x9600081468043) (w 0x322014c0010181 0x406840338002 0xee00080dc806f 0x62a01ec001022d)) (q (w 0x408840418002 0x11600081928087 0x662023c001032d 0x40d140498002) (w 0x13e00081a8809b 0x382028c0010359 0x40da40538002 0x16600081c080ab))))) (q (q (q (q (w 0x73a02dc0010395 0x40e9405d8002 0x18600081d880bf 0x2ea031c0010341) (w 0x401140658002 0x1a600082188047 0x892035c0010435 0x4062406d8002)) (q (w 0x1c6000817280df 0x33203ac0010289 0x406a40778002 0x1f600081f880f7) (w 0x5b203fc00102e1 0x40b740838002 0x21e000813c810b 0x9b2044c0010389))) (q (q (w 0x40ef408b8002 0x23e00082ce811b 0x602049c00102c5 0x407a40958002) (w 0x2660008168812f 0x50a04dc0010201 0xed404840018002 0xfb42d181388123)) (q (w 0x3942d18470813f 0xf427c89290c4e 0x286042808f013a 0x1fc02d808b0011) (w 0x26c331808b810a 0x16403780088147 0x166042808f007a 0x26c04580a10cc5)))) (q (q (w 0x244c00a825a80df 0x1240c6804d04c2 0x1fc01e806f0d7e 0x56042808f011a) (w 0x1ae435580170ce1 0x8c00a80a30142 0x22c200ac09b00b2 0x1c2c370885709b2)) (w 0x634024853a802f 0x540cf804705ce 0x214046807f007a 0x2b)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14429962393),(1,2040039),(2,68726389776425),(3,1121514517064474665),(6,1876181),(7,76473265944723370672308359),(8,14362312789),(9,1139534415213010965),(10,125909115527208),(11,1878069769794723860),(12,103366442500260),(13,64986551913253058058018856),(14,1044939028405739560),(15,117110337732755),(16,101167016476820),(17,1892581),(18,103366442385556),(19,6125057689333597937684),(20,10268876947),(21,14363033724),(22,13209129821303329726471),(23,1008927826794635420),(24,1351764),(25,14295408787),(26,8120885333),(27,10268876933),(29,14295408773),(30,179),(31,4726370955357693946451665618149526),(32,16711647396),(33,16711663766),(34,16711450772),(36,16980091054),(37,8322211925),(39,1031425481684189317),(40,16711663751),(41,103366442500229),(42,118207836004499),(44,125904618569768),(45,15369183365),(46,16978771992),(47,1139548706783461526),(48,16979828889),(49,12349259924),(50,391828562287697924),(51,1121520016702799912),(52,13355917461),(53,14295531673),(54,16712007896),(56,1515673),(57,15385557452099655868437),(58,2039993),(59,10537345173),(60,563005484463005721),(61,14295441557),(62,10537312390),(63,15369281576),(64,463926292795531286),(65,11074052136),(66,1515560),(67,11611185192),(68,14429839513),(70,15369469992),(71,125906430623784),(72,1121522216397889576),(73,846777895284154408),(74,972865490711101480),(75,12349284499),(76,16979959848),(77,14429511720),(79,1445724205567156244),(80,125902201880601),(81,125908510113816),(82,3320796782121629925382),(83,1603347994576175149),(86,563016479579283481),(190,1026915284114505769),(198,11745419304),(200,11208286248),(206,128108541542441),(207,136904835899432),(216,3732404104859459366053108965908503),(223,217707194990636),(243,1612464595372122159),(246,16711622696),(261,1783634368037298254),(288,563006585048932437),(301,57733181584610906826932264),(302,118209849376915),(315,123705863905296),(317,1040432680938709032),(319,563006585048694801),(360,1540278906820091926),(371,70124671235668553455927336),(435,3136320334185749331972),(484,8265114240752717185174),(663,18859155504),(675,218254266122244),(690,3449113),(693,3547417),(713,463924094107770948),(721,3547457),(731,1531279404482338836),(739,1603350193733673028),(755,216195324652494868),(759,14228070487),(760,15385071001765033975876),(761,14363033721),(765,3383655),(779,454916894383292445),(857,125350835462169),(871,3416421),(878,3383639),(880,3416445),(894,896317492863058052),(896,436899747228958742),(901,3416405),(902,3579091739247865643028),(932,3514709),(934,15301517381),(942,10268893316),(946,2621481),(961,463918595878232086),(1015,8560320698774942154901),(1020,436895897662758932),(1025,486442092244631600),(1026,454916894853079110),(1029,15503515688),(1031,2751668244),(1053,22541666271240),(1066,1153058408905760952),(1069,1564845),(1078,118207634522244),(1111,12819341486),(1117,1788082989398564889),(1122,101167016493119),(1147,3088425),(1148,991273),(1150,153937332346899),(1161,14429642884),(1178,2621499),(1187,1873554076412198950),(1205,139104932864153),(1254,140754200223897),(1273,68010047175511386971357332),(1297,1013431976379072665),(1322,1126026365982359730),(1323,3800484193329906098217),(1334,1540287703248683030),(1355,1139547610023649464),(1414,66523205148692),(1434,188022327492615)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2753257 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (w 0x1b02023c00d0d31 0x5404880a30142 0x1360238011002b 0x1b0400a800d0be5) (w 0x5c16f894680df 0x113c35e86a50ce6 0xb9c02c81830fde 0x134037819f003a)) (q (w 0xf40068015008e 0x274046807f0046 0x23dc00ac085011e 0x244c031401789fa) (w 0x1b0200ec03d009e 0x1bf45114017802e 0x13601e805b00e2 0x224026843d007d))) (q (q (w 0x8c01e805b0eba 0x1abc1f0805c807f 0x127c017800e809b 0x200c00480490792) (w 0x1841dc808900d2 0x1341a9805b0eba 0x11c00686af0cc6 0x5400e8211000e)) (q (w 0x198a007c01700ea 0x3c00b853b139a 0x44c2978260801f 0x3c2f380570306) (w 0x27400a8211007a 0x3e00b8075003a 0x7404e880f0cc5 0xed442a806d007e)))) (q (q (q (w 0x1d400a8007001e 0x27c3394007802e 0xa9c04e8077056e 0x16c3ae804300c6) (w 0x3e03a80150422 0x5403180e50f05 0x108407880a4803b 0x2cd45368381083e)) (q (w 0x166c36e870b0732 0x1d9416f83630b32 0x3c32e801d013a 0x1d434c804b06c6) (w 0x8c00686a5002e 0x82a007c007002a 0x1b842b282d11176 0x16642cd859d0dba))) (q (q (w 0xac3b2836301da 0x1c00686990d4a 0x22003c015001e 0x82006c0330076) (w 0x71a007c03b0106 0x1540128289010e 0x5604980090052 0x5200bc85b02f9)) (q (w 0x128c2f84015915e 0x20c436401d858e 0x26c03e804500c6 0x644006402383da) (w 0x22400a402584ca 0x3f403140158002 0x5e00b80408053 0x18a015c0510019))))) (q (q (q (q (w 0x27ca012c03d004a 0x202c52a402f80ee 0xdd407f825d00be 0x26c04c80530012) (w 0xce003803d010a 0x5200dc01b0011 0x21413d40158136 0x741b3403b807a)) (q (w 0x10e405a82e30bc2 0x185c3fc88050b26 0x761a982c107c2 0x21433180150d49) (w 0x1ec3ae8062802b 0x21401e800f0cc6 0x9a00ac0150bde 0x8404e800d0322))) (q (q (w 0xde4042803d0062 0x634462400d802a 0xf401980490566 0x244c00d4021810a) (w 0x6e04d807d010a 0x2c2a380a7037d 0x19cc47e89350036 0x79c01086c3015a)) (q (w 0x15ac36785fb005a 0x187430d86a50b46 0x13e422880350c4e 0x5400686990d6e) (w 0x1af2005c6c1000e 0x96a005c00b0076 0x7c00c80090072 0x1b02004c085007a)))) (q (q (q (w 0x1c35b400b8016 0x114004802a801b 0x1a640188025001e 0x26005803d03da) (w 0x90433980230021 0xc35e86b7003a 0x3e00380090016 0xf0413f82770129)) (q (w 0x7b44b580970d86 0x1adc00580030d7a 0x3c35780090e9a 0x19c0084015800e) (w 0x19200cc0090016 0x1a942db80810162 0x19cc2fb80230e92 0x198c00c80790b8e))) (q (q (w 0x1adc357874d002a 0x3c00580030d7a 0x198a004c0070012 0x2e34c803100d6) (w 0x22007c8f90011 0x1acc35740159076 0x660058009000e 0x1b0435280131619)) (q (w 0x1872009c0090d86 0x13d458683af00e6 0x2400686c10d4a 0x2c34c80190026) (w 0x4c07680148027 0x2e004800b00ae 0xc0ce83bb00d9 0x2c34c80070012)))))) (q (q (q (w 0x4e1bc800b8032 0x5a007c00f0d81 0x2240148049006e 0x9d44e6853b0002) (w 0x3c35786b30cc6 0x1b0a000c0070012 0x403a8a97000a 0x3c00186b70d7a)) (q (w 0x18a000c0070012 0x1c0438680e5013a 0x1a941b182750836 0x3c000801107be) (w 0x1b2002c6af0016 0x67400080050786 0x4c004800f0006 0x43524005800e))) (q (q (w 0xfb401786728027 0x9d40408a5701ca 0x3c00080110782 0x6004800b000a) (w 0x1d404082df0361 0x2c004874d007a 0x340008663000e 0xc35e8013001e)) (w 0x1e 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1.H1 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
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
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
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
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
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
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h16 h27 h28 h30 h32 h36 h44 h52 h56 h58 h59 h63 h64 h79 h91 h122 h123 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u15 := (R (R (R Z3980 u63 63) u79 79) u127 127)
  have u17 := (R (R Z4015 u63 63) u127 127)
  have u81 := (R (R Z4016 u63 63) u127 127)
  have u33 := (R (R Z4101 u63 63) u127 127)
  have u97 := (R (R Z4102 u63 63) u127 127)
  have u53 := (R (R Z4160 u63 63) u127 127)
  have u117 := (R (R Z4161 u63 63) u127 127)
  have good : Claims4 f s2753257 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u56 Z1189 56),Z2367,Z3791⟩,⟨Z404,(R u21 Z1461 21),Z2624,Z4032⟩,⟨(R u91 Z558 91),(R (R (R u36 Z1844 36) u44 44) u52 52),Z3097,(R u91 Z558 91)⟩,⟨(R Z934 u81 81),(R (R Z2141 u44 44) u58 58),Z3514,(R Z934 u81 81)⟩⟩,⟨⟨(R u65 Z69 65),(R u57 Z1242 57),(R u15 Z2400 15),Z3861⟩,⟨Z462,(R Z1547 u96 96),(R u56 Z2764 56),Z4130⟩,⟨Z612,(R u101 Z1939 101),(R (R Z3183 u30 30) u58 58),Z612⟩,⟨(R (R Z1011 u28 28) u52 52),Z2200,Z3618,(R (R Z1011 u28 28) u52 52)⟩⟩,⟨⟨(R u65 Z129 65),Z1325,Z2477,Z3900⟩,⟨Z488,(R u36 Z1726 36),(R (R Z2832 u53 53) u63 63),(R (R Z4166 u63 63) u127 127)⟩,⟨Z717,(R u101 Z1998 101),Z3318,Z717⟩,⟨(R u85 Z1060 85),Z2268,Z3670,(R u85 Z1060 85)⟩⟩,⟨⟨Z181,(R (R u91 Z1389 91) u123 123),(R (R Z2567 u52 52) u58 58),Z3938⟩,⟨Z507,(R u36 Z1774 36),(R u57 Z2928 57),Z507⟩,⟨Z894,Z2064,Z3432,Z894⟩,⟨(R u21 Z1130 21),Z2342,Z3759,(R u21 Z1130 21)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u56 Z1195 56),Z2371,Z3826⟩,⟨(R u1 Z417 1),(R u85 Z1487 85),(R Z2641 u123 123),Z4047⟩,⟨(R (R Z586 u16 16) u28 28),(R u101 Z1895 101),(R (R Z3102 u122 122) u123 123),(R (R Z586 u16 16) u28 28)⟩,⟨(R (R Z957 u17 17) u27 27),Z2158,Z3525,(R (R Z957 u17 17) u27 27)⟩⟩,⟨⟨Z88,(R u121 Z1271 121),(R (R Z2434 u79 79) u127 127),Z3866⟩,⟨Z470,(R u32 (R u15 Z1556 15) 32),(R u56 Z2768 56),Z4134⟩,⟨Z616,(R u37 Z1961 37),Z3193,Z616⟩,⟨Z1018,(R Z2220 u123 123),Z3635,Z1018⟩⟩,⟨⟨(R u36 Z150 36),(R Z1336 u122 122),Z2484,Z3911⟩,⟨Z495,(R Z1737 u33 33),(R u56 Z2863 56),Z495⟩,⟨Z723,(R u56 (R u36 Z2017 36) 56),Z3325,Z723⟩,⟨Z1076,(R u101 Z2313 101),Z3712,Z1076⟩⟩,⟨⟨Z290,(R (R u91 Z1393 91) u123 123),(R Z2588 u122 122),Z3950⟩,⟨Z516,Z1809,(R u121 Z2941 121),Z516⟩,⟨Z901,(R u57 Z2076 57),Z3437,Z901⟩,⟨(R u21 Z1140 21),Z2346,Z3763,(R u21 Z1140 21)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u56 (R u32 Z1200 32) 56),Z2377,Z3830⟩,⟨(R u65 Z441 65),Z1496,(R Z2646 u123 123),Z4116⟩,⟨(R (R (R Z590 u16 16) u28 28) u44 44),(R u37 Z1910 37),(R u121 Z3137 121),(R (R (R Z590 u16 16) u28 28) u44 44)⟩,⟨(R u91 Z970 91),(R Z2168 u122 122),Z3568,(R u91 Z970 91)⟩⟩,⟨⟨(R u1 Z100 1),Z1288,(R (R Z2457 u16 16) u44 44),Z3875⟩,⟨Z474,(R (R u32 (R (R Z1628 u28 28) u30 30) 32) u64 64),Z2796,Z4141⟩,⟨(R (R Z670 u69 69) u79 79),(R u37 Z1972 37),(R Z3207 u122 122),(R (R Z670 u69 69) u79 79)⟩,⟨Z1029,Z2252,Z3656,Z1029⟩⟩,⟨⟨Z158,(R Z1340 u122 122),(R u57 Z2490 57),Z3922⟩,⟨Z499,Z1758,(R (R u56 Z2883 56) u64 64),Z499⟩,⟨Z814,(R u56 Z2025 56),Z3333,Z814⟩,⟨(R u85 Z1104 85),Z2330,Z3718,(R u85 Z1104 85)⟩⟩,⟨⟨(R Z323 u5 5),(R u91 Z1428 91),(R Z2593 u122 122),Z3958⟩,⟨(R u15 Z525 15),(R (R Z1814 u97 97) u100 100),(R (R (R u121 Z2945 121) u122 122) u123 123),(R u15 Z525 15)⟩,⟨Z924,(R u121 Z2100 121),Z3467,Z924⟩,⟨(R u85 Z1159 85),Z2353,Z3776,(R u85 Z1159 85)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1220,Z2387,Z3854⟩,⟨(R u65 Z450 65),Z1543,Z2688,(R (R Z4123 u63 63) u127 127)⟩,⟨Z600,(R u101 Z1934 101),Z3166,Z600⟩,⟨(R u91 Z982 91),(R (R Z2191 u44 44) u59 59),Z3614,(R u91 Z982 91)⟩⟩,⟨⟨(R u65 Z116 65),(R (R Z1312 u28 28) u58 58),(R (R (R Z2461 u16 16) u44 44) u64 64),Z3879⟩,⟨Z479,(R (R u32 (R (R (R Z1632 u16 16) u28 28) u30 30) 32) u64 64),Z2806,Z4151⟩,⟨Z700,(R u101 Z1987 101),(R (R (R Z3312 u96 96) u120 120) u127 127),Z700⟩,⟨Z1037,Z2259,Z3663,Z1037⟩⟩,⟨⟨Z172,(R u91 Z1373 91),Z2560,Z3931⟩,⟨Z503,Z1765,(R u57 Z2924 57),Z503⟩,⟨(R (R Z824 u79 79) u96 96),(R u56 Z2031 56),Z3341,(R (R Z824 u79 79) u96 96)⟩,⟨(R u85 Z1109 85),Z2336,Z3745,(R u85 Z1109 85)⟩⟩,⟨⟨Z400,Z1435,(R (R Z2616 u52 52) u59 59),Z4024⟩,⟨(R u91 Z546 91),(R (R (R u36 Z1839 36) u44 44) u52 52),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),(R u91 Z546 91)⟩,⟨(R Z930 u81 81),Z2117,Z3506,(R Z930 u81 81)⟩,⟨(R u85 Z1170 85),Z2359,Z3783,(R u85 Z1170 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u32 Z1190 32),Z2368,Z3816⟩,⟨(R u1 Z408 1),(R u85 Z1475 85),Z2630,(R (R Z4033 u63 63) u127 127)⟩,⟨(R Z560 u79 79),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R (R Z3099 u122 122) u123 123),(R Z560 u79 79)⟩,⟨Z936,(R Z2142 u58 58),Z3515,Z936⟩⟩,⟨⟨(R u65 Z70 65),(R u57 Z1245 57),Z2409,Z3862⟩,⟨Z463,(R Z1548 u96 96),(R u56 Z2765 56),Z4131⟩,⟨Z613,(R u101 Z1941 101),(R (R (R Z3184 u30 30) u58 58) u64 64),Z613⟩,⟨(R (R Z1013 u28 28) u52 52),Z2205,Z3619,(R (R Z1013 u28 28) u52 52)⟩⟩,⟨⟨(R u65 Z130 65),Z1326,Z2480,Z3907⟩,⟨Z489,(R u36 Z1727 36),Z2851,(R (R Z4167 u63 63) u127 127)⟩,⟨Z718,(R u101 Z2000 101),Z3319,Z718⟩,⟨(R u85 Z1062 85),(R Z2271 u100 100),Z3707,(R u85 Z1062 85)⟩⟩,⟨⟨Z184,(R (R u91 Z1390 91) u123 123),Z2579,(R (R Z3939 u63 63) u127 127)⟩,⟨Z510,(R u36 Z1775 36),(R (R (R u57 Z2929 57) u58 58) u59 59),Z510⟩,⟨Z896,(R u57 Z2067 57),Z3433,Z896⟩,⟨(R u21 Z1131 21),Z2343,Z3760,(R u21 Z1131 21)⟩⟩⟩,⟨⟨⟨Z35,(R u32 Z1196 32),Z2372,Z3827⟩,⟨(R u65 Z434 65),(R u85 Z1488 85),(R Z2642 u123 123),(R (R Z4049 u63 63) u127 127)⟩,⟨(R (R Z587 u16 16) u44 44),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3105,(R (R Z587 u16 16) u44 44)⟩,⟨(R (R Z962 u17 17) u27 27),(R Z2164 u122 122),Z3563,(R (R Z962 u17 17) u27 27)⟩⟩,⟨⟨(R u1 Z90 1),(R u121 (R u91 Z1274 91) 121),Z2435,Z3868⟩,⟨Z471,(R u32 (R u15 Z1561 15) 32),Z2770,Z4138⟩,⟨Z617,(R u37 Z1962 37),Z3198,Z617⟩,⟨Z1019,(R Z2221 u123 123),Z3652,Z1019⟩⟩,⟨⟨(R u36 Z151 36),(R Z1337 u122 122),Z2486,Z3916⟩,⟨Z496,Z1755,(R u56 Z2875 56),Z496⟩,⟨(R u15 Z743 15),(R u56 Z2019 56),Z3327,(R u15 Z743 15)⟩,⟨(R u21 Z1077 21),(R u101 Z2320 101),Z3713,(R u21 Z1077 21)⟩⟩,⟨⟨Z291,(R u91 Z1422 91),(R Z2589 u122 122),Z3951⟩,⟨(R u15 Z517 15),Z1810,(R u121 Z2942 121),(R u15 Z517 15)⟩,⟨Z903,(R u57 Z2080 57),Z3439,Z903⟩,⟨(R u21 Z1142 21),Z2347,Z3764,(R u21 Z1142 21)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u56 Z1201 56),Z2382,Z3831⟩,⟨(R u65 Z443 65),Z1532,Z2675,Z4117⟩,⟨(R (R (R Z591 u16 16) u28 28) u44 44),(R u37 Z1913 37),(R u121 Z3138 121),(R (R (R Z591 u16 16) u28 28) u44 44)⟩,⟨(R u91 Z971 91),(R Z2169 u122 122),Z3569,(R u91 Z971 91)⟩⟩,⟨⟨(R u1 Z102 1),Z1296,(R (R (R Z2458 u16 16) u44 44) u64 64),Z3876⟩,⟨Z475,(R (R u32 (R (R (R Z1629 u16 16) u28 28) u30 30) 32) u64 64),Z2797,Z4145⟩,⟨Z671,(R u37 Z1974 37),(R Z3209 u122 122),Z671⟩,⟨Z1030,Z2253,Z3658,Z1030⟩⟩,⟨⟨(R u36 Z159 36),(R u91 Z1369 91),(R (R (R Z2511 u17 17) u33 33) u53 53),Z3923⟩,⟨Z500,(R (R Z1759 u97 97) u100 100),(R (R u56 (R Z2884 u52 52) 56) u64 64),Z500⟩,⟨Z816,(R u56 (R u36 Z2028 36) 56),Z3335,Z816⟩,⟨(R u85 Z1106 85),Z2332,Z3721,(R u85 Z1106 85)⟩⟩,⟨⟨(R (R Z352 u69 69) u79 79),(R u91 Z1429 91),Z2594,(R (R Z3960 u63 63) u127 127)⟩,⟨(R u15 Z530 15),(R u36 Z1819 36),Z3052,(R u15 Z530 15)⟩,⟨Z925,(R u121 Z2102 121),Z3500,Z925⟩,⟨(R u85 Z1166 85),Z2354,Z3778,(R u85 Z1166 85)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z1230 u96 96) u120 120),(R u15 Z2389 15),Z3858⟩,⟨Z455,Z1544,(R (R Z2696 u100 100) u120 120),Z4124⟩,⟨Z603,(R u101 Z1936 101),(R (R Z3179 u58 58) u64 64),Z603⟩,⟨(R Z985 u81 81),(R (R Z2193 u44 44) u59 59),Z3615,(R Z985 u81 81)⟩⟩,⟨⟨(R u65 Z117 65),(R (R (R Z1314 u28 28) u30 30) u58 58),Z2464,Z3881⟩,⟨Z480,Z1712,(R u56 Z2812 56),Z4152⟩,⟨Z709,(R u101 Z1995 101),(R (R (R Z3314 u96 96) u120 120) u127 127),Z709⟩,⟨Z1039,Z2261,Z3665,Z1039⟩⟩,⟨⟨Z173,(R u91 Z1375 91),(R (R Z2562 u52 52) u58 58),Z3932⟩,⟨Z504,(R u36 Z1770 36),(R u57 Z2925 57),Z504⟩,⟨(R (R Z826 u79 79) u96 96),Z2046,Z3388,(R (R Z826 u79 79) u96 96)⟩,⟨(R u85 Z1111 85),Z2339,Z3746,(R u85 Z1111 85)⟩⟩,⟨⟨Z401,Z1436,(R (R Z2618 u52 52) u59 59),Z4025⟩,⟨Z547,(R (R u36 Z1841 36) u52 52),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59),Z547⟩,⟨(R Z931 u81 81),Z2135,Z3509,(R Z931 u81 81)⟩,⟨(R u85 Z1171 85),Z2361,Z3784,(R u85 Z1171 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u56 (R u32 Z1191 32) 56),Z2369,Z3820⟩,⟨(R u1 Z411 1),(R u85 Z1481 85),Z2636,Z4040⟩,⟨Z565,(R u101 Z1889 101),(R (R Z3100 u122 122) u123 123),Z565⟩,⟨Z943,(R (R Z2143 u44 44) u58 58),Z3521,Z943⟩⟩,⟨⟨(R u65 Z71 65),(R u121 (R u91 Z1265 91) 121),Z2413,Z3863⟩,⟨Z466,(R Z1550 u96 96),(R u56 Z2766 56),(R (R Z4132 u63 63) u127 127)⟩,⟨Z614,Z1958,Z3186,Z614⟩,⟨(R (R Z1014 u28 28) u52 52),(R Z2217 u123 123),Z3620,(R (R Z1014 u28 28) u52 52)⟩⟩,⟨⟨Z141,Z1328,Z2482,Z3909⟩,⟨Z491,(R u36 Z1728 36),(R (R (R Z2856 u117 117) u120 120) u127 127),Z491⟩,⟨Z719,Z2011,Z3321,Z719⟩,⟨(R u85 Z1066 85),(R u37 Z2278 37),Z3708,(R u85 Z1066 85)⟩⟩,⟨⟨(R Z189 u100 100),(R (R u91 Z1391 91) u123 123),Z2583,Z3943⟩,⟨Z512,Z1782,(R u121 Z2939 121),Z512⟩,⟨Z897,(R u57 Z2070 57),Z3434,Z897⟩,⟨(R u21 Z1132 21),Z2344,Z3761,(R u21 Z1132 21)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u56 (R u32 Z1197 32) 56),Z2374,Z3828⟩,⟨(R u65 Z437 65),(R u85 Z1490 85),(R Z2644 u123 123),Z4114⟩,⟨(R (R (R Z588 u16 16) u28 28) u44 44),(R u37 Z1906 37),(R u57 Z3111 57),(R (R (R Z588 u16 16) u28 28) u44 44)⟩,⟨(R u91 Z967 91),(R Z2166 u122 122),Z3564,(R u91 Z967 91)⟩⟩,⟨⟨(R u1 Z91 1),(R u121 (R u91 Z1277 91) 121),Z2437,Z3873⟩,⟨Z472,(R (R (R Z1603 u79 79) u96 96) u127 127),Z2771,Z4139⟩,⟨Z650,(R u37 Z1969 37),Z3200,Z650⟩,⟨Z1023,(R Z2222 u123 123),Z3653,Z1023⟩⟩,⟨⟨Z155,(R Z1338 u122 122),Z2487,(R (R Z3917 u63 63) u127 127)⟩,⟨Z497,Z1756,(R (R u56 (R Z2880 u52 52) 56) u64 64),Z497⟩,⟨(R (R u15 Z747 15) u16 16),(R u36 Z2022 36),Z3328,(R (R u15 Z747 15) u16 16)⟩,⟨(R u21 Z1080 21),Z2325,Z3715,(R u21 Z1080 21)⟩⟩,⟨⟨(R Z296 u69 69),(R u91 Z1423 91),(R Z2591 u122 122),Z3953⟩,⟨(R u15 Z519 15),Z1811,(R u121 Z2943 121),(R u15 Z519 15)⟩,⟨Z920,(R u121 Z2093 121),Z3458,Z920⟩,⟨(R u21 Z1144 21),Z2348,Z3774,(R u21 Z1144 21)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u56 (R u32 Z1202 32) 56),Z2383,Z3832⟩,⟨(R u65 Z446 65),Z1533,Z2677,Z4121⟩,⟨Z597,(R u101 Z1932 101),(R (R Z3155 u117 117) u127 127),Z597⟩,⟨(R u91 Z979 91),Z2170,Z3570,(R u91 Z979 91)⟩⟩,⟨⟨(R u1 Z103 1),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R Z2459 u16 16) u64 64),Z3877⟩,⟨Z477,(R (R u32 (R (R Z1630 u16 16) u30 30) 32) u64 64),(R (R Z2802 u117 117) u120 120),Z4146⟩,⟨(R (R Z694 u16 16) u30 30),(R u101 Z1985 101),(R Z3210 u122 122),(R (R Z694 u16 16) u30 30)⟩,⟨Z1031,Z2255,Z3660,Z1031⟩⟩,⟨⟨(R u36 Z160 36),(R u91 Z1370 91),(R u121 Z2516 121),Z3929⟩,⟨Z501,(R (R Z1760 u97 97) u100 100),(R (R u56 (R Z2885 u52 52) 56) u64 64),Z501⟩,⟨Z818,(R u36 Z2029 36),Z3337,Z818⟩,⟨(R u85 Z1107 85),Z2333,Z3724,(R u85 Z1107 85)⟩⟩,⟨⟨Z391,(R u91 Z1430 91),Z2613,Z4017⟩,⟨(R u91 Z541 91),(R u36 Z1822 36),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),(R u91 Z541 91)⟩,⟨Z927,(R u121 Z2106 121),Z3501,Z927⟩,⟨(R u85 Z1168 85),Z2356,Z3780,(R u85 Z1168 85)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z1232 u96 96) u120 120),(R u15 Z2391 15),Z3859⟩,⟨Z459,Z1545,(R (R Z2699 u100 100) u120 120),Z4125⟩,⟨Z604,(R u101 Z1937 101),(R (R (R Z3180 u30 30) u58 58) u64 64),Z604⟩,⟨Z989,(R (R Z2194 u44 44) u59 59),Z3616,Z989⟩⟩,⟨⟨(R u65 Z118 65),Z1319,Z2471,Z3895⟩,⟨Z481,(R u36 Z1723 36),(R u56 Z2813 56),(R (R Z4153 u63 63) u127 127)⟩,⟨Z711,(R u101 Z1996 101),(R (R (R Z3315 u96 96) u120 120) u127 127),Z711⟩,⟨Z1040,Z2262,Z3666,Z1040⟩⟩,⟨⟨Z175,(R u91 Z1381 91),(R (R Z2563 u52 52) u58 58),Z3933⟩,⟨Z505,(R u36 Z1771 36),(R u57 Z2926 57),Z505⟩,⟨(R (R Z827 u79 79) u96 96),Z2052,Z3412,(R (R Z827 u79 79) u96 96)⟩,⟨(R u85 Z1112 85),Z2340,Z3756,(R u85 Z1112 85)⟩⟩,⟨⟨Z402,Z1440,(R (R Z2619 u52 52) u59 59),Z4026⟩,⟨(R u91 Z548 91),(R (R (R u36 Z1842 36) u44 44) u52 52),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),(R u91 Z548 91)⟩,⟨(R Z932 u81 81),(R (R Z2138 u44 44) u58 58),Z3510,(R Z932 u81 81)⟩,⟨Z1182,Z2362,Z3786,Z1182⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u32 Z1193 32),Z2370,Z3823⟩,⟨(R u1 Z414 1),(R u85 Z1482 85),Z2639,Z4042⟩,⟨Z567,(R u101 Z1891 101),(R (R Z3101 u122 122) u123 123),Z567⟩,⟨Z946,Z2156,Z3524,Z946⟩⟩,⟨⟨Z87,(R u121 Z1268 121),(R (R Z2432 u79 79) u127 127),Z3864⟩,⟨Z469,Z1553,(R u56 Z2767 56),Z4133⟩,⟨Z615,(R u37 Z1959 37),Z3187,Z615⟩,⟨(R (R Z1015 u28 28) u52 52),(R Z2219 u123 123),Z3632,(R (R Z1015 u28 28) u52 52)⟩⟩,⟨⟨Z149,Z1331,Z2483,Z3910⟩,⟨Z492,Z1729,(R u56 Z2862 56),Z492⟩,⟨Z722,(R u36 Z2016 36),Z3322,Z722⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u101 Z2304 101),Z3710,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩,⟨⟨(R Z191 u100 100),(R (R u91 Z1392 91) u123 123),Z2586,Z3944⟩,⟨(R u15 Z513 15),Z1808,(R u121 Z2940 121),(R u15 Z513 15)⟩,⟨Z898,(R u57 Z2074 57),Z3436,Z898⟩,⟨(R u21 Z1133 21),Z2345,Z3762,(R u21 Z1133 21)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u32 Z1199 32),Z2375,Z3829⟩,⟨(R u65 Z440 65),(R u85 Z1493 85),(R Z2645 u123 123),Z4115⟩,⟨(R (R Z589 u28 28) u44 44),(R u37 Z1907 37),(R u57 Z3112 57),(R (R Z589 u28 28) u44 44)⟩,⟨Z969,(R Z2167 u122 122),Z3566,Z969⟩⟩,⟨⟨(R u1 Z92 1),(R u121 Z1280 121),(R (R Z2456 u44 44) u64 64),Z3874⟩,⟨Z473,(R u32 (R (R (R Z1627 u16 16) u28 28) u30 30) 32),(R Z2778 u53 53),(R (R Z4140 u63 63) u127 127)⟩,⟨(R (R Z665 u69 69) u79 79),(R u37 Z1970 37),(R Z3205 u122 122),(R (R Z665 u69 69) u79 79)⟩,⟨Z1025,Z2250,Z3654,Z1025⟩⟩,⟨⟨(R u36 Z156 36),(R Z1339 u122 122),Z2488,Z3918⟩,⟨Z498,Z1757,(R (R u56 (R Z2881 u52 52) 56) u64 64),Z498⟩,⟨(R (R u15 Z749 15) u16 16),(R u56 (R u36 Z2023 36) 56),Z3331,(R (R u15 Z749 15) u16 16)⟩,⟨(R u85 Z1103 85),Z2329,Z3716,(R u85 Z1103 85)⟩⟩,⟨⟨(R Z298 u69 69),(R u91 Z1424 91),(R Z2592 u122 122),Z3954⟩,⟨Z521,(R (R Z1813 u97 97) u100 100),(R u121 Z2944 121),Z521⟩,⟨Z923,(R u121 Z2096 121),Z3460,Z923⟩,⟨(R u85 Z1157 85),Z2351,Z3775,(R u85 Z1157 85)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1214,(R u15 Z2386 15),Z3835⟩,⟨(R u65 Z447 65),Z1536,Z2682,Z4122⟩,⟨Z598,(R u101 Z1933 101),Z3158,Z598⟩,⟨(R u91 Z980 91),Z2188,Z3613,(R u91 Z980 91)⟩⟩,⟨⟨(R u1 Z104 1),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z2460 u16 16) u44 44) u64 64),Z3878⟩,⟨Z478,(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64),(R (R Z2803 u117 117) u120 120),(R (R Z4147 u63 63) u127 127)⟩,⟨Z698,(R u101 Z1986 101),Z3302,Z698⟩,⟨Z1036,Z2256,Z3661,Z1036⟩⟩,⟨⟨(R u36 Z161 36),(R u91 Z1372 91),(R (R (R Z2537 u81 81) u97 97) u117 117),Z3930⟩,⟨Z502,(R (R Z1761 u97 97) u100 100),(R u57 Z2923 57),Z502⟩,⟨Z821,(R u56 (R u36 Z2030 36) 56),Z3339,Z821⟩,⟨(R u85 Z1108 85),Z2335,Z3742,(R u85 Z1108 85)⟩⟩,⟨⟨Z396,Z1434,(R (R Z2615 u52 52) u59 59),Z4023⟩,⟨Z542,(R u36 Z1831 36),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),Z542⟩,⟨Z929,(R Z2112 u97 97),Z3505,Z929⟩,⟨(R u85 Z1169 85),Z2358,Z3782,(R u85 Z1169 85)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z1235,(R u15 Z2395 15),Z3860⟩,⟨Z460,Z1546,Z2753,Z4126⟩,⟨Z609,(R u101 Z1938 101),(R (R (R Z3181 u30 30) u58 58) u64 64),Z609⟩,⟨Z992,(R (R Z2195 u44 44) u59 59),Z3617,Z992⟩⟩,⟨⟨(R u65 Z128 65),Z1322,Z2473,Z3896⟩,⟨Z486,(R u36 Z1724 36),(R u56 Z2816 56),Z4165⟩,⟨Z712,(R u101 Z1997 101),Z3317,Z712⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2265,Z3668,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩,⟨⟨Z178,(R u91 Z1384 91),(R (R Z2565 u52 52) u58 58),Z3937⟩,⟨Z506,(R u36 Z1773 36),(R u57 Z2927 57),Z506⟩,⟨Z883,(R (R Z2058 u100 100) u120 120),Z3415,Z883⟩,⟨Z1129,Z2341,Z3758,Z1129⟩⟩,⟨⟨Z403,(R u21 Z1458 21),Z2623,Z4031⟩,⟨(R u91 Z554 91),(R (R (R u36 Z1843 36) u44 44) u52 52),Z3096,(R u91 Z554 91)⟩,⟨(R Z933 u81 81),(R (R Z2140 u44 44) u58 58),Z3512,(R Z933 u81 81)⟩,⟨(R u32 Z1187 32),Z2366,Z3789,(R u32 Z1187 32)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
